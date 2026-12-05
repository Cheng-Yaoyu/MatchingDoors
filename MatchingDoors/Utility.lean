module

public import MatchingDoors.ComparativeStatics
public import Mathlib.Analysis.Convex.Deriv

/-! # General utility and A1 (Proposition 5 and Appendix B.5) -/

@[expose] public section

namespace MatchingDoors

/-- Utility advantage of the best own-type alternative over a mixed household. -/
def utilityCutoff (u : ℝ → ℝ) (v z : ℝ) : ℝ := u (2 * max v z) - u (v + z)

theorem utilityCutoff_comm (u : ℝ → ℝ) (x y : ℝ) : utilityCutoff u x y = utilityCutoff u y x := by
  simp only [utilityCutoff, max_comm x y, add_comm x y]

theorem utility_marriage_iff {u : ℝ → ℝ} (hu : Monotone u) (v z q μ : ℝ) :
    (u (2*v) + μ ≤ u (v+z) + q ∧ u (2*z) + μ ≤ u (v+z) + q) ↔
    utilityCutoff u v z ≤ q-μ := by
  rcases le_total v z with h | h
  · have hh := hu (show 2*v ≤ 2*z by linarith)
    simp only [utilityCutoff, max_eq_right h]
    constructor
    · intro k; linarith [k.2]
    · intro k; constructor <;> linarith
  · have hh := hu (show 2*z ≤ 2*v by linarith)
    simp only [utilityCutoff, max_eq_left h]
    constructor
    · intro k; linarith [k.1]
    · intro k; constructor <;> linarith

theorem utility_cutoff_self (u : ℝ → ℝ) (v : ℝ) : utilityCutoff u v v = 0 := by
  simp [utilityCutoff, two_mul]

theorem utility_cutoff_pos {u : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ioi 0))
    {v z : ℝ} (hv : 0 < v) (hz : 0 < z) (hne : v ≠ z) : 0 < utilityCutoff u v z := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [utilityCutoff, max_eq_right h.le, sub_pos]
    exact hu (show 0 < v+z by linarith) (show 0 < 2*z by linarith) (by linarith)
  · rw [utilityCutoff, max_eq_left h.le, sub_pos]
    exact hu (show 0 < v+z by linarith) (show 0 < 2*v by linarith) (by linarith)

theorem utility_peak {u S : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ioi 0)) (hS : StrictAnti S)
    {v z : ℝ} (hv : 0 < v) (hz : 0 < z) (hne : v ≠ z) :
    S (utilityCutoff u v z) < S (utilityCutoff u z z) := by
  rw [utility_cutoff_self]
  exact hS (utility_cutoff_pos hu hv hz hne)

theorem utility_below {u S : ℝ → ℝ} (hu : StrictMonoOn u (Set.Ioi 0)) (hS : StrictAnti S)
    {v y z : ℝ} (hv : 0 < v) (h : v < y) (hz : y ≤ z) :
    S (utilityCutoff u v z) < S (utilityCutoff u y z) := by
  apply hS
  simp only [utilityCutoff, max_eq_right (le_trans h.le hz), max_eq_right hz]
  have := hu (show 0 < v+z by linarith) (show 0 < y+z by linarith)
    (show v+z < y+z by linarith)
  linarith

/-- On the upper branch the high partner's second-round income is affine with slope two. -/
theorem hasDerivAt_utility_upper {u : ℝ → ℝ} {w b a du dv : ℝ}
    (h₁ : HasDerivAt u du (2*w+2*a)) (h₂ : HasDerivAt u dv (2*w+a+b)) :
    HasDerivAt (fun t => u (2*w+2*t) - u (2*w+t+b)) (2*du-dv) a := by
  have hA : HasDerivAt (fun t : ℝ => 2*w+2*t) 2 a := by
    simpa using (((hasDerivAt_id a).const_mul 2).const_add (2*w))
  have hB : HasDerivAt (fun t : ℝ => 2*w+t+b) 1 a := by
    simpa using (((hasDerivAt_id a).const_add (2*w)).add_const b)
  convert (h₁.comp a hA).sub (h₂.comp a hB) using 1 <;> first | rfl | ring

theorem hasDerivAt_utility_lower {u : ℝ → ℝ} {w b a dv : ℝ}
    (h : HasDerivAt u dv (2*w+a+b)) :
    HasDerivAt (fun t => u (2*w+2*b) - u (2*w+t+b)) (-dv) a := by
  have hB : HasDerivAt (fun t : ℝ => 2*w+t+b) 1 a := by
    simpa using (((hasDerivAt_id a).const_add (2*w)).add_const b)
  simpa using (h.comp a hB).const_sub (u (2*w+2*b))

/-- The derivative sign test in Proposition 5(iii) at any regular quality cutoff. -/
theorem utility_upper_sign {k f du dv : ℝ} (hk : 0 < k) (hf : 0 < f) :
    k * (-f * (2*du-dv)) < 0 ↔ dv < 2*du := by
  constructor
  · intro h
    by_contra! hn
    have h₁ : -f * (2*du-dv) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact (not_lt_of_ge (mul_nonneg hk.le h₁)) h
  · intro h
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- FGK A1 and strict concavity imply the strict upper-branch condition. -/
theorem strictConcave_upper_sign {u : ℝ → ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2*x))
    {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    deriv u (2*w+a+b) < 2 * deriv u (2*w+2*a) := by
  have h₁ := hc.strictAntiOn_deriv hd (show 0 < w+a by linarith)
    (show 0 < 2*w+a+b by linarith) (show w+a < 2*w+a+b by linarith)
  have h₂ := hA (w+a) (by linarith)
  rw [mul_add] at h₂
  exact h₁.trans_le h₂

/-- Concavity and A1 bound the Both–Neither derivative from below. -/
theorem concave_double_sign {u : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2*x))
    {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 2 * deriv u (2*(w+a+b)) - deriv u (2*w+a+b) := by
  have h₁ := hc.antitoneOn_deriv hd (show 0 < w+a+b by linarith)
    (show 0 < 2*w+a+b by linarith) (show w+a+b ≤ 2*w+a+b by linarith)
  exact sub_nonneg.mpr (h₁.trans (hA _ (by linarith)))

theorem curvature_force {u : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (2 * deriv u (2*w+2*a) - deriv u (2*w+a+b)) -
      (2 * deriv u (2*w+2*a+2*b) - deriv u (2*w+a+b)) := by
  have := hc.antitoneOn_deriv hd (show 0 < 2*w+2*a by linarith)
    (show 0 < 2*w+2*a+2*b by linarith) (show 2*w+2*a ≤ 2*w+2*a+2*b by linarith)
  linarith

end MatchingDoors
