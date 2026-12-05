module

public import MatchingDoors.GeneralResults
public import MatchingDoors.Equilibrium

/-! # Nonlinear continuation and the equilibrium cutoff -/

@[expose] public section

open Set

namespace MatchingDoors

/-- A selected strategy for the game with nonlinear household utility. -/
def UtilityAdmissible (u : ℝ → ℝ) (income : Kind → ℝ) (μ : ℝ) (s : Strategy) : Prop :=
  ∀ i j q, Selected (u (income i + income j) + q) (u (2 * income i) + μ) (s i j q)

theorem existsUnique_utilityAdmissible (u : ℝ → ℝ) (income : Kind → ℝ) (μ : ℝ) :
    ∃! s, UtilityAdmissible u income μ s := by
  classical
  refine ⟨fun i j q ↦ decide (u (2 * income i) + μ ≤ u (income i + income j) + q),
    fun i j q ↦ (selected_iff ..).2 (by simp), ?_⟩
  intro s hs
  funext i j q
  exact (selected_unique _ _).unique (hs i j q) ((selected_iff ..).2 (by simp))

theorem utility_marriage_event_iff {u : ℝ → ℝ} {income : Kind → ℝ} {μ : ℝ} {s : Strategy}
    (hs : UtilityAdmissible u income μ s) (hu : StrictMonoOn u (Ioi 0))
    (hpos : ∀ i, 0 < income i) (i j : Kind) (q : ℝ) :
    s i j q = true ∧ s j i q = true ↔ μ + utilityCutoff u (income i) (income j) ≤ q := by
  rw [(selected_iff ..).1 (hs i j q), (selected_iff ..).1 (hs j i q), add_comm (income j) (income i)]
  rcases le_total (income i) (income j) with h | h
  · rw [utilityCutoff, max_eq_right h]
    have hh := hu.monotoneOn (show 0 < 2 * income i by linarith [hpos i])
      (show 0 < 2 * income j by linarith [hpos j]) (mul_le_mul_of_nonneg_left h (by norm_num))
    constructor
    · intro k
      linarith [k.2]
    · intro k
      constructor <;> linarith
  · rw [utilityCutoff, max_eq_left h]
    have hh := hu.monotoneOn (show 0 < 2 * income j by linarith [hpos j])
      (show 0 < 2 * income i by linarith [hpos i]) (mul_le_mul_of_nonneg_left h (by norm_num))
    constructor
    · intro k
      linarith [k.1]
    · intro k
      constructor <;> linarith

theorem utility_individual_veto {u : ℝ → ℝ} (hu : StrictMonoOn u (Ioi 0)) {x y : ℝ}
    (hx : 0 < x) (h : x < y) :
    u (2 * x) - u (x + y) < 0 ∧ 0 < u (2 * y) - u (x + y) := by
  exact ⟨sub_neg.mpr (hu (show 0 < 2 * x by linarith) (show 0 < x + y by linarith) (by linarith)),
    sub_pos.mpr (hu (show 0 < x + y by linarith) (show 0 < 2 * y by linarith) (by linarith))⟩

theorem utility_deriv_pos_of_concave {u : ℝ → ℝ} (hu : StrictMonoOn u (Ioi 0))
    (hc : ConcaveOn ℝ (Ioi 0) u) {x : ℝ} (hx : 0 < x) (hd : DifferentiableAt ℝ u x) :
    0 < deriv u x := by
  have hxy : x < x + 1 := by linarith
  have hpos : 0 < x + 1 := by linarith
  have hs := hc.slope_le_deriv hx hpos hxy hd
  rw [slope_def_field] at hs
  exact (div_pos (sub_pos.mpr (hu hx hpos hxy)) (sub_pos.mpr hxy)).trans_le hs

/-- The strict B.5 log-odds rate below the crossing follows from concavity, A1 and
locally differentiable tails at the two cutoffs. -/
theorem utility_log_ratio_deriv_pos_below {u S f : ℝ → ℝ} {w b a : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hab : a < b) (hu : StrictMonoOn u (Ioi 0))
    (hc : ConcaveOn ℝ (Ioi 0) u) (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2 * x))
    (hS : ∀ t, HasDerivAt S (-f t) t) (hp : ∀ t, 0 < S t) (hf : ∀ t, 0 < f t) :
    0 < deriv (fun t ↦ Real.log (utilityRatio u S w t b)) a := by
  have hY := hd (2 * w + a + b) (show 0 < 2 * w + a + b by linarith)
  have hX := hasDerivAt_exchangeThreshold_below (w := w) hab hY
  have hD := hasDerivAt_diagonalThreshold (w := w) (by linarith : 0 < a + b)
    (hd _ (show 0 < 2 * (w + a + b) by linarith)) hY
  have hlog := hasDerivAt_log_ratio hX hD (hS _) (hS _) (hp _).ne' (hp _).ne'
  unfold utilityRatio
  rw [hlog.deriv]
  have hdpos := concave_double_sign hc hd hA hw ha (ha.trans hab.le)
  have hupos := utility_deriv_pos_of_concave hu hc (by linarith : 0 < 2 * w + a + b) hY
  have hh t : 0 < hazard S f t := div_pos (hf t) (hp t)
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (hh _) (neg_lt_zero.mpr hupos)).trans_le
    (mul_nonneg (hh _).le hdpos))

end MatchingDoors
