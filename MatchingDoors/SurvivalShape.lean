module

public import MatchingDoors.NormalHazard
public import MatchingDoors.LinearResults
public import Mathlib.Analysis.Convex.Deriv

/-! # Log-concavity and changes to the two prices -/

@[expose] public section

open Set ProbabilityTheory

namespace MatchingDoors

/-- For a differentiable positive survival, a strict increase in hazard means
strict concavity of log survival on any open convex subdomain. -/
theorem strictMonoOn_hazard_iff_logTail {D : Set ℝ} {S f : ℝ → ℝ} (ho : IsOpen D)
    (hD : Convex ℝ D) (hp : ∀ t ∈ D, 0 < S t)
    (hd : ∀ t ∈ D, HasDerivAt S (-f t) t) :
    StrictMonoOn (hazard S f) D ↔ StrictConcaveOn ℝ D (fun t ↦ Real.log (S t)) := by
  have hlog (t : ℝ) (ht : t ∈ D) : HasDerivAt (fun x ↦ Real.log (S x)) (-(hazard S f t)) t := by
    simpa only [hazard, neg_div] using (hd t ht).log (hp t ht).ne'
  constructor
  · intro hh
    apply StrictAntiOn.strictConcaveOn_of_deriv hD (fun t ht ↦ (hlog t ht).continuousAt.continuousWithinAt)
    rw [ho.interior_eq]
    intro x hx y hy hxy
    rw [(hlog x hx).deriv, (hlog y hy).deriv]
    exact neg_lt_neg (hh hx hy hxy)
  · intro hlogc x hx y hy hxy
    have hh := hlogc.strictAntiOn_deriv (fun t ht ↦ (hlog t ht).differentiableAt) hx hy hxy
    rw [(hlog x hx).deriv, (hlog y hy).deriv] at hh
    exact neg_lt_neg_iff.mp hh

theorem strictConcaveOn_log_normalTail :
    StrictConcaveOn ℝ univ (fun t ↦ Real.log (normalTail t)) :=
  (strictMonoOn_hazard_iff_logTail isOpen_univ convex_univ
    (fun t _ ↦ normalTail_pos t) (fun t _ ↦ hasDerivAt_normalTail t)).mp
    (strictMono_normalHazard.strictMonoOn _)

/-- Lowering the degree price or raising the background price by the same amount
gives the same exchange share, but the Both–Neither gap moves in opposite directions. -/
theorem two_price_changes {S : ℝ → ℝ} {a b δ d : ℝ} (x : ℝ) (hδ : 0 < δ) (hd : 0 < d)
    {D : Set ℝ} (hS : StrictAntiOn S D) (hl : a - δ + b ∈ D) (hm : a + b ∈ D)
    (hr : a + (b + δ) ∈ D) :
    exchange x S (a - δ) b = exchange x S a (b + δ) ∧
      2 * d * S (a + (b + δ)) < 2 * d * S (a + b) ∧
      2 * d * S (a + b) < 2 * d * S (a - δ + b) := by
  refine ⟨by simp only [exchange, show a - δ - b = a - (b + δ) by ring], ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (hS hm hr (by linarith)) (by positivity)
  · exact mul_lt_mul_of_pos_left (hS hl hm (by linarith)) (by positivity)

end MatchingDoors
