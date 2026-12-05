module

public import MatchingDoors.ComparativeStatics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # From a density to the survival function used in the model -/

open MeasureTheory Set
open scoped Topology

@[expose] public section

namespace MatchingDoors

/-- The open-tail convention agrees with the closed tail of a density. -/
noncomputable def tail (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, f t

theorem tail_eq_closed (f : ℝ → ℝ) (x : ℝ) : tail f x = ∫ t in Ici x, f t := by
  exact setIntegral_congr_set Ioi_ae_eq_Ici

theorem tail_sub {f : ℝ → ℝ} (hf : Integrable f) (x y : ℝ) :
    tail f x - tail f y = ∫ t in x..y, f t := by
  have hh := intervalIntegral.integral_interval_add_Ioi
    (hf.integrableOn : IntegrableOn f (Ioi x)) (hf.integrableOn : IntegrableOn f (Ioi y))
  unfold tail
  linarith

/-- Assumption 1 suffices for strict decline on the whole admissible interval, even
when the chosen density has jumps. -/
theorem tail_strictAntiOn {f : ℝ → ℝ} (hf : Integrable f) {l r : ℝ}
    (hpos : ∀ x ∈ Ioo l r, 0 < f x) : StrictAntiOn (tail f) (Icc l r) := by
  intro x hx y hy hxy
  apply sub_pos.mp
  rw [tail_sub hf]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hf.intervalIntegrable _ hxy
  intro t ht
  exact hpos t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩

/-- At a point of continuity of the density we obtain the ordinary derivative. -/
theorem hasDerivAt_tail {f : ℝ → ℝ} (hf : Integrable f) {a : ℝ}
    (hm : StronglyMeasurableAtFilter f (nhds a)) (hc : ContinuousAt f a) :
    HasDerivAt (tail f) (-f a) a := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable : IntervalIntegrable f volume 0 a) hm hc
  apply (h.const_sub (tail f 0)).congr_of_eventuallyEq
  filter_upwards with t
  linarith [tail_sub hf 0 t]

/-- Expected continuation utility uses only the mean of the quality draw. -/
theorem expected_wait (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℝ)
    (h : Integrable (fun q : ℝ => q) P) :
    (∫ q : ℝ, m + q ∂P) = m + ∫ q : ℝ, q ∂P := by
  rw [integral_add (integrable_const m) h]
  simp

end MatchingDoors
