module

public import MatchingDoors.Utility
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NormNum

/-! # Closed-form examples and the threshold comparison in the appendices -/

@[expose] public section

namespace MatchingDoors

theorem exponential_ratio {a b c l : ℝ} (h : b ≤ a) (hc : c ≠ 0) :
    ratio (fun x => c * Real.exp (-l*x)) a b = Real.exp (2*l*b) := by
  unfold ratio
  rw [abs_of_nonneg (sub_nonneg.mpr h), mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  ring

/-- The common normalizing constant cancels from the Gaussian density ratio. -/
theorem gaussian_density_ratio {σ c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (c * Real.exp (-(b-a)^2/(2*σ^2))) / (c * Real.exp (-(a+b)^2/(2*σ^2))) =
      Real.exp (2*a*b/σ^2) := by
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  by_cases hs : σ = 0
  · simp [hs]
  · field_simp
    ring

noncomputable def lomaxTail (x : ℝ) : ℝ := (2/(x+3))^3

theorem lomax_examples :
    ratio lomaxTail (3/2) (1/2) = (5/4 : ℝ)^3 ∧
    ratio lomaxTail 1 (1/2) = (9/7 : ℝ)^3 ∧
    ratio lomaxTail (1/2) (1/2) = (4/3 : ℝ)^3 := by
  norm_num [ratio, lomaxTail]

theorem gender_example :
    max ((0.2 : ℝ) - 0.5) (0.5 - 0.8) = -0.3 ∧
    max ((0.5 : ℝ) - 0.2) (0.8 - 0.5) = 0.3 := by norm_num

theorem log_a1 {x : ℝ} (hx : 0 < x) :
    2 * deriv Real.log (2*x) = deriv Real.log x := by
  simp only [Real.deriv_log]
  field_simp

end MatchingDoors
