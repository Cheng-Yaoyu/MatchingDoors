module

public import MatchingDoors.Probability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Standard normal survival and polynomial certificates for its numerical values -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace MatchingDoors

/-- The constant in the standard normal density. -/
noncomputable def normalFactor : ℝ := (Real.sqrt (2*Real.pi))⁻¹

/-- Standard normal survival, defined by mathlib's probability density. -/
noncomputable def normalTail : ℝ → ℝ := tail (gaussianPDFReal 0 1)

theorem normalTail_measure (x : ℝ) :
    gaussianReal 0 1 (Ici x) = ENNReal.ofReal (normalTail x) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, normalTail, tail_eq_closed]

theorem normal_density (t : ℝ) :
    gaussianPDFReal 0 1 t = normalFactor * Real.exp (-(1/2 : ℝ)*t^2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, normalFactor]
  congr 2
  ring

theorem normalTail_zero : normalTail 0 = 1/2 := by
  unfold normalTail tail
  simp_rw [normal_density]
  rw [integral_const_mul, integral_gaussian_Ioi]
  unfold normalFactor
  rw [show Real.pi / (1 / 2) = 2*Real.pi by ring]
  have hs : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem normalTail_integral (x : ℝ) :
    normalTail x = 1/2 - normalFactor * ∫ t in (0:ℝ)..x, Real.exp (-(1/2:ℝ)*t^2) := by
  have h := tail_sub (integrable_gaussianPDFReal 0 1) 0 x
  change normalTail 0 - normalTail x = _ at h
  simp_rw [normal_density] at h
  rw [normalTail_zero, intervalIntegral.integral_const_mul] at h
  linarith

theorem normalFactor_bounds :
    (0.3989422803 : ℝ) ≤ normalFactor ∧ normalFactor ≤ 0.3989422805 := by
  have hs : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h₁ : (2.5066282745 : ℝ) < Real.sqrt (2*Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d20])
  have h₂ : Real.sqrt (2*Real.pi) < 2.5066282747 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d20])
  unfold normalFactor
  rw [inv_eq_one_div, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> linarith

/-- An integrating factor turns an inequality for a polynomial and its derivative into
a bound for the Gaussian kernel on the entire positive half-line. -/
theorem integrating_factor {p dp : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (dp t) t)
    (hd : ∀ t, 0 ≤ t → 0 ≤ dp t + t*p t) {x : ℝ} (hx : 0 ≤ x) :
    p 0 * Real.exp (-(1/2:ℝ)*x^2) ≤ p x := by
  let g := fun t : ℝ => Real.exp (t^2/2) * p t
  have hg (t : ℝ) : HasDerivAt g (Real.exp (t^2/2) * (dp t + t*p t)) t := by
    have hq : HasDerivAt (fun z : ℝ => z^2/2) t t := by
      convert! (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    convert! (hq.exp.mul (hp t)) using 1
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (t^2/2) * (dp t + t*p t))
      (convex_Ici 0) (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt)
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le (hd t (interior_subset ht))
  have hi := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [g, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, one_mul] at hi
  rw [show -(1/2:ℝ)*x^2 = -(x^2/2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hi, mul_comm (p x) (Real.exp (x^2/2))]

end MatchingDoors
