module

public import MatchingDoors.Extensions

/-! # Bounds on income differences under constant relative curvature -/

@[expose] public section

open Set

namespace MatchingDoors

/-- If `V / W ≤ 3 / 2`, the higher threshold slope is at least half the marginal
utility at `V`. -/
theorem crra_rpow_half_le_slope {γ W V : ℝ} (hW : 0 < W) (hWV : W ≤ V)
    (hVW : V ≤ (3 / 2) * W) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    V ^ (-γ) / 2 ≤ 2 * V ^ (-γ) - W ^ (-γ) := by
  have hV := hW.trans_le hWV
  have hcap : V / W ≤ 3 / 2 := (div_le_iff₀ hW).mpr hVW
  have hratio : (V / W) ^ γ ≤ 3 / 2 :=
    (Real.rpow_le_rpow (div_nonneg hV.le hW.le) hcap hγ).trans
      (Real.rpow_le_self_of_one_le (by norm_num) hγ1)
  have heq : (V / W) ^ γ = W ^ (-γ) / V ^ (-γ) := by
    rw [Real.div_rpow hV.le hW.le, Real.rpow_neg hW.le, Real.rpow_neg hV.le, inv_div_inv]
  rw [heq, div_le_iff₀ (Real.rpow_pos_of_pos hV _)] at hratio
  linarith only [hratio]

private theorem intervalIntegrable_rpow_of_pos {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V)
    (p : ℝ) : IntervalIntegrable (fun s : ℝ ↦ s ^ p) MeasureTheory.volume U V :=
  (continuousOn_id.rpow_const fun _ hs ↦ Or.inl
    (hU.trans_le (show _ ∈ Icc U V from hs).1).ne').intervalIntegrable_of_Icc hUV

/-- The utility gain is the integral of marginal utility. -/
theorem crra_gap_eq_integral {γ U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) :
    crra γ V - crra γ U = ∫ s in U..V, s ^ (-γ) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (intervalIntegrable_rpow_of_pos hU hUV _)
  rw [uIcc_of_le hUV]
  exact fun _ hs ↦ crra_hasDerivAt γ (hU.trans_le hs.1)

/-- The fall in marginal utility is the integral of its negative derivative. -/
theorem crra_rpow_sub_eq_integral {γ U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) :
    U ^ (-γ) - V ^ (-γ) = γ * (∫ s in U..V, s ^ (-γ - 1)) := by
  have hD (s : ℝ) (hs : s ∈ uIcc U V) :
      HasDerivAt (fun t : ℝ ↦ -(t ^ (-γ))) (γ * s ^ (-γ - 1)) s := by
    rw [uIcc_of_le hUV] at hs
    simpa only [Pi.neg_def, neg_mul, neg_neg] using
      (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (hU.trans_le hs.1).ne')).neg
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((intervalIntegrable_rpow_of_pos hU hUV _).const_mul γ)]
  ring

/-- The fall in marginal utility is bounded by the corresponding utility gain
divided by the lower income. -/
theorem crra_rpow_sub_le_gap {γ U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) (hγ1 : γ ≤ 1) :
    U ^ (-γ) - V ^ (-γ) ≤ (1 / U) * (crra γ V - crra γ U) := by
  rw [crra_rpow_sub_eq_integral hU hUV, crra_gap_eq_integral hU hUV,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hUV
    ((intervalIntegrable_rpow_of_pos hU hUV _).const_mul γ)
    ((intervalIntegrable_rpow_of_pos hU hUV _).const_mul (1 / U)) ?_
  intro s hs
  have hspos := hU.trans_le hs.1
  have hdiv : γ / s ≤ 1 / U :=
    (div_le_div_of_nonneg_right hγ1 hspos.le).trans (one_div_le_one_div_of_le hU hs.1)
  rw [Real.rpow_sub_one hspos.ne', ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hspos.le _)

/-- Nonnegative curvature gives marginal utility at most one above income one,
so the utility gain is bounded by the income gain. -/
theorem crra_gap_le_income_gap {γ W V : ℝ} (hW : 1 ≤ W) (hWV : W ≤ V) (hγ : 0 ≤ γ) :
    crra γ V - crra γ W ≤ V - W := by
  let F : ℝ → ℝ := fun t ↦ t - crra γ t
  have hD (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) : HasDerivAt F (1 - t ^ (-γ)) t :=
    (hasDerivAt_id t).sub (crra_hasDerivAt γ (zero_lt_one.trans_le ht))
  have hmono : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hD t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    apply sub_nonneg.mpr
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t from interior_subset ht) (neg_nonpos.mpr hγ)
  have h := hmono hW (hW.trans hWV) hWV
  dsimp only [F] at h
  linarith only [h]

end MatchingDoors
