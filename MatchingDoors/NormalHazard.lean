module

public import MatchingDoors.Gaussian

/-! # The normal hazard is strictly increasing

A strict Mills inequality follows from integration on the open half-line: the conditional
first moment exceeds the cutoff times the tail probability. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MatchingDoors

theorem hasDerivAt_normalDensity (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) (-x) x := by
    convert! (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  simpa only [funext normal_density, Function.comp_def, mul_left_comm, mul_comm, mul_assoc]
    using hq.exp.const_mul normalFactor

theorem hasDerivAt_normalTail (x : ℝ) :
    HasDerivAt normalTail (-(gaussianPDFReal 0 1 x)) x :=
  hasDerivAt_tail (integrable_gaussianPDFReal 0 1)
    (stronglyMeasurable_gaussianPDFReal 0 1).stronglyMeasurableAtFilter
    (hasDerivAt_normalDensity x).continuousAt

theorem strictAnti_normalTail : StrictAnti normalTail :=
  strictAnti_of_deriv_neg fun x ↦ by
    rw [(hasDerivAt_normalTail x).deriv]
    exact neg_lt_zero.mpr (gaussianPDFReal_pos _ _ _ one_ne_zero)

private theorem integral_pos_on_tail {f : ℝ → ℝ} {t : ℝ}
    (hf : IntegrableOn f (Ioi t)) (hp : ∀ x ∈ Ioi t, 0 < f x) :
    0 < ∫ x in Ioi t, f x := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi t)] f :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ (hp x hx).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hf,
    inter_eq_self_of_subset_right (fun x hx ↦ (hp x hx).ne')]
  simp [Real.volume_Ioi]

theorem normalTail_pos (t : ℝ) : 0 < normalTail t :=
  integral_pos_on_tail (integrable_gaussianPDFReal 0 1).integrableOn
    (fun x _ ↦ gaussianPDFReal_pos _ _ x one_ne_zero)

private theorem integrable_firstMoment_normal :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
  convert! (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul
    normalFactor using 1
  ext x
  rw [normal_density]
  ring

theorem normal_tail_firstMoment (t : ℝ) :
    ∫ x in Ioi t, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 t := by
  have ht : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0))
    simpa only [normal_density, mul_zero, neg_zero] using (hh.const_mul normalFactor).neg
  have hd (x : ℝ) : HasDerivAt (fun y ↦ -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x := by
    simpa [Pi.neg_def] using (hasDerivAt_normalDensity x).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ ↦ hd x)
    integrable_firstMoment_normal.integrableOn ht

theorem normal_mills_strict (t : ℝ) : t * normalTail t < gaussianPDFReal 0 1 t := by
  have hconst : IntegrableOn (fun x ↦ t * gaussianPDFReal 0 1 x) (Ioi t) :=
    ((integrable_gaussianPDFReal 0 1).const_mul t).integrableOn
  have h := integral_pos_on_tail (integrable_firstMoment_normal.integrableOn.sub hconst)
    (fun x hx ↦ sub_pos.mpr (mul_lt_mul_of_pos_right hx (gaussianPDFReal_pos _ _ _ one_ne_zero)))
  simp only [Pi.sub_apply] at h
  rw [integral_sub integrable_firstMoment_normal.integrableOn hconst, normal_tail_firstMoment,
    integral_const_mul] at h
  exact sub_pos.mp h

/-- The assumption in the strict upper-branch odds result holds for standard normal quality. -/
theorem strictMono_normalHazard : StrictMono (hazard normalTail (gaussianPDFReal 0 1)) := by
  apply strictMono_of_deriv_pos
  intro t
  change 0 < deriv (fun x ↦ gaussianPDFReal 0 1 x / normalTail x) t
  have hd := ((hasDerivAt_normalDensity t).div (hasDerivAt_normalTail t) (normalTail_pos t).ne').deriv
  rw [Pi.div_def] at hd
  rw [hd]
  apply div_pos _ (sq_pos_of_pos (normalTail_pos t))
  have hh := mul_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) (sub_pos.mpr (normal_mills_strict t))
  nlinarith only [hh]

end MatchingDoors
