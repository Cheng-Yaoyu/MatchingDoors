module

public import MatchingDoors.Probability
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Equality in the proportional share-growth condition -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

/-- Density of the centered Laplace distribution with scale one. -/
noncomputable def laplaceDensity (t : ℝ) : ℝ := Real.exp (-|t|) / 2

theorem laplaceDensity_pos (t : ℝ) : 0 < laplaceDensity t := by
  unfold laplaceDensity
  positivity

theorem laplaceDensity_continuous : Continuous laplaceDensity := by
  unfold laplaceDensity
  fun_prop

theorem laplaceDensity_integrable : Integrable laplaceDensity := by
  rw [← integrableOn_univ, ← Ioi_union_Iic (a := (0 : ℝ)), integrableOn_union]
  constructor
  · exact IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).div_const 2)
      (fun t ht => by simp [laplaceDensity, abs_of_nonneg (le_of_lt ht)]) measurableSet_Ioi
  · exact IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).div_const 2)
      (fun t ht => by simp [laplaceDensity, abs_of_nonpos ht]) measurableSet_Iic

/-- Survival function of the centered Laplace distribution with scale one. -/
noncomputable def laplaceSurvival : ℝ → ℝ := tail laplaceDensity

theorem laplaceSurvival_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    laplaceSurvival t = Real.exp (-t) / 2 := by
  calc
    laplaceSurvival t = ∫ x in Ioi t, Real.exp (-x) / 2 :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => by simp [laplaceDensity, abs_of_nonneg (le_of_lt (lt_of_le_of_lt ht hx))])
    _ = Real.exp (-t) / 2 := by rw [integral_div, integral_exp_neg_Ioi]

theorem laplaceDensity_integral : ∫ t, laplaceDensity t = 1 := by
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi laplaceDensity_integrable,
    compl_Ioi, ← show laplaceSurvival 0 = ∫ x in Ioi 0, laplaceDensity x from rfl,
    laplaceSurvival_of_nonneg (le_refl 0)]
  have h : (∫ x in Iic 0, laplaceDensity x) = ∫ x in Iic 0, Real.exp x / 2 :=
    setIntegral_congr_fun measurableSet_Iic (fun x hx => by simp [laplaceDensity, abs_of_nonpos hx])
  rw [h, integral_div, integral_exp_Iic_zero]
  norm_num

theorem laplaceDensity_firstMoment_integrable : Integrable (fun t => t * laplaceDensity t) := by
  have hpos : IntegrableOn (fun t => t * laplaceDensity t) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun (h.div_const 2) (fun t ht => ?_) measurableSet_Ioi
    simp [laplaceDensity, abs_of_nonneg (le_of_lt ht), mul_div_assoc]
  rw [← integrableOn_univ, ← Ioi_union_Iic (a := (0 : ℝ)), integrableOn_union]
  refine ⟨hpos, ?_⟩
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
  simp only [Function.comp_def, laplaceDensity, abs_neg, neg_mul, neg_preimage, neg_Iic,
    neg_zero]
  exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos).neg

theorem laplaceDensity_firstMoment : (∫ t, t * laplaceDensity t) = 0 := by
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi laplaceDensity_firstMoment_integrable,
    compl_Ioi, ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp [laplaceDensity, integral_neg]

theorem laplaceSurvival_hasDerivAt_zero :
    HasDerivAt laplaceSurvival (-laplaceDensity 0) 0 :=
  hasDerivAt_tail laplaceDensity_integrable
    laplaceDensity_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    laplaceDensity_continuous.continuousAt

theorem laplace_hazard_zero : hazard laplaceSurvival laplaceDensity 0 = 1 := by
  norm_num [hazard, laplaceSurvival_of_nonneg (le_refl (0 : ℝ)), laplaceDensity]

/-- The sign of the quadratic term distinguishes the two share schedules. -/
noncomputable def equalityShare (q a : ℝ) : ℝ :=
  Real.exp ((a - 1) + q * (a - 1)^2) / 16

theorem equalityShare_hasDerivAt (q : ℝ) :
    HasDerivAt (equalityShare q) (equalityShare q 1) 1 := by
  have h := (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
  unfold equalityShare
  simpa using ((h.add ((h.pow 2).const_mul q)).exp.div_const 16)

theorem equalityShare_growth (q : ℝ) :
    deriv (equalityShare q) 1 / equalityShare q 1 =
      hazard laplaceSurvival laplaceDensity 0 := by
  rw [(equalityShare_hasDerivAt q).deriv, laplace_hazard_zero]
  norm_num [equalityShare]

/-- Locally the product can be realized with Heir share one half, Ace share twice the
product, and the remaining mass positive. -/
theorem equalityShare_feasible (q : ℝ) :
    ∀ᶠ a in nhds (1 : ℝ), 0 < equalityShare q a ∧ equalityShare q a < 1 / 4 := by
  have h : equalityShare q 1 < 1 / 4 := by norm_num [equalityShare]
  filter_upwards [(equalityShare_hasDerivAt q).continuousAt.eventually_lt
      continuousAt_const h] with a ha
  exact ⟨by unfold equalityShare; positivity, ha⟩

private theorem equalityShare_exchange (q a : ℝ) :
    exchange (equalityShare q a) laplaceSurvival a 1 =
      Real.exp ((a - 1) + q * (a - 1)^2 - |a - 1|) / 16 := by
  rw [Real.exp_sub]
  simp only [exchange, equalityShare, laplaceSurvival_of_nonneg (abs_nonneg _), Real.exp_neg,
    div_eq_mul_inv]
  ring

/-- At equality a negative quadratic term gives a strict maximum at the crossing. -/
theorem equalityShare_sub_strict_max {a : ℝ} (ha : a ≠ 1) :
    exchange (equalityShare (-1) a) laplaceSurvival a 1 <
      exchange (equalityShare (-1) 1) laplaceSurvival 1 1 := by
  rw [equalityShare_exchange, equalityShare_exchange]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
  have habs := le_abs_self (a - 1)
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.exp_lt_exp.mpr
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, abs_zero]
  nlinarith

/-- At equality a positive quadratic term raises the exchange share immediately to
the right of the crossing. -/
theorem equalityShare_add_right {a : ℝ} (ha : 1 < a) :
    exchange (equalityShare 1 1) laplaceSurvival 1 1 <
      exchange (equalityShare 1 a) laplaceSurvival a 1 := by
  rw [equalityShare_exchange, equalityShare_exchange, abs_of_nonneg (sub_nonneg.mpr ha.le)]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne')
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply Real.exp_lt_exp.mpr
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, abs_zero]
  nlinarith

theorem equalityShare_add_not_local_max :
    ¬ IsLocalMax (fun a => exchange (equalityShare 1 a) laplaceSurvival a 1) 1 := by
  intro h
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp h
  have hright : (1 : ℝ) < 1 + ε / 2 := by linarith
  have hdist : dist (1 + ε / 2 : ℝ) 1 < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hright.le)]
    linarith
  exact (not_lt_of_ge (hbound hdist)) (equalityShare_add_right hright)

end MatchingDoors
