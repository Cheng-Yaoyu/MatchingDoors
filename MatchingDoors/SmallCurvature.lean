module

public import MatchingDoors.CurvaturePanels
public import Mathlib.Analysis.Calculus.DSlope

/-! # Small curvature on a compact price interval

Proposition 6(ii) for a positive density with continuous, strictly increasing hazard.
The upper-branch formula also gives the right-hand slope at the crossing. -/

@[expose] public section

open Set Filter ProbabilityTheory MeasureTheory
open scoped Topology

namespace MatchingDoors

/-- On the upper branch the veto holder earns `w + a + k`, where `k = 0` for the Ace
and `k = b` for Both. The gap is divided by the quality standard deviation. -/
noncomputable def crraUpperGap (w b σ k γ a : ℝ) : ℝ :=
  CurvaturePanels.cutoff w b k γ a / σ

/-- Price derivative of the upper-branch gap in units of the quality scale. -/
noncomputable def crraUpperGapSlope (w b σ k γ a : ℝ) : ℝ :=
  CurvaturePanels.slope w b k γ a / σ

/-- Upper-branch log-ratio slope, including the right-hand formula at the crossing. -/
noncomputable def crraUpperRate (h : ℝ → ℝ) (w b σ γ a : ℝ) : ℝ :=
  h (crraUpperGap w b σ b γ a) * crraUpperGapSlope w b σ b γ a -
    h (crraUpperGap w b σ 0 γ a) * crraUpperGapSlope w b σ 0 γ a

private theorem hasDerivAt_gap {w b σ k a : ℝ} (γ : ℝ)
    (h₁ : 0 < 2 * (w + a + k)) (h₂ : 0 < 2 * w + a + b) :
    HasDerivAt (crraUpperGap w b σ k γ) (crraUpperGapSlope w b σ k γ a) a :=
  (CurvaturePanels.hasDerivAt_cutoff h₁ h₂).div_const σ

/-- Subtracting utility at income one removes the CRRA normalization constant.
The divided difference of exp also gives the log case at curvature one. -/
private theorem crra_sub_one {I : ℝ} (hI : 0 < I) (γ : ℝ) :
    crra γ I - crra γ 1 = Real.log I * dslope Real.exp 0 (Real.log I * (1 - γ)) := by
  by_cases hγ : γ = 1
  · simp [hγ, crra, Real.deriv_exp]
  · have h := sub_smul_dslope Real.exp 0 (Real.log I * (1 - γ))
    simp only [sub_zero, smul_eq_mul, Real.exp_zero] at h
    simp [crra, hγ, Real.one_rpow, Real.rpow_def_of_pos hI]
    field_simp [sub_ne_zero.mpr (Ne.symm hγ)]
    linarith only [h]

private theorem continuous_dslope_exp : Continuous (dslope Real.exp 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.mpr (Real.differentiableAt_exp)
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

/-- Joint continuity of CRRA *differences* at all curvatures, including log utility. -/
theorem continuousAt_crra_difference {α : Type*} [TopologicalSpace α] {x : α}
    {γ X Y : α → ℝ} (hγ : ContinuousAt γ x) (hX : ContinuousAt X x) (hY : ContinuousAt Y x)
    (hpX : 0 < X x) (hpY : 0 < Y x) :
    ContinuousAt (fun z ↦ crra (γ z) (X z) - crra (γ z) (Y z)) x := by
  have hnorm (F : α → ℝ) (hF : ContinuousAt F x) (hp : 0 < F x) :
      ContinuousAt (fun z ↦ crra (γ z) (F z) - crra (γ z) 1) x := by
    have hlog := hF.log hp.ne'
    apply (hlog.mul (continuous_dslope_exp.continuousAt.comp
      (hlog.mul (continuousAt_const.sub hγ)))).congr_of_eventuallyEq
    filter_upwards [hF.eventually (lt_mem_nhds hp)] with z hz
    exact crra_sub_one hz (γ z)
  simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using (hnorm X hX hpX).sub (hnorm Y hY hpY)

/-- Joint continuity of the upper-branch log-ratio slope at every admissible price
and curvature, including the crossing and log utility. -/
theorem continuousAt_crraUpperRate {h : ℝ → ℝ} {w b σ γ a : ℝ}
    (hh : Continuous h) (hw : 0 < w) (hb : 0 < b) (ha : b ≤ a) :
    ContinuousAt (fun z : ℝ × ℝ ↦ crraUpperRate h w b σ z.1 z.2) (γ, a) := by
  have hY : ContinuousAt (fun z : ℝ × ℝ ↦ 2 * w + z.2 + b) (γ, a) := by fun_prop
  have hYp : 0 < 2 * w + a + b := by linarith
  have hpiece (k : ℝ) (hk : 0 ≤ k) : ContinuousAt
      (fun z : ℝ × ℝ ↦ h (crraUpperGap w b σ k z.1 z.2) * crraUpperGapSlope w b σ k z.1 z.2) (γ, a) := by
    have hZ : ContinuousAt (fun z : ℝ × ℝ ↦ 2 * (w + z.2 + k)) (γ, a) := by fun_prop
    have hZp : 0 < 2 * (w + a + k) := by linarith
    have hT := (continuousAt_crra_difference continuousAt_fst hZ hY hZp hYp).div_const σ
    have hP := ((continuousAt_const (y := (2 : ℝ))).mul
      (hZ.rpow continuousAt_fst.neg (Or.inl hZp.ne'))).sub
      (hY.rpow continuousAt_fst.neg (Or.inl hYp.ne'))
    exact (hh.continuousAt.comp hT).mul (hP.div_const σ)
  exact (hpiece b hb.le).sub (hpiece 0 le_rfl)

private theorem rate_zero_pos {h : ℝ → ℝ} {w b σ : ℝ} (a : ℝ) (hh : StrictMono h)
    (hb : 0 < b) (hσ : 0 < σ) : 0 < crraUpperRate h w b σ 0 a := by
  have hx : crraUpperGap w b σ 0 0 a = (a - b) / σ := by simp [crraUpperGap, CurvaturePanels.cutoff, crra]; ring
  have hd : crraUpperGap w b σ b 0 a = (a + b) / σ := by simp [crraUpperGap, CurvaturePanels.cutoff, crra]; ring
  have ht := hh (div_lt_div_of_pos_right (show a - b < a + b by linarith) hσ)
  simpa [crraUpperRate, hx, hd, crraUpperGapSlope, CurvaturePanels.slope, sub_pos, hσ] using
    (mul_lt_mul_of_pos_right ht (one_div_pos.mpr hσ))

private theorem upper_ratio_eq {S : ℝ → ℝ} {w b σ γ a : ℝ} (hb : 0 < b) (ha : b ≤ a) :
    utilityRatio (crra γ) (fun x ↦ S (x / σ)) w a b =
      S (crraUpperGap w b σ 0 γ a) / S (crraUpperGap w b σ b γ a) := by
  rw [utilityRatio, exchangeThreshold_of_ge _ _ ha,
    diagonalThreshold_of_nonneg _ _ (by linarith)]
  simp only [crraUpperGap, CurvaturePanels.cutoff, add_zero, mul_add]

/-- The model's log exchange ratio has this derivative on the upper branch.
At the crossing the derivative is taken from the right. -/
theorem hasDerivWithinAt_crraUpperLogRatio {S f : ℝ → ℝ} {w b σ γ a : ℝ}
    (hw : 0 < w) (hb : 0 < b) (ha : b ≤ a)
    (hS : ∀ t, HasDerivAt S (-f t) t) (hp : ∀ t, 0 < S t) :
    HasDerivWithinAt (fun x ↦ Real.log (utilityRatio (crra γ) (fun t ↦ S (t / σ)) w x b))
      (crraUpperRate (hazard S f) w b σ γ a) (Ici b) a := by
  have hD : HasDerivAt (fun x ↦ Real.log
      (S (crraUpperGap w b σ 0 γ x) / S (crraUpperGap w b σ b γ x)))
      (crraUpperRate (hazard S f) w b σ γ a) a :=
    hasDerivAt_log_ratio (hasDerivAt_gap γ (by linarith) (by linarith))
      (hasDerivAt_gap γ (by linarith) (by linarith)) (hS _) (hS _) (hp _).ne' (hp _).ne'
  exact hD.hasDerivWithinAt.congr (fun x hx ↦ congrArg Real.log (upper_ratio_eq hb hx))
    (congrArg Real.log (upper_ratio_eq hb ha))

/-- Proposition 6(ii) for a differentiable positive survival with continuous strictly
increasing hazard. The price cap is arbitrary and a single bound works for every price. -/
theorem exists_small_curvature_of_hazard {S f : ℝ → ℝ} {w b σ A : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ)
    (hS : ∀ t, HasDerivAt S (-f t) t) (hp : ∀ t, 0 < S t)
    (hh : Continuous (hazard S f)) (hm : StrictMono (hazard S f)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 0 ≤ γ → γ < ε →
      StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ S (x / σ)) w a b) (Icc b A) := by
  let R := crraUpperRate (hazard S f) w b σ
  have he : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ a ∈ Icc b A, 0 < R γ a :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha ↦
      (continuousAt_crraUpperRate (σ := σ) hh hw hb ha.1).eventually
        (lt_mem_nhds (rate_zero_pos a hm hb hσ))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε, hε, fun γ hγ hγε ↦ ?_⟩
  have hr := hball (show γ ∈ Metric.ball (0 : ℝ) ε by simpa [Real.dist_eq, abs_of_nonneg hγ])
  let L := fun a ↦ Real.log (utilityRatio (crra γ) (fun x ↦ S (x / σ)) w a b)
  have hD (a : ℝ) (ha : a ∈ Icc b A) : HasDerivWithinAt L (R γ a) (Icc b A) a :=
    (hasDerivWithinAt_crraUpperLogRatio hw hb ha.1 hS hp).mono Icc_subset_Ici_self
  have hmono : StrictMonoOn L (Icc b A) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
    (fun a ha ↦ (hD a ha).continuousWithinAt)
    (fun a ha ↦ (hD a (interior_subset ha)).mono interior_subset)
    (fun a ha ↦ hr a (interior_subset ha))
  intro x hx y hy hxy
  exact (Real.log_lt_log_iff (div_pos (hp _) (hp _)) (div_pos (hp _) (hp _))).mp (hmono hx hy hxy)

/-- Proposition 6(ii) for a positive integrable density. Continuity of the hazard
implies continuity of the density and gives the required survival derivative. -/
theorem exists_small_curvature_of_density {f : ℝ → ℝ} {w b A : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hf : Integrable f) (hfpos : ∀ t, 0 < f t)
    (hc : Continuous (hazard (tail f) f)) (hm : StrictMono (hazard (tail f) f)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 0 ≤ γ → γ < ε →
      StrictMonoOn (fun a ↦ utilityRatio (crra γ) (tail f) w a b) (Icc b A) := by
  have hpos (t : ℝ) : 0 < tail f t := by
    have hlt := tail_strictAntiOn (l := t) (r := t + 1) hf (fun x _ ↦ hfpos x)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    exact lt_of_le_of_lt (integral_nonneg (fun x ↦ (hfpos x).le)) hlt
  have htail : Continuous (tail f) := by
    have h := intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable) 0
    convert continuous_const.sub h using 1
    funext t
    change tail f t = tail f 0 - ∫ x in 0..t, f x
    linarith [tail_sub hf 0 t]
  have hcf : Continuous f := by
    convert hc.mul htail using 1
    funext t
    exact (div_mul_cancel₀ _ (hpos t).ne').symm
  have hder (t : ℝ) := hasDerivAt_tail hf hcf.stronglyMeasurable.stronglyMeasurableAtFilter
    (hcf.continuousAt (x := t))
  simpa using exists_small_curvature_of_hazard (A := A) hw hb (by norm_num : (0 : ℝ) < 1)
    hder hpos hc hm

/-- Normal shocks as a special case of Proposition 6(ii), for any finite upper price. -/
theorem exists_small_curvature_normal {w b σ A : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hσ : 0 < σ) (_hA : b < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 0 ≤ γ → γ < ε →
      StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
        (Icc b A) := by
  apply exists_small_curvature_of_hazard hw hb hσ hasDerivAt_normalTail normalTail_pos
    _ strictMono_normalHazard
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_normalDensity t).continuousAt.div (hasDerivAt_normalTail t).continuousAt
      (normalTail_pos t).ne'

/-- For a normal spark, sufficiently small positive curvature gives a strictly
increasing exchange ratio on `[b, 3 * b]`. -/
theorem exists_small_curvature {w b σ : ℝ} (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, 0 < γ → γ < ε →
      StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
        (Icc b (3 * b)) := by
  obtain ⟨ε, he, h⟩ := exists_small_curvature_normal hw hb hσ (by linarith : b < 3 * b)
  exact ⟨ε, he, fun γ hγ ↦ h γ hγ.le⟩

end MatchingDoors
