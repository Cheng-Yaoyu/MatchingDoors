module

public import MatchingDoors.CurvaturePanels
public import MatchingDoors.SmallCurvature

/-! # Large base income in the upper-branch exchange ratio -/

@[expose] public section

open Filter Set ProbabilityTheory Asymptotics
open scoped Topology

namespace MatchingDoors.LargeIncome

private theorem power_increment (p c : ℝ) :
    Tendsto (fun x : ℝ ↦ x * ((1 + c / x) ^ p - 1)) atTop (𝓝 (p * c)) := by
  have ha : HasDerivAt (fun z : ℝ ↦ 1 + c * z) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
  have hp : HasDerivAt (fun z : ℝ ↦ (1 + c * z) ^ p) (p * c) 0 := by
    have h : HasDerivAt (fun x : ℝ ↦ x ^ p) p (1 + c * 0) := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
    simpa [Function.comp_def] using h.comp 0 ha
  simpa [div_eq_mul_inv, Function.comp_def] using
    hp.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

private theorem eventually_power_shift (p c : ℝ) :
    (fun x : ℝ ↦ (x + c) ^ p) =ᶠ[atTop]
      (fun x ↦ x ^ p * (1 + c / x) ^ p) := by
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with x hx
  have hx₀ : 0 < x := (le_max_left ..).trans_lt hx
  have hxc : 0 < x + c := by linarith [(le_max_right 0 (-c)).trans_lt hx]
  have heq : x * (1 + c / x) = x + c := by field_simp
  have hp : 0 ≤ 1 + c / x := nonneg_of_mul_nonneg_right (heq ▸ hxc.le) hx₀
  rw [← Real.mul_rpow hx₀.le hp, heq]

private theorem shifted_power (p c : ℝ) :
    Tendsto (fun x : ℝ ↦ (x + c) ^ p / x ^ p) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c |>.const_add 1
  have hp : Tendsto (fun x : ℝ ↦ (1 + c / x) ^ p) atTop (𝓝 1) := by
    simpa using h.rpow_const (p := p) (Or.inl one_ne_zero)
  apply hp.congr'
  filter_upwards [eventually_power_shift p c, eventually_gt_atTop (0 : ℝ)] with x hxc hx
  simp [hxc, (Real.rpow_pos_of_pos hx p).ne']

private theorem shifted_power_difference (p c d : ℝ) :
    Tendsto (fun x : ℝ ↦ ((x + c) ^ p - (x + d) ^ p) / x ^ (p - 1))
      atTop (𝓝 (p * (c - d))) := by
  have h := (power_increment p c).sub (power_increment p d)
  convert h.congr' ?_ using 2
  · ring
  · filter_upwards [eventually_power_shift p c, eventually_power_shift p d,
      eventually_gt_atTop (0 : ℝ)] with x hc hd hx
    rw [hc, hd, sub_eq_add_neg p, Real.rpow_add hx, Real.rpow_neg hx.le, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hx p).ne']
    ring

/-- Incomes with fixed offsets, measured relative to twice the base income. -/
noncomputable def incomeCutoff (γ c d x : ℝ) : ℝ :=
  crra γ (x + c) - crra γ (x + d)

noncomputable def incomeSlope (γ c d x : ℝ) : ℝ :=
  2 * (x + c) ^ (-γ) - (x + d) ^ (-γ)

private theorem cutoff_scaled {γ : ℝ} (hγ : γ < 1) (c d : ℝ) :
    Tendsto (fun x : ℝ ↦ incomeCutoff γ c d x / x ^ (-γ)) atTop (𝓝 (c - d)) := by
  have h := (shifted_power_difference (1 - γ) c d).div_const (1 - γ)
  have hden : 1 - γ ≠ 0 := by linarith
  convert h using 2
  · unfold incomeCutoff crra
    rw [ite_eq_right hγ.ne, ite_eq_right hγ.ne, show 1 - γ - 1 = -γ by ring]
    ring
  · field_simp

private theorem slope_scaled (γ c d : ℝ) :
    Tendsto (fun x : ℝ ↦ incomeSlope γ c d x / x ^ (-γ)) atTop (𝓝 1) := by
  convert ((shifted_power (-γ) c).const_mul 2).sub (shifted_power (-γ) d) using 2
  · unfold incomeSlope
    ring
  · norm_num

private theorem slope_diff_scaled (γ c d e : ℝ) :
    Tendsto (fun x : ℝ ↦ (incomeSlope γ c e x - incomeSlope γ d e x) / x ^ (-γ - 1))
      atTop (𝓝 (-2 * γ * (c - d))) := by
  convert (shifted_power_difference (-γ) c d).const_mul 2 using 2
  · unfold incomeSlope
    ring
  · ring

private theorem negative_power_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ x ^ (-γ)) atTop (𝓝 0) := by
  refine ((tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const_nhds_zero hγ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]

private theorem cutoff_zero {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (c d : ℝ) :
    Tendsto (incomeCutoff γ c d) atTop (𝓝 0) := by
  have h := (cutoff_scaled hγ₁ c d).mul (negative_power_zero hγ)
  refine (mul_zero (c - d) ▸ h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'

private theorem hazard_cutoff_scaled {h : ℝ → ℝ} {h₁ γ : ℝ} (hh : HasDerivAt h h₁ 0)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (c d : ℝ) :
    Tendsto (fun x : ℝ ↦ (h (incomeCutoff γ c d x) - h 0) / x ^ (-γ))
      atTop (𝓝 (h₁ * (c - d))) := by
  let T := incomeCutoff γ c d
  have hz := cutoff_zero hγ hγ₁ c d
  have hb : T =O[atTop] fun x : ℝ ↦ x ^ (-γ) :=
    isBigO_of_div_tendsto_nhds
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by simp [(Real.rpow_pos_of_pos hx _).ne'])
      _ (cutoff_scaled hγ₁ c d)
  have ho : (fun x ↦ h (T x) - h 0 - h₁ * T x) =o[atTop] (fun x : ℝ ↦ x ^ (-γ)) := by
    apply IsLittleO.trans_isBigO _ hb
    simpa [T, Function.comp_def, mul_comm] using hh.isLittleO.comp_tendsto hz
  have he : Tendsto (fun x : ℝ ↦ (h (T x) - h 0 - h₁ * T x) / x ^ (-γ)) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  convert he.add ((cutoff_scaled hγ₁ c d).const_mul h₁) using 2
  · unfold T
    ring
  · simp

/-- The upper-branch derivative splits into a hazard effect and a slope effect. -/
noncomputable def hazardEffect (h : ℝ → ℝ) (γ a b x : ℝ) : ℝ :=
  ((h (incomeCutoff γ (2 * a + 2 * b) (a + b) x) -
      h (incomeCutoff γ (2 * a) (a + b) x)) / x ^ (-γ)) *
    (incomeSlope γ (2 * a + 2 * b) (a + b) x / x ^ (-γ))

noncomputable def slopeEffect (h : ℝ → ℝ) (γ a b x : ℝ) : ℝ :=
  h (incomeCutoff γ (2 * a) (a + b) x) *
    ((incomeSlope γ (2 * a + 2 * b) (a + b) x - incomeSlope γ (2 * a) (a + b) x) /
      x ^ (-γ - 1))

noncomputable def rate (h : ℝ → ℝ) (γ a b x : ℝ) : ℝ :=
  h (incomeCutoff γ (2 * a + 2 * b) (a + b) x) * incomeSlope γ (2 * a + 2 * b) (a + b) x -
    h (incomeCutoff γ (2 * a) (a + b) x) * incomeSlope γ (2 * a) (a + b) x

theorem scaled_rate {h : ℝ → ℝ} {γ a b x : ℝ} (hx : 0 < x) :
    rate h γ a b x / x ^ (-2 * γ) =
      hazardEffect h γ a b x + slopeEffect h γ a b x * x ^ (γ - 1) := by
  unfold rate hazardEffect slopeEffect
  rw [show -2 * γ = -γ + -γ by ring, Real.rpow_add hx,
    sub_eq_add_neg γ, sub_eq_add_neg (-γ), Real.rpow_add hx, Real.rpow_add hx,
    Real.rpow_neg hx.le γ]
  field_simp [(Real.rpow_pos_of_pos hx γ).ne', (Real.rpow_pos_of_pos hx (-(1 : ℝ))).ne']
  ring

/-- After scaling by `(2w)^(-2γ)`, the two coefficients converge to `2b h'(0)` and
`-4bγ h(0)`. The second carries the additional factor `(2w)^(γ-1)`. -/
theorem effect_limits {h : ℝ → ℝ} {h₁ γ : ℝ} (hh : HasDerivAt h h₁ 0)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (a b : ℝ) :
    Tendsto (hazardEffect h γ a b) atTop (𝓝 (2 * b * h₁)) ∧
    Tendsto (slopeEffect h γ a b) atTop (𝓝 (-4 * b * γ * h 0)) := by
  constructor
  · have hD := hazard_cutoff_scaled hh hγ hγ₁ (2 * a + 2 * b) (a + b)
    have hX := hazard_cutoff_scaled hh hγ hγ₁ (2 * a) (a + b)
    convert (hD.sub hX).mul (slope_scaled γ (2 * a + 2 * b) (a + b)) using 2
    · unfold hazardEffect
      ring
    · ring
  · have hc := hh.continuousAt.tendsto.comp (cutoff_zero hγ hγ₁ (2 * a) (a + b))
    convert hc.mul (slope_diff_scaled γ (2 * a + 2 * b) (2 * a) (a + b)) using 2
    · rfl
    · ring

theorem scaled_rate_limit {h : ℝ → ℝ} {h₁ γ : ℝ} (hh : HasDerivAt h h₁ 0)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (a b : ℝ) :
    Tendsto (fun x ↦ rate h γ a b x / x ^ (-2 * γ)) atTop (𝓝 (2 * b * h₁)) := by
  obtain ⟨hhaz, hslope⟩ := effect_limits hh hγ hγ₁ a b
  have hz : Tendsto (fun x : ℝ ↦ x ^ (γ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using negative_power_zero (sub_pos.mpr hγ₁)
  have hlim := hhaz.add (hslope.mul hz)
  rw [mul_zero, add_zero] at hlim
  exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ (scaled_rate hx).symm)

/-- Normal hazard at any strictly positive standard deviation. -/
noncomputable def scaledNormalHazard (σ x : ℝ) : ℝ := CurvaturePanels.normalHazard (x / σ) / σ

theorem scaledNormalHazard_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < scaledNormalHazard σ x :=
  div_pos (CurvaturePanels.normalHazard_pos _) hσ

theorem scaledNormalHazard_strictMono {σ : ℝ} (hσ : 0 < σ) : StrictMono (scaledNormalHazard σ) :=
  fun _ _ hxy ↦ div_lt_div_of_pos_right
    (strictMono_normalHazard (div_lt_div_of_pos_right hxy hσ)) hσ

private theorem normalHazard_hasDerivAt (x : ℝ) :
    HasDerivAt CurvaturePanels.normalHazard
      (CurvaturePanels.normalHazard x * (CurvaturePanels.normalHazard x - x)) x := by
  unfold CurvaturePanels.normalHazard hazard
  convert (hasDerivAt_normalDensity x).div (hasDerivAt_normalTail x) (normalTail_pos x).ne' using 1
  field_simp [(normalTail_pos x).ne']
  ring

private theorem scaledNormalHazard_hasDerivAt {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (scaledNormalHazard σ)
      (scaledNormalHazard σ x * (scaledNormalHazard σ x - x / σ ^ 2)) x := by
  have hh : HasDerivAt (fun t : ℝ ↦ t / σ) (1 / σ) x := (hasDerivAt_id x).div_const σ
  convert ((normalHazard_hasDerivAt (x / σ)).comp x hh).div_const σ using 1
  · rfl
  · unfold scaledNormalHazard
    field_simp [hσ.ne']

theorem scaledNormalHazard_hasDerivAt_zero {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (scaledNormalHazard σ) (scaledNormalHazard σ 0 ^ 2) 0 := by
  simpa [pow_two] using scaledNormalHazard_hasDerivAt hσ 0

/-- On a compact interval the Gaussian hazard grows at a uniform positive minimum rate. -/
theorem exists_normalHazard_lower_slope {σ K : ℝ} (hσ : 0 < σ) (_hK : 0 < K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc 0 K, ∀ y ∈ Icc 0 K, x ≤ y →
      m * (y - x) ≤ scaledNormalHazard σ y - scaledNormalHazard σ x := by
  let h := scaledNormalHazard σ
  let slope := fun x : ℝ ↦ h x * (h x - x / σ ^ 2)
  have hd (x : ℝ) : HasDerivAt h (slope x) x := scaledNormalHazard_hasDerivAt hσ x
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hs : Continuous slope := hc.mul (hc.sub (continuous_id.div_const _))
  have hp (x : ℝ) : 0 < slope x := by
    apply mul_pos (scaledNormalHazard_pos hσ x)
    apply sub_pos.mpr
    have ht : x / σ < CurvaturePanels.normalHazard (x / σ) :=
      (lt_div_iff₀ (normalTail_pos _)).mpr (normal_mills_strict _)
    change x / σ ^ 2 < CurvaturePanels.normalHazard (x / σ) / σ
    convert div_lt_div_of_pos_right ht hσ using 1
    ring
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le' hs.continuousOn (fun x _ ↦ hp x)
  refine ⟨m, hm, fun x hx y hy hxy ↦ ?_⟩
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope h slope hxy hc.continuousOn (fun t _ ↦ hd t)
  have hb := hmin c ⟨hx.1.trans hc'.1.le, hc'.2.le.trans hy.2⟩
  rw [he] at hb
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hb

theorem rate_eq_crraUpperRate (w b σ γ a : ℝ) :
    rate (scaledNormalHazard σ) γ a b (2 * w) =
      crraUpperRate CurvaturePanels.normalHazard w b σ γ a := by
  have hD : 2 * w + (2 * a + 2 * b) = 2 * (w + a + b) := by ring
  have hX : 2 * w + 2 * a = 2 * (w + a + 0) := by ring
  have hY : 2 * w + (a + b) = 2 * w + a + b := by ring
  unfold rate scaledNormalHazard crraUpperRate crraUpperGapSlope crraUpperGap incomeCutoff incomeSlope
    CurvaturePanels.cutoff CurvaturePanels.slope
  rw [hD, hX, hY]
  ring

/-- The upper-branch log-exchange-ratio slope divided by `(2w)^(-2γ)` tends to
`2b hσ'(0) = 2b hσ(0)^2` as base income increases, at each fixed price. -/
theorem crraUpperRate_limit {γ σ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (hσ : 0 < σ) (a b : ℝ) :
    Tendsto (fun w ↦ crraUpperRate CurvaturePanels.normalHazard w b σ γ a / (2 * w) ^ (-2 * γ))
      atTop (𝓝 (2 * b * scaledNormalHazard σ 0 ^ 2)) := by
  have hw : Tendsto (fun w : ℝ ↦ 2 * w) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).mpr tendsto_id
  simpa only [Function.comp_def, rate_eq_crraUpperRate] using
    (scaled_rate_limit (scaledNormalHazard_hasDerivAt_zero hσ) hγ hγ₁ a b).comp hw

theorem eventually_scaledNormal_rate_positive {γ b σ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hb : 0 < b) (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ x in atTop, 0 < rate (scaledNormalHazard σ) γ a b x := by
  have hh := scaledNormalHazard_hasDerivAt_zero hσ
  have hp := scaledNormalHazard_pos hσ 0
  have he := (scaled_rate_limit hh hγ hγ₁ a b).eventually (lt_mem_nhds (show
      0 < 2 * b * scaledNormalHazard σ 0 ^ 2 by positivity))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with x h hx
  have ht := Real.rpow_pos_of_pos hx (-2 * γ)
  simpa using (lt_div_iff₀ ht).mp (show 0 < rate (scaledNormalHazard σ) γ a b x / _ from h)

theorem eventually_crraUpperRate_positive {γ b σ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hb : 0 < b) (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ w in atTop, 0 < crraUpperRate CurvaturePanels.normalHazard w b σ γ a := by
  have hw : Tendsto (fun w : ℝ ↦ 2 * w) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : 0 < (2 : ℝ))).mpr tendsto_id
  simpa only [rate_eq_crraUpperRate] using
    hw.eventually (eventually_scaledNormal_rate_positive hγ hγ₁ hb hσ a)

/-- At each fixed upper-branch price the normal exchange ratio eventually has positive
logarithmic price derivative. At `a = b` the derivative is from above. -/
theorem eventually_normal_logRatio_priceSlope_positive {γ a b σ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hb : 0 < b) (hσ : 0 < σ) (ha : b ≤ a) :
    ∀ᶠ w in atTop, 0 < derivWithin
      (fun t ↦ Real.log (utilityRatio (crra γ) (fun z ↦ normalTail (z / σ)) w t b)) (Ici b) a := by
  filter_upwards [eventually_crraUpperRate_positive hγ hγ₁ hb hσ a,
    eventually_gt_atTop (0 : ℝ)] with w hr hw
  have hd := hasDerivWithinAt_crraUpperLogRatio (γ := γ) (σ := σ) hw hb ha
    hasDerivAt_normalTail normalTail_pos
  rw [hd.derivWithin (uniqueDiffOn_Ici b a ha)]
  exact hr

end MatchingDoors.LargeIncome
