module

public import MatchingDoors.CurvatureCutoff
public import MatchingDoors.IncomeBounds
public import MatchingDoors.LargeIncome

/-! # The large-income limit of the initial curvature bound

For normal shocks, every closed curvature interval below one eventually gives strict
increase throughout a fixed compact upper price branch. The income needed can depend on
the curvature cap.
-/

@[expose] public section

open Filter Set
open scoped Topology
open MatchingDoors.LargeIncome

namespace MatchingDoors

/-- A secant bound for the hazard and bounds on the two slopes give a lower bound
for the log-ratio derivative. -/
private theorem rate_lower_bound {h : ℝ → ℝ} {T D U p m M A B : ℝ}
    (hTD : T ≤ D) (hU : 0 < U) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hhT : 0 ≤ h T) (hhM : h T ≤ M) (hh : m * (D - T) ≤ h D - h T)
    (hB : p / 2 ≤ B) (hAB : A - B ≤ 2 * (1 / U) * (D - T)) :
    (D - T) * (m / 2 * p - 2 * M / U) ≤ h D * B - h T * A := by
  have hgap := sub_nonneg.mpr hTD
  have hcost : h T * (A - B) ≤ M * (2 * (1 / U) * (D - T)) :=
    (mul_le_mul_of_nonneg_left hAB hhT).trans
      (mul_le_mul_of_nonneg_right hhM (by positivity))
  have hbenefit : m * (D - T) * (p / 2) ≤ (h D - h T) * B :=
    mul_le_mul hh hB (by positivity) ((mul_nonneg hm hgap).trans hh)
  have hfactor :
      (D - T) * (m / 2 * p - 2 * M / U) =
        m * (D - T) * (p / 2) - M * (2 * (1 / U) * (D - T)) := by ring
  rw [hfactor]
  calc
    _ ≤ (h D - h T) * B - h T * (A - B) := sub_le_sub hbenefit hcost
    _ = _ := by ring

private theorem tendsto_income_times_marginal {c : ℝ} (hc : c < 1) :
    Tendsto (fun w : ℝ ↦ w * (3 * w) ^ (-c)) atTop atTop := by
  have h := (tendsto_const_mul_atTop_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-c))).mpr
    (tendsto_rpow_atTop (sub_pos.mpr hc))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  change 3 ^ (-c) * w ^ (1 - c) = w * (3 * w) ^ (-c)
  rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one, Real.mul_rpow (by norm_num) hw.le]
  ring

private theorem tendsto_upper_income_bound_atTop (K : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hc₁ : c < 1) : Tendsto (fun w : ℝ ↦ 2 * w * (2 * w + K) ^ (-c)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_income_times_marginal hc₁)
  filter_upwards [eventually_gt_atTop (max 0 K), eventually_gt_atTop (-K)] with w hw hwK
  have hwpos := (le_max_left 0 K).trans_lt hw
  have ht : 0 < 2 * w + K := by linarith
  have ht' : 2 * w + K ≤ 3 * w := by linarith [(le_max_right 0 K).trans_lt hw]
  exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos ht ht' (neg_nonpos.mpr hc))
    (Real.rpow_nonneg (by positivity) _) (by positivity)

/-- The lower bound for the income and marginal utility product on `[b,3b]`
diverges for every curvature cap in `[0,1)`. -/
theorem tendsto_crraUpper_income_bound_atTop (b : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hc₁ : c < 1) : Tendsto (fun w : ℝ ↦ 2 * w * (2 * w + 8 * b) ^ (-c)) atTop atTop :=
  tendsto_upper_income_bound_atTop (8 * b) hc hc₁

private theorem crraUpper_income_bound {w b A a c : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (ha : a ∈ Icc b A) (hc : 0 ≤ c) :
    2 * w * (2 * w + 2 * (A + b)) ^ (-c) ≤
      (2 * w + 2 * a) * (2 * w + (2 * a + 2 * b)) ^ (-c) := by
  have hV : 0 < 2 * w + (2 * a + 2 * b) := by linarith [ha.1]
  have hVA : 2 * w + (2 * a + 2 * b) ≤ 2 * w + 2 * (A + b) := by linarith [ha.2]
  exact mul_le_mul (by linarith [ha.1])
    (Real.rpow_le_rpow_of_nonpos hV hVA (neg_nonpos.mpr hc))
    (Real.rpow_nonneg (hV.trans_le hVA).le _) (by linarith [ha.1])

/-- The income and marginal utility product has a common lower bound for all
prices in `[b,3b]`. -/
theorem crraUpper_income_bound_three_mul {w b a c : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (ha : a ∈ Icc b (3 * b)) (hc : 0 ≤ c) :
    2 * w * (2 * w + 8 * b) ^ (-c) ≤
      (2 * w + 2 * a) * (2 * w + (2 * a + 2 * b)) ^ (-c) := by
  simpa only [show 2 * (3 * b + b) = 8 * b by ring] using crraUpper_income_bound hw hb ha hc

/-- A normal hazard gives a common lower bound for the log-ratio derivative on
`[b,A]` and all curvatures in `[0,1]`. For `A = 3 * b`, the income threshold
is `max (2 * b) (1 / 2)` and the hazard is bounded on `[0,4 * b]`. -/
theorem exists_crraUpperRate_lower_bound {b A σ : ℝ} (hb : 0 < b) (hA : b ≤ A)
    (hσ : 0 < σ) :
    ∃ m > 0, ∀ w ≥ max ((A + b) / 2) (1 / 2), ∀ γ ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc b A,
      (crra γ (2 * w + (2 * a + 2 * b)) - crra γ (2 * w + 2 * a)) *
          (m / 2 * (2 * w + (2 * a + 2 * b)) ^ (-γ) -
            2 * scaledNormalHazard σ (A + b) / (2 * w + 2 * a)) ≤
        crraUpperRate CurvaturePanels.normalHazard w b σ γ a := by
  let h := scaledNormalHazard σ
  let K := A + b
  obtain ⟨m, hm, hinc⟩ := exists_normalHazard_lower_slope hσ (show 0 < K by dsimp [K]; linarith)
  refine ⟨m, hm, ?_⟩
  intro w hw γ hγ a ha
  have hw₁ := (le_max_right ((A + b) / 2) (1 / 2)).trans hw
  have hwK := (le_max_left ((A + b) / 2) (1 / 2)).trans hw
  let W := 2 * w + (a + b)
  let U := 2 * w + 2 * a
  let V := 2 * w + (2 * a + 2 * b)
  let T := crra γ U - crra γ W
  let D := crra γ V - crra γ W
  have hW : 1 ≤ W := by dsimp [W]; linarith [ha.1]
  have hWU : W ≤ U := by dsimp [W, U]; linarith [ha.1]
  have hUV : U < V := by dsimp [U, V]; linarith
  have hVW : V ≤ (3 / 2) * W := by dsimp [V, W]; linarith [ha.2]
  have hWpos := zero_lt_one.trans_le hW
  have hU := hWpos.trans_le hWU
  have hV := hU.trans hUV
  have hTD : T < D := sub_lt_sub_right (crra_strictMonoOn γ hU hV hUV) _
  have hT : 0 ≤ T := sub_nonneg.mpr ((crra_strictMonoOn γ).monotoneOn hWpos hU hWU)
  have hDK : D ≤ K := by
    refine (crra_gap_le_income_gap hW (hWU.trans hUV.le) hγ.1).trans ?_
    dsimp [V, W, K]
    linarith [ha.2]
  have hdiff : D - T = crra γ V - crra γ U := by dsimp [D, T]; ring
  rw [← rate_eq_crraUpperRate]
  change (crra γ V - crra γ U) * (m / 2 * V ^ (-γ) - 2 * h K / U) ≤ _
  rw [← hdiff]
  apply rate_lower_bound (h := h) (T := T) (D := D) (U := U) (p := V ^ (-γ))
    (m := m) (M := h K) hTD.le hU (Real.rpow_nonneg hV.le _) hm.le
    (scaledNormalHazard_pos hσ T).le ((scaledNormalHazard_strictMono hσ).monotone (hTD.le.trans hDK))
    (hinc T ⟨hT, hTD.le.trans hDK⟩ D ⟨hT.trans hTD.le, hDK⟩ hTD.le)
    (crra_rpow_half_le_slope hWpos (hWU.trans hUV.le) hVW hγ.1 hγ.2)
  change (2 * U ^ (-γ) - W ^ (-γ)) - (2 * V ^ (-γ) - W ^ (-γ)) ≤ 2 * (1 / U) * (D - T)
  rw [hdiff]
  linarith only [crra_rpow_sub_le_gap hU hUV.le hγ.2]

/-- On `[b,3b]`, the hazard maximum at `4b` gives a lower bound for the
log-ratio derivative as soon as base income reaches `max (2 * b) (1 / 2)`. -/
theorem exists_crraUpperRate_lower_bound_three_mul {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    ∃ m > 0, ∀ w ≥ max (2 * b) (1 / 2), ∀ γ ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ Icc b (3 * b),
      (crra γ (2 * w + (2 * a + 2 * b)) - crra γ (2 * w + 2 * a)) *
          (m / 2 * (2 * w + (2 * a + 2 * b)) ^ (-γ) -
            2 * scaledNormalHazard σ (4 * b) / (2 * w + 2 * a)) ≤
        crraUpperRate CurvaturePanels.normalHazard w b σ γ a := by
  simpa only [show 3 * b + b = 4 * b by ring, show 4 * b / 2 = 2 * b by ring] using
    exists_crraUpperRate_lower_bound hb (by linarith : b ≤ 3 * b) hσ

/-- Relative to the mixed household income, the income ratios of both alternatives
approach one uniformly over prices in `[b, 3 * b]`. -/
theorem eventually_crraUpper_income_ratios_mem_Ico {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in atTop, ∀ a ∈ Icc b (3 * b),
      ∀ x ∈ Icc (2 * w + (a + b)) (2 * w + (2 * a + 2 * b)),
        x / (2 * w + (a + b)) ∈ Ico 1 (1 + ε) := by
  filter_upwards [eventually_gt_atTop (2 * b / ε)] with w hw a ha x hx
  have hwε : 2 * b < w * ε := (div_lt_iff₀ hε).mp hw
  have hwpos : 0 < w := (div_pos (by positivity) hε).trans hw
  have hW : 0 < 2 * w + (a + b) := by linarith [ha.1]
  refine ⟨(le_div_iff₀ hW).mpr (by simpa only [one_mul] using hx.1), (div_lt_iff₀ hW).mpr ?_⟩
  have hmargin : 4 * b < ε * (2 * w + (a + b)) := by
    have hmul := mul_nonneg hε.le (show 0 ≤ a + b by linarith [ha.1])
    nlinarith only [hwε, hmul]
  linarith [hx.2, ha.2]

/-- A common income threshold works simultaneously for all prices in `[b,A]`
and all curvatures in `[0,c]`, for any fixed `c < 1`. -/
theorem eventually_crraUpperRate_pos_uniform {b A σ c : ℝ} (hb : 0 < b) (hA : b ≤ A)
    (hσ : 0 < σ) (hc : 0 ≤ c) (hc₁ : c < 1) :
    ∀ᶠ w : ℝ in atTop, ∀ γ ∈ Icc 0 c, ∀ a ∈ Icc b A,
      0 < crraUpperRate CurvaturePanels.normalHazard w b σ γ a := by
  let M := scaledNormalHazard σ (A + b)
  obtain ⟨m, hm, hbound⟩ := exists_crraUpperRate_lower_bound hb hA hσ
  have hlarge := (tendsto_upper_income_bound_atTop (2 * (A + b)) hc hc₁).eventually_gt_atTop
    (4 * M / m)
  filter_upwards [eventually_ge_atTop (max ((A + b) / 2) (1 / 2)), hlarge] with w hw hlarge
  have hw₁ := (le_max_right ((A + b) / 2) (1 / 2)).trans hw
  have hwpos : 0 < w := by linarith
  intro γ hγ a ha
  let U := 2 * w + 2 * a
  let V := 2 * w + (2 * a + 2 * b)
  have hwU : w ≤ U := by dsimp [U]; linarith [ha.1]
  have hU := hwpos.trans_le hwU
  have hUV : U < V := by dsimp [U, V]; linarith
  have hV := hU.trans hUV
  have hV₁ : 1 ≤ V := by
    dsimp [V]
    linarith [ha.1]
  have hPV : V ^ (-c) ≤ V ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le hV₁ (neg_le_neg hγ.2)
  have hsize : 4 * M < m * U * V ^ (-γ) := by
    have ht := (div_lt_iff₀ hm).mp hlarge
    have hp := (crraUpper_income_bound hwpos.le hb ha hc).trans
      (mul_le_mul_of_nonneg_left hPV hU.le)
    nlinarith only [ht, mul_le_mul_of_nonneg_left hp hm.le]
  have hbracket : 0 < m / 2 * V ^ (-γ) - 2 * M / U := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hU]
    nlinarith only [hsize]
  exact (mul_pos (sub_pos.mpr (crra_strictMonoOn γ hU hV hUV)) hbracket).trans_le
    (hbound w hw γ ⟨hγ.1, hγ.2.trans hc₁.le⟩ a ha)

/-- For normal shocks, the capped curvature bound tends to one as base income grows. -/
theorem tendsto_cappedCRRACutoff_atTop {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    Tendsto (fun w ↦ cappedCRRACutoff w b σ) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let c := (max l 0 + 1) / 2
    have hc : 0 ≤ c := by dsimp [c]; linarith [le_max_right l 0]
    have hcl : l < c := by dsimp [c]; linarith [le_max_left l 0]
    have hc₁ : c < 1 := by dsimp [c]; linarith [max_lt hl zero_lt_one]
    filter_upwards [eventually_crraUpperRate_pos_uniform hb (by linarith : b ≤ 3 * b) hσ hc hc₁,
      eventually_gt_atTop (0 : ℝ)] with w hrate hw
    refine hcl.trans_le ((capped_crra_cutoff_isGreatest w b σ).2 ⟨⟨hc, hc₁.le⟩, ?_⟩)
    intro γ hγ
    let R := fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b
    have hd (a : ℝ) (ha : a ∈ Icc b (3 * b)) :
        HasDerivWithinAt (fun x ↦ Real.log (R x))
          (crraUpperRate CurvaturePanels.normalHazard w b σ γ a) (Icc b (3 * b)) a :=
      (hasDerivWithinAt_crraUpperLogRatio hw hb ha.1 hasDerivAt_normalTail normalTail_pos).mono
        Icc_subset_Ici_self
    have hm : StrictMonoOn (fun x ↦ Real.log (R x)) (Icc b (3 * b)) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
        (fun x hx ↦ (hd x hx).continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).mono interior_subset)
        (fun x hx ↦ hrate γ ⟨hγ.1, hγ.2.le⟩ x (interior_subset hx))
    intro x hx y hy hxy
    exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
      (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hy hxy)
  · intro l hl
    exact Eventually.of_forall fun w ↦ (capped_crra_cutoff_le_one w b σ).trans_lt hl

/-- At each fixed curvature below one, the normal-spark exchange ratio eventually
increases strictly on `[b, 3 * b]` as base income grows. -/
theorem eventually_strictMonoOn_crraUtilityRatio {b σ γ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∀ᶠ w : ℝ in atTop,
      StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
        (Icc b (3 * b)) :=
  ((tendsto_order.mp (tendsto_cappedCRRACutoff_atTop hb hσ)).1 γ hγ₁).mono
    fun _ hw ↦ strictMonoOn_below_capped_crra_cutoff hγ hw

end MatchingDoors
