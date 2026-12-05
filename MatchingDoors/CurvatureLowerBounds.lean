module

public import MatchingDoors.CurvatureBounds

/-! # Lower bounds on the initial curvature interval in Appendix B.5 -/

@[expose] public section

namespace MatchingDoors.CurvatureLowerBounds

open Set CurvaturePanels CurvatureReentry NormalBounds

/-- At incomes at least one, raising curvature lowers the marginal utility of income. -/
private theorem cutoff_anti_curvature {w b k a g G : ℝ} (hy : 1 ≤ 2*w+a+b)
    (hk : 0 ≤ k) (ha : b ≤ a) (hG : g ≤ G) : cutoff w b k G a ≤ cutoff w b k g a := by
  have hyu : 2*w+a+b ≤ 2*(w+a+k) := by linarith
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun t => crra g t - crra G t) (x ^ (-g) - x ^ (-G)) x := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    exact (crra_hasDerivAt g hx').sub (crra_hasDerivAt G hx')
  have hm : MonotoneOn (fun t => crra g t - crra G t) (Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (interior_subset hx) (neg_le_neg hG))
  unfold cutoff
  linarith only [hm hy (hy.trans hyu) hyu]

private theorem slope_nonneg {w b k a g : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k)
    (hkb : k ≤ b) (ha : b ≤ a) (hg : 0 ≤ g) (hg1 : g ≤ 1) : 0 ≤ slope w b k g a := by
  rcases hg.eq_or_lt with h | h
  · rw [← h]
    norm_num [CurvaturePanels.slope]
  · exact (slope_pos hw hb hk hkb h hg1 ha).le

private theorem slope_anti_curvature {w b k a g G : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hy : 1 ≤ 2*w+a+b) (hk : 0 ≤ k) (hkb : k ≤ b) (ha : b ≤ a)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hG : g ≤ G) : slope w b k G a ≤ slope w b k g a := by
  set Y := 2*w+a+b
  set U := 2*(w+a+k)
  set δ := G - g
  have hyu : Y ≤ U := by dsimp [Y, U]; linarith
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  have hu' : 0 < U := hy'.trans_le hyu
  have hδ : -δ ≤ 0 := neg_nonpos.mpr (sub_nonneg.mpr hG)
  have hpow : U ^ (-δ) ≤ Y ^ (-δ) := Real.rpow_le_rpow_of_nonpos hy' hyu hδ
  have hunit : U ^ (-δ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (hy.trans hyu) hδ
  have hs := slope_nonneg hw hb hk hkb ha hg hg1
  change 0 ≤ 2 * U ^ (-g) - Y ^ (-g) at hs
  change 2 * U ^ (-G) - Y ^ (-G) ≤ 2 * U ^ (-g) - Y ^ (-g)
  rw [show -G = -δ + -g by dsimp [δ]; ring, Real.rpow_add hu', Real.rpow_add hy']
  calc
    _ ≤ U ^ (-δ) * (2 * U ^ (-g) - Y ^ (-g)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hy' (-g)).le]
    _ ≤ _ := mul_le_of_le_one_left hs hunit

private theorem cutoff_mono_price {w b k g : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k)
    (hkb : k ≤ b) (hg : 0 ≤ g) (hg1 : g ≤ 1) : MonotoneOn (cutoff w b k g) (Ici b) := by
  rcases hg.eq_or_lt with h | h
  · rw [← h]
    intro x _ y _ hxy
    simp only [cutoff, crra, zero_ne_one, ite_false, sub_zero, Real.rpow_one, div_one]
    linarith
  · exact (cutoff_strictMono hw hb hk hkb h hg1).monotoneOn

private theorem slope_anti_price {w b k g : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k)
    (hkb : k ≤ b) (hg : 0 ≤ g) (hg1 : g ≤ 1) : AntitoneOn (slope w b k g) (Ici b) := by
  rcases hg.eq_or_lt with h | h
  · rw [← h]
    intro x _ y _ _
    simp [CurvaturePanels.slope]
  · exact (slope_strictAnti hw hb hk hkb h hg1).antitoneOn

private theorem rectangle_mono {w b l r g G : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hl : b ≤ l) (hy : 1 ≤ 2*w+l+b) (hg : 0 ≤ g) (hG : G ≤ 1)
    (hs : scaledHazard w b 0 1 g r * slope w b 0 g l <
      scaledHazard w b b 1 G l * slope w b b G r) :
    ∀ γ ∈ Icc g G, StrictMonoOn (scaledRatio w b 1 γ) (Icc l r) := by
  intro γ hγ
  have hγ0 := hg.trans hγ.1
  have hγ1 := hγ.2.trans hG
  have hd (a : ℝ) (ha : a ∈ Icc l r) :=
    hasDerivAt_log_scaledRatio (γ := γ) (σ := 1) hw hb (hl.trans ha.1)
  have hm : StrictMonoOn
      (fun a => Real.log (normalTail (cutoff w b 0 γ a / 1) /
        normalTail (cutoff w b b γ a / 1))) (Icc l r) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have ha' : a ∈ Icc l r := interior_subset ha
    have hab := hl.trans ha'.1
    have hr := hab.trans ha'.2
    have hyr : 1 ≤ 2*w+r+b := by linarith [ha'.1, ha'.2]
    have hxCut := ((cutoff_mono_price hw hb le_rfl hb.le hγ0 hγ1) hab hr ha'.2).trans
      (cutoff_anti_curvature hyr le_rfl hr hγ.1)
    have hdCut := (cutoff_anti_curvature hy hb.le hl hγ.2).trans
      ((cutoff_mono_price hw hb hb.le le_rfl hγ0 hγ1) hl hab ha'.1)
    have hxSlope := ((slope_anti_price hw hb le_rfl hb.le hγ0 hγ1) hl hab ha'.1).trans
      (slope_anti_curvature hw hb hy le_rfl hb.le hl hg (hγ.1.trans hγ1) hγ.1)
    have hdSlope := (slope_anti_curvature hw hb hyr hb.le le_rfl hr hγ0 hγ1 hγ.2).trans
      ((slope_anti_price hw hb hb.le le_rfl hγ0 hγ1) hab hr ha'.2)
    have hx := mul_le_mul
      (strictMono_normalHazard.monotone (div_le_div_of_nonneg_right hxCut zero_le_one)) hxSlope
      (slope_nonneg hw hb le_rfl hb.le hab hγ0 hγ1) (normalHazard_pos _).le
    have hD := mul_le_mul
      (strictMono_normalHazard.monotone (div_le_div_of_nonneg_right hdCut zero_le_one)) hdSlope
      (slope_nonneg hw hb hb.le le_rfl hr (hγ0.trans hγ.2) hG) (normalHazard_pos _).le
    exact div_pos (sub_pos.mpr (hx.trans_lt (hs.trans_le hD))) zero_lt_one
  intro x hx y hya hxy
  rw [scaledRatio_eq hb (hl.trans hx.1), scaledRatio_eq hb (hl.trans hya.1)]
  exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
    (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hya hxy)

private def checkRectangle (w l r : ℚ) (g G : ℕ) : Bool :=
  let DL := endpoint w (1/2) (1/2) 1 l G 100
  let DR := endpoint w (1/2) (1/2) 1 r G 100
  let XL := endpoint w (1/2) 0 1 l g 100
  let XR := endpoint w (1/2) 0 1 r g 100
  (validEndpoint w (1/2) (1/2) l G 100 && validEndpoint w (1/2) (1/2) r G 100 &&
    validEndpoint w (1/2) 0 l g 100 && validEndpoint w (1/2) 0 r g 100) &&
  (validHazardRange DL.1 && validHazardRange XR.1) &&
  let D := hazardRange DL.1
  let X := hazardRange XR.1
  decide (0 ≤ D.lo ∧ 0 ≤ DR.2.lo ∧ 0 ≤ X.hi ∧ 0 ≤ XL.2.lo ∧
    X.hi * XL.2.hi < D.lo * DR.2.lo)

private def rectangleSign (w l r : ℚ) (g G : ℕ) : Prop :=
  ∀ γ ∈ Icc (gamma g 100) (gamma G 100),
    StrictMonoOn (scaledRatio w (1/2) 1 γ) (Icc (l : ℝ) (r : ℝ))

private theorem checkRectangle_sound {w l r : ℚ} {g G : ℕ}
    (hw : 0 < w) (hl : 1/2 ≤ l) (hG : G ≤ 100)
    (h : checkRectangle w l r g G = true) : rectangleSign w l r g G := by
  simp only [checkRectangle, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨dl, dr⟩, xl⟩, xr⟩, ⟨hd, hx⟩⟩, h⟩ := h
  have hp : (0 : ℚ) < 1 := zero_lt_one
  have hDL := endpoint_sound hp dl
  have hDR := endpoint_sound hp dr
  have hXL := endpoint_sound hp xl
  have hXR := endpoint_sound hp xr
  have hd' := hazardRange_sound hDL.1 hd
  have hx' := hazardRange_sound hXR.1 hx
  have h := checked_products hd' hDR.2 hx' hXL.2 h
  have hw' : (0 : ℝ) < (w : ℝ) := Rat.cast_pos.mpr hw
  have hl' : (1/2 : ℝ) ≤ (l : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr hl : (((1/2 : ℚ) : ℝ)) ≤ (l : ℝ))
  have hg' : 0 ≤ gamma g 100 := by unfold gamma; positivity
  have hG' : gamma G 100 ≤ 1 := by
    exact (div_le_one (by norm_num : (0 : ℝ) < (100 : ℕ))).mpr (by exact_mod_cast hG)
  apply rectangle_mono hw' (by norm_num) hl' (by linarith) hg' hG'
  simpa only [scaledHazard, normalHazard, Rat.cast_div, Rat.cast_one, Rat.cast_zero,
    Rat.cast_ofNat] using h

/-- Subdivide the curvature or price interval up to the given depth. -/
private def checkRectangles (w : ℚ) (l r : ℚ) (g G : ℕ) : ℕ → Bool
  | 0 => checkRectangle w l r g G
  | n + 1 =>
    if checkRectangle w l r g G then true
    else
      let m := (g+G)/2
      if g < m ∧ 8 * ((G-g : ℕ) : ℚ) > 100 * (r-l) then
        checkRectangles w l r g m n && checkRectangles w l r m G n
      else
        let a := (l+r)/2
        checkRectangles w l a g G n && checkRectangles w a r g G n

private theorem checkRectangles_sound {w : ℚ} (hw : 0 < w) (n : ℕ)
    {l r : ℚ} {g G : ℕ} (hl : 1/2 ≤ l) (hlr : l ≤ r) (hgG : g ≤ G) (hG : G ≤ 100)
    (h : checkRectangles w l r g G n = true) : rectangleSign w l r g G := by
  induction n generalizing l r g G with
  | zero => exact checkRectangle_sound hw hl hG h
  | succ n ih =>
    simp only [checkRectangles] at h
    split at h
    · next hcheck => exact checkRectangle_sound hw hl hG hcheck
    · split at h
      · simp only [Bool.and_eq_true] at h
        have hgm : g ≤ (g+G)/2 := by omega
        have hmG : (g+G)/2 ≤ G := by omega
        have hleft := ih hl hlr hgm (hmG.trans hG) h.1
        have hright := ih hl hlr hmG hG h.2
        intro γ hγ
        rcases le_total γ (gamma ((g+G)/2) 100) with hγm | hmγ
        · exact hleft γ ⟨hγ.1, hγm⟩
        · exact hright γ ⟨hmγ, hγ.2⟩
      · simp only [Bool.and_eq_true] at h
        have hla : l ≤ (l+r)/2 := by linarith
        have har : (l+r)/2 ≤ r := by linarith
        have hleft := ih hl hla hgG hG h.1
        have hright := ih (hl.trans hla) har hgG hG h.2
        intro γ hγ
        exact glue_mono (Rat.cast_le.mpr hla) (Rat.cast_le.mpr har) (hleft γ hγ) (hright γ hγ)

private theorem checked_lower {w : ℚ} {G : ℕ} (hw : 0 < w) (hG : G ≤ 100)
    (h : checkRectangles w (1/2) (3/2) 0 G 12 = true) :
    gamma G 100 ≤ cappedCRRACutoff w (1/2) 1 := by
  apply (capped_crra_cutoff_isGreatest _ _ _).2
  have hG' : gamma G 100 ≤ 1 := by
    exact (div_le_one (by norm_num : (0 : ℝ) < (100 : ℕ))).mpr (by exact_mod_cast hG)
  refine ⟨⟨by unfold gamma; positivity, hG'⟩, ?_⟩
  intro γ hγ
  have hm := checkRectangles_sound hw 12 le_rfl (by norm_num) (Nat.zero_le G) hG h
    γ ⟨by simpa [gamma] using hγ.1, hγ.2.le⟩
  change StrictMonoOn (scaledRatio w (1/2) 1 γ) (Icc (1/2) (3 * (1/2)))
  convert hm using 1
  norm_num

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- For base income 0.10, all curvatures below 0.30 preserve the increasing ratio. -/
theorem report_cutoff_lower_point_one : 0.30 ≤ cappedCRRACutoff 0.1 0.5 1 := by
  have h := checked_lower (w := 0.1) (G := 30) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

theorem report_cutoff_lower_point_two_five : 0.35 ≤ cappedCRRACutoff 0.25 0.5 1 := by
  have h := checked_lower (w := 0.25) (G := 35) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

theorem report_cutoff_lower_point_five : 0.40 ≤ cappedCRRACutoff 0.5 0.5 1 := by
  have h := checked_lower (w := 0.5) (G := 40) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

theorem report_cutoff_lower_one : 0.45 ≤ cappedCRRACutoff 1 0.5 1 := by
  have h := checked_lower (w := 1) (G := 45) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

theorem report_cutoff_lower_two : 0.50 ≤ cappedCRRACutoff 2 0.5 1 := by
  have h := checked_lower (w := 2) (G := 50) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

theorem report_cutoff_lower_five : 0.55 ≤ cappedCRRACutoff 5 0.5 1 := by
  have h := checked_lower (w := 5) (G := 55) (by norm_num) (by decide) (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- The certified intervals separate four pairs of base incomes in the standard calibration. -/
theorem report_cutoff_comparisons :
    cappedCRRACutoff 0.1 0.5 1 < cappedCRRACutoff 0.5 0.5 1 ∧
    cappedCRRACutoff 0.25 0.5 1 < cappedCRRACutoff 1 0.5 1 ∧
    cappedCRRACutoff 0.5 0.5 1 < cappedCRRACutoff 2 0.5 1 ∧
    cappedCRRACutoff 1 0.5 1 < cappedCRRACutoff 5 0.5 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [CurvatureBounds.report_cutoff_upper_point_one, report_cutoff_lower_point_five]
  · linarith only [CurvatureBounds.report_cutoff_upper_point_two_five, report_cutoff_lower_one]
  · linarith only [CurvatureBounds.report_cutoff_upper_point_five, report_cutoff_lower_two]
  · linarith only [CurvatureBounds.report_cutoff_upper_one, report_cutoff_lower_five]

end MatchingDoors.CurvatureLowerBounds
