module

public import MatchingDoors.CurvaturePanels
public import MatchingDoors.CurvatureLog
public import MatchingDoors.Illustrations

/-! # Repeated changes in the direction of the exchange ratio (Appendix B.5) -/

@[expose] public section

namespace MatchingDoors.CurvatureReentry

open Set NormalBounds

/-- The exchange ratio for a centered normal spark of standard deviation `σ`. -/
noncomputable def scaledRatio (w b σ γ a : ℝ) : ℝ :=
  utilityRatio (crra γ) (fun t => normalTail (t / σ)) w a b

/-- The standard normal hazard evaluated at the cutoff divided by the standard deviation. -/
noncomputable def scaledHazard (w b k σ γ a : ℝ) : ℝ :=
  CurvaturePanels.normalHazard (CurvaturePanels.cutoff w b k γ a / σ)

open CurvaturePanels in
theorem scaledRatio_eq {w b σ γ a : ℝ} (hb : 0 < b) (ha : b ≤ a) :
    scaledRatio w b σ γ a =
      normalTail (cutoff w b 0 γ a / σ) / normalTail (cutoff w b b γ a / σ) := by
  rw [scaledRatio, utilityRatio, exchangeThreshold_of_ge _ _ ha,
    diagonalThreshold_of_nonneg _ _ (by linarith)]
  simp only [cutoff, add_zero, mul_add]

open CurvaturePanels in
theorem hasDerivAt_log_scaledRatio {w b σ γ a : ℝ}
    (hw : 0 < w) (hb : 0 < b) (ha : b ≤ a) :
    HasDerivAt (fun t => Real.log (normalTail (cutoff w b 0 γ t / σ) /
                                  normalTail (cutoff w b b γ t / σ)))
      ((scaledHazard w b b σ γ a * slope w b b γ a -
        scaledHazard w b 0 σ γ a * slope w b 0 γ a) / σ) a := by
  have hX := ((hasDerivAt_cutoff (γ := γ)
    (by linarith : 0 < 2*(w+a+0)) (by linarith : 0 < 2*w+a+b)).div_const σ)
  have hD := ((hasDerivAt_cutoff (γ := γ)
    (by linarith : 0 < 2*(w+a+b)) (by linarith : 0 < 2*w+a+b)).div_const σ)
  convert hasDerivAt_log_ratio hX hD
    (hasDerivAt_normalTail _) (hasDerivAt_normalTail _) (normalTail_pos _).ne'
    (normalTail_pos _).ne' using 1
  unfold scaledHazard normalHazard
  ring

open CurvaturePanels in
private theorem product_bounds {w b k σ γ l r a : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ) (hk : 0 ≤ k) (hkb : k ≤ b)
    (hg : 0 < γ) (hg1 : γ ≤ 1) (hl : b ≤ l) (ha : a ∈ Icc l r) :
    scaledHazard w b k σ γ l * slope w b k γ r ≤
        scaledHazard w b k σ γ a * slope w b k γ a ∧
    scaledHazard w b k σ γ a * slope w b k γ a ≤
        scaledHazard w b k σ γ r * slope w b k γ l := by
  have hla := hl.trans ha.1
  have hlr := hla.trans ha.2
  have hc : MonotoneOn (scaledHazard w b k σ γ) (Ici b) :=
    fun _ hx _ hy hxy => strictMono_normalHazard.monotone
      (div_le_div_of_nonneg_right
        ((cutoff_strictMono hw hb hk hkb hg hg1).monotoneOn hx hy hxy) hσ.le)
  have hs := (slope_strictAnti hw hb hk hkb hg hg1).antitoneOn
  exact ⟨mul_le_mul (hc hl hla ha.1) (hs hla hlr ha.2)
      (slope_pos hw hb hk hkb hg hg1 hlr).le (normalHazard_pos _).le,
    mul_le_mul (hc hla hlr ha.2) (hs hl hla ha.1)
      (slope_pos hw hb hk hkb hg hg1 hla).le (normalHazard_pos _).le⟩

open CurvaturePanels in
private theorem panel_mono {w b σ γ l r : ℝ} (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ)
    (hg : 0 < γ) (hg1 : γ ≤ 1) (hl : b ≤ l)
    (h : scaledHazard w b 0 σ γ r * slope w b 0 γ l <
      scaledHazard w b b σ γ l * slope w b b γ r) :
    StrictMonoOn (scaledRatio w b σ γ) (Icc l r) := by
  have hd (a : ℝ) (ha : a ∈ Icc l r) := hasDerivAt_log_scaledRatio (γ := γ) (σ := σ)
    hw hb (hl.trans ha.1)
  have hm : StrictMonoOn (fun a => Real.log (normalTail (cutoff w b 0 γ a / σ) /
                                            normalTail (cutoff w b b γ a / σ))) (Icc l r) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have hx := product_bounds hw hb hσ le_rfl hb.le hg hg1 hl (interior_subset ha)
    have hD := product_bounds hw hb hσ hb.le le_rfl hg hg1 hl (interior_subset ha)
    exact div_pos (sub_pos.mpr (hx.2.trans_lt (h.trans_le hD.1))) hσ
  intro x hx y hy hxy
  rw [scaledRatio_eq hb (hl.trans hx.1), scaledRatio_eq hb (hl.trans hy.1)]
  exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
    (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hy hxy)

open CurvaturePanels in
private theorem panel_anti {w b σ γ l r : ℝ} (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ)
    (hg : 0 < γ) (hg1 : γ ≤ 1) (hl : b ≤ l)
    (h : scaledHazard w b b σ γ r * slope w b b γ l <
      scaledHazard w b 0 σ γ l * slope w b 0 γ r) :
    StrictAntiOn (scaledRatio w b σ γ) (Icc l r) := by
  have hd (a : ℝ) (ha : a ∈ Icc l r) := hasDerivAt_log_scaledRatio (γ := γ) (σ := σ)
    hw hb (hl.trans ha.1)
  have hm : StrictAntiOn (fun a => Real.log (normalTail (cutoff w b 0 γ a / σ) /
                                            normalTail (cutoff w b b γ a / σ))) (Icc l r) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have hx := product_bounds hw hb hσ le_rfl hb.le hg hg1 hl (interior_subset ha)
    have hD := product_bounds hw hb hσ hb.le le_rfl hg hg1 hl (interior_subset ha)
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hD.2.trans_lt (h.trans_le hx.1))) hσ
  intro x hx y hy hxy
  rw [scaledRatio_eq hb (hl.trans hx.1), scaledRatio_eq hb (hl.trans hy.1)]
  exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
    (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hy hxy)

/-- The curvature represented by a ratio of natural numbers. -/
noncomputable def gamma (grade denominator : ℕ) : ℝ := (grade : ℝ) / denominator

/-- Rational enclosures for the utility difference and the upper-branch cutoff slope. -/
def incomeBounds (grade denominator : ℕ) (u y : ℚ) : Bounds × Bounds :=
  if grade = denominator then
    (logRatioBounds u y, Bounds.point (2/u - 1/y))
  else
    let p := denominator - grade
    let U := powRange u p denominator
    let Y := powRange y p denominator
    (if u = y then Bounds.point 0 else ((U.sub Y).scale ((denominator : ℚ) / (p : ℚ))).snap,
     ((U.scale (2/u)).sub (Y.scale (1/y))).snap)

def validIncome (grade denominator : ℕ) (u y : ℚ) : Bool :=
  decide (0 < u ∧ 0 < y ∧ grade ≤ denominator ∧ 0 < denominator) &&
  if grade = denominator then validLogRatio u y
  else validPowRange u (denominator-grade) denominator && validPowRange y (denominator-grade) denominator

private theorem income_sound {grade denominator : ℕ} {u y : ℚ} (h : validIncome grade denominator u y = true) :
    (incomeBounds grade denominator u y).1.Holds
        (crra (gamma grade denominator) u - crra (gamma grade denominator) y) ∧
    (incomeBounds grade denominator u y).2.Holds
        (2 * (u : ℝ) ^ (-gamma grade denominator) - (y : ℝ) ^ (-gamma grade denominator)) := by
  simp only [validIncome, Bool.and_eq_true, decide_eq_true_eq] at h
  have hu : 0 < (u : ℝ) := Rat.cast_pos.mpr h.1.1
  have hy : 0 < (y : ℝ) := Rat.cast_pos.mpr h.1.2.1
  by_cases hg : grade = denominator
  · subst grade
    have hg' : gamma denominator denominator = 1 := by
      unfold gamma
      exact div_self (by exact_mod_cast h.1.2.2.2.ne')
    simp only [ite_true] at h
    simp only [incomeBounds, ite_true, hg', crra, Real.rpow_neg_one]
    refine ⟨logRatioBounds_sound h.2, ?_⟩
    unfold Bounds.point Bounds.Holds
    push_cast
    simp only [div_eq_mul_inv, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have hg' : gamma grade denominator ≠ 1 := by
      intro he
      apply hg
      have hn : (denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.2.2.2.ne'
      have he' := (div_eq_iff hn).mp he
      simpa using he'
    have hp : 0 < denominator - grade := by omega
    have hq : ((denominator - grade : ℕ) : ℝ) / denominator = 1 - gamma grade denominator := by
      rw [Nat.cast_sub h.1.2.2.1]
      unfold gamma
      have hn : (denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.2.2.2.ne'
      field_simp
    have hq' : (((denominator : ℚ) / ((denominator - grade : ℕ) : ℚ) : ℚ) : ℝ) = 1 / (1 - gamma grade denominator) := by
      rw [← hq]
      push_cast
      have hn : (denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.2.2.2.ne'
      field_simp
    simp only [ite_eq_right hg, Bool.and_eq_true] at h
    have hU := powRange_sound h.2.1
    have hY := powRange_sound h.2.2
    rw [hq] at hU hY
    simp only [incomeBounds, ite_eq_right hg, crra, ite_eq_right hg']
    constructor
    · by_cases he : u = y
      · subst y
        simp [Bounds.point, Bounds.Holds]
      · rw [ite_eq_right he]
        have hc : (0 : ℚ) ≤ (denominator : ℚ) / ((denominator - grade : ℕ) : ℚ) := by positivity
        have hb := Bounds.holds_snap (Bounds.holds_scale (Bounds.holds_sub hU hY) hc)
        rw [hq'] at hb
        convert hb using 1
        ring
    · have hu' : (0 : ℚ) ≤ 2/u := div_nonneg (by norm_num) h.1.1.le
      have hy' : (0 : ℚ) ≤ 1/y := div_nonneg (by norm_num) h.1.2.1.le
      have hb := Bounds.holds_snap
        (Bounds.holds_sub (Bounds.holds_scale hU hu') (Bounds.holds_scale hY hy'))
      have eu : (u : ℝ) ^ (-gamma grade denominator) = (u : ℝ) ^ (1-gamma grade denominator) / u := by
        rw [show -gamma grade denominator = (1-gamma grade denominator)-1 by ring, Real.rpow_sub_one hu.ne']
      have ey : (y : ℝ) ^ (-gamma grade denominator) = (y : ℝ) ^ (1-gamma grade denominator) / y := by
        rw [show -gamma grade denominator = (1-gamma grade denominator)-1 by ring, Real.rpow_sub_one hy.ne']
      rw [eu, ey]
      push_cast at hb
      convert hb using 1
      ring

/-- The bounds on the standardized cutoff and the slope in income units. -/
def endpoint (w b k σ a : ℚ) (grade denominator : ℕ) : Bounds × Bounds :=
  let I := incomeBounds grade denominator (2 * (w+a+k)) (2*w+a+b)
  ((I.1.scale (1/σ)).snap, I.2)

def validEndpoint (w b k a : ℚ) (grade denominator : ℕ) : Bool :=
  validIncome grade denominator (2 * (w+a+k)) (2*w+a+b)

theorem endpoint_sound {w b k σ a : ℚ} {grade denominator : ℕ} (hσ : 0 < σ)
    (h : validEndpoint w b k a grade denominator = true) :
    (endpoint w b k σ a grade denominator).1.Holds
        (CurvaturePanels.cutoff w b k (gamma grade denominator) a / σ) ∧
      (endpoint w b k σ a grade denominator).2.Holds
        (CurvaturePanels.slope w b k (gamma grade denominator) a) := by
  obtain ⟨hc, hs⟩ := income_sound h
  have hc' := Bounds.holds_snap (Bounds.holds_scale hc (q := 1/σ) (by positivity))
  push_cast at hc' hs
  simpa only [endpoint, CurvaturePanels.cutoff, CurvaturePanels.slope,
    one_div, div_eq_mul_inv, one_mul, mul_comm ((σ : ℝ)⁻¹)] using And.intro hc' hs

def comparisons (XL XR DL DR : Bounds × Bounds) (positive : Bool) : Bool :=
  if positive then
    decide (0 ≤ DL.1.lo ∧ 0 ≤ DR.2.lo ∧ 0 ≤ XR.1.hi ∧ 0 ≤ XL.2.lo ∧
      XR.1.hi * XL.2.hi < DL.1.lo * DR.2.lo)
  else
    decide (0 ≤ XL.1.lo ∧ 0 ≤ XR.2.lo ∧ 0 ≤ DR.1.hi ∧ 0 ≤ DL.2.lo ∧
      DR.1.hi * DL.2.hi < XL.1.lo * XR.2.lo)

/-- A rational test for the derivative direction across one closed price interval. -/
def checkPanel (w b σ l r : ℚ) (grade denominator : ℕ) (positive : Bool) : Bool :=
  let XL := endpoint w b 0 σ l grade denominator
  let XR := endpoint w b 0 σ r grade denominator
  let DL := endpoint w b b σ l grade denominator
  let DR := endpoint w b b σ r grade denominator
  (validEndpoint w b 0 l grade denominator && validEndpoint w b 0 r grade denominator &&
    validEndpoint w b b l grade denominator && validEndpoint w b b r grade denominator) &&
  (validHazardRange XL.1 && validHazardRange XR.1 &&
    validHazardRange DL.1 && validHazardRange DR.1) &&
  comparisons (hazardRange XL.1, XL.2) (hazardRange XR.1, XR.2)
    (hazardRange DL.1, DL.2) (hazardRange DR.1, DR.2) positive

theorem checked_products {A B C D : Bounds} {a b c d : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hc : C.Holds c) (hd : D.Holds d)
    (hp : 0 ≤ A.lo ∧ 0 ≤ B.lo ∧ 0 ≤ C.hi ∧ 0 ≤ D.lo ∧ C.hi * D.hi < A.lo * B.lo) :
    c*d < a*b := by
  obtain ⟨pa, pb, pc, pd, h⟩ := hp
  have h₁ := mul_le_mul hc.2 hd.2 ((Rat.cast_nonneg.mpr pd).trans hd.1)
    (Rat.cast_nonneg.mpr pc)
  have h₂ := mul_le_mul ha.1 hb.1 (Rat.cast_nonneg.mpr pb)
    ((Rat.cast_nonneg.mpr pa).trans ha.1)
  exact (h₁.trans_lt (by exact_mod_cast h)).trans_le h₂

noncomputable def priceSign (w b σ l r : ℚ) (grade denominator : ℕ) (positive : Bool) : Prop :=
  if positive then StrictMonoOn (scaledRatio w b σ (gamma grade denominator)) (Icc (l : ℝ) (r : ℝ))
  else StrictAntiOn (scaledRatio w b σ (gamma grade denominator)) (Icc (l : ℝ) (r : ℝ))

theorem checkPanel_sound {w b σ l r : ℚ} {grade denominator : ℕ} {positive : Bool}
    (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ) (hg : 0 < grade) (hg1 : grade ≤ denominator)
    (hl : b ≤ l) (h : checkPanel w b σ l r grade denominator positive = true) :
    priceSign w b σ l r grade denominator positive := by
  simp only [checkPanel, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨exL, exR⟩, edL⟩, edR⟩, ⟨⟨⟨hxL, hxR⟩, hdL⟩, hdR⟩⟩, h⟩ := h
  have xL := endpoint_sound hσ exL
  have xR := endpoint_sound hσ exR
  have dL := endpoint_sound hσ edL
  have dR := endpoint_sound hσ edR
  have xL' := hazardRange_sound xL.1 hxL
  have xR' := hazardRange_sound xR.1 hxR
  have dL' := hazardRange_sound dL.1 hdL
  have dR' := hazardRange_sound dR.1 hdR
  have hw' : (0 : ℝ) < (w : ℝ) := Rat.cast_pos.mpr hw
  have hb' : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr hb
  have hσ' : (0 : ℝ) < (σ : ℝ) := Rat.cast_pos.mpr hσ
  have hn : 0 < denominator := hg.trans_le hg1
  have hg' : 0 < gamma grade denominator := by unfold gamma; positivity
  have hg1' : gamma grade denominator ≤ 1 := by
    have hn : (denominator : ℝ) > 0 := by exact_mod_cast (hg.trans_le hg1)
    exact (div_le_one hn).mpr (by exact_mod_cast hg1)
  have hl' : (b : ℝ) ≤ (l : ℝ) := Rat.cast_le.mpr hl
  cases positive
  · simp only [comparisons, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
    simp only [priceSign, Bool.false_eq_true, ite_false]
    apply panel_anti hw' hb' hσ' hg' hg1' hl'
    simpa only [scaledHazard, CurvaturePanels.normalHazard, Rat.cast_zero] using
      checked_products xL' xR.2 dR' dL.2 h
  · simp only [comparisons, ite_true, decide_eq_true_eq] at h
    simp only [priceSign, ite_true]
    apply panel_mono hw' hb' hσ' hg' hg1' hl'
    simpa only [scaledHazard, CurvaturePanels.normalHazard, Rat.cast_zero] using
      checked_products dL' dR.2 xR' xL.2 h

/-- Subdivide a price interval and check the derivative sign on each subinterval,
up to the given depth. -/
def checkGrid (w b σ : ℚ) (grade denominator : ℕ) (positive : Bool) (l r : ℚ) : ℕ → Bool
  | 0 => checkPanel w b σ l r grade denominator positive
  | n+1 =>
    if checkPanel w b σ l r grade denominator positive then true
    else
      let m := (l+r)/2
      checkGrid w b σ grade denominator positive l m n && checkGrid w b σ grade denominator positive m r n

theorem checkGrid_sound {w b σ : ℚ} {grade denominator : ℕ} {positive : Bool}
    (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ) (hg : 0 < grade) (hg1 : grade ≤ denominator)
    (depth : ℕ) {l r : ℚ} (hl : b ≤ l) (hlr : l ≤ r)
    (h : checkGrid w b σ grade denominator positive l r depth = true) :
    priceSign w b σ l r grade denominator positive := by
  induction depth generalizing l r with
  | zero => exact checkPanel_sound hw hb hσ hg hg1 hl h
  | succ n ih =>
    change (if checkPanel w b σ l r grade denominator positive then true
      else checkGrid w b σ grade denominator positive l ((l+r)/2) n &&
           checkGrid w b σ grade denominator positive ((l+r)/2) r n) = true at h
    split at h
    · next hc => exact checkPanel_sound hw hb hσ hg hg1 hl hc
    · simp only [Bool.and_eq_true] at h
      have hlm : l ≤ (l+r)/2 := by linarith
      have hmr : (l+r)/2 ≤ r := by linarith
      have hleft := ih hl hlm h.1
      have hright := ih (hl.trans hlm) hmr h.2
      have hlm' : (l : ℝ) ≤ (((l+r)/2 : ℚ) : ℝ) := Rat.cast_le.mpr hlm
      have hmr' : (((l+r)/2 : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr hmr
      cases positive
      · exact CurvaturePanels.glue_anti hlm' hmr' hleft hright
      · exact CurvaturePanels.glue_mono hlm' hmr' hleft hright

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- With curvature 0.05 the exchange ratio falls as the price falls on the full interval. -/
theorem low_curvature_ratio :
    StrictMonoOn (scaledRatio 0.001 0.001 0.04 0.05) (Icc 0.001 0.003) := by
  have h : priceSign 0.001 0.001 0.04 0.001 0.003 1 20 true :=
    checkGrid_sound (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 5
      le_rfl (by norm_num) (by decide +kernel)
  norm_num [priceSign, gamma] at h ⊢
  exact h

/-- With curvature 0.30 the exchange ratio rises as the price falls on the full interval. -/
theorem middle_curvature_ratio :
    StrictAntiOn (scaledRatio 0.001 0.001 0.04 0.30) (Icc 0.001 0.003) := by
  have h : priceSign 0.001 0.001 0.04 0.001 0.003 6 20 false :=
    checkGrid_sound (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 6
      le_rfl (by norm_num) (by decide +kernel)
  norm_num [priceSign, gamma] at h ⊢
  exact h

/-- With curvature 0.50 the ratio falls again as the price falls on the full interval. -/
theorem higher_curvature_ratio :
    StrictMonoOn (scaledRatio 0.001 0.001 0.04 0.50) (Icc 0.001 0.003) := by
  have h : priceSign 0.001 0.001 0.04 0.001 0.003 10 20 true :=
    checkGrid_sound (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 8
      le_rfl (by norm_num) (by decide +kernel)
  norm_num [priceSign, gamma] at h ⊢
  exact h

/-- Log utility gives the benchmark direction on the full interval in the narrow-spark example. -/
theorem narrow_spark_log_ratio :
    StrictMonoOn (scaledRatio 2 0.50 0.10 1) (Icc 0.50 1.50) := by
  have h : priceSign 2 0.50 0.10 0.50 1.50 20 20 true :=
    checkGrid_sound (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 5
      le_rfl (by norm_num) (by decide +kernel)
  norm_num [priceSign, gamma] at h ⊢
  exact h

/- The narrow-spark example has a standardized cutoff near 2.88. Two more
   terms in each normal Taylor envelope give the precision needed there. -/
private def fineUpper : Terms :=
  upper ++ [(30, -1 / 42849873690624000), (32, 1 / 1371195958099968000)]

private def fineLower : Terms :=
  lower ++ [(32, 1 / 1371195958099968000), (34, -1 / 46620662575398912000)]

private theorem fine_kernel (x : ℝ) (hx : 0 ≤ x) :
    evalTerms x fineLower ≤ Real.exp (-(1/2 : ℝ) * x^2) ∧
    Real.exp (-(1/2 : ℝ) * x^2) ≤ evalTerms x fineUpper := by
  apply kernel_sandwich (lo := fineLower) (hi := fineUpper)
      (by norm_num [fineLower, lower, evalTerms])
      (by norm_num [fineUpper, upper, evalTerms]) _ _ hx
  · intro t ht
    have hr : evalTerms t (diffTerms fineLower) + t * evalTerms t fineLower =
        -(t ^ 35) / 46620662575398912000 := by
      norm_num [fineLower, lower, diffTerms, evalTerms]
      ring
    rw [hr]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg ht _)) (by norm_num)
  · intro t ht
    have hr : evalTerms t (diffTerms fineUpper) + t * evalTerms t fineUpper =
        t ^ 33 / 1371195958099968000 := by
      norm_num [fineUpper, upper, diffTerms, evalTerms]
      ring
    rw [hr]
    positivity

private def fineTail (x : ℚ) : Bounds :=
  ⟨1 / 2 - (3989422805 / 10000000000) * evalTerms x (primTerms fineUpper),
    1 / 2 - (3989422803 / 10000000000) * evalTerms x (primTerms fineLower)⟩

private def validFineTail (x : ℚ) : Prop :=
  0 ≤ x ∧ 0 ≤ evalTerms x (primTerms fineLower)

private theorem fineTail_sound {x : ℚ} (hx : validFineTail x) :
    (fineTail x).Holds (normalTail x) := by
  obtain ⟨hx, hL⟩ := hx
  have hs := integral_sandwich fine_kernel (Rat.cast_nonneg.mpr hx)
  have hlo : 0 ≤ evalTerms (x : ℝ) (primTerms fineLower) := by
    rw [← eval_cast]
    exact Rat.cast_nonneg.mpr hL
  have hup := mul_le_mul normalFactor_bounds.2 hs.2 (hlo.trans hs.1) (by norm_num)
  have hf : 0 ≤ normalFactor := (by norm_num : (0 : ℝ) ≤ 0.3989422803).trans normalFactor_bounds.1
  have hlow := mul_le_mul normalFactor_bounds.1 hs.1 hlo hf
  rw [Bounds.Holds, fineTail, normalTail_integral]
  push_cast
  rw [eval_cast, eval_cast]
  constructor <;> norm_num at * <;> linarith

private def rangeTail (x : Bounds) : Bounds :=
  ⟨(fineTail x.hi).lo, (fineTail x.lo).hi⟩

private theorem rangeTail_sound {x : Bounds} {t : ℝ}
    (h : x.Holds t) (hl : validFineTail x.lo) (hu : validFineTail x.hi) :
    (rangeTail x).Holds (normalTail t) :=
  ⟨(fineTail_sound hu).1.trans (strictAnti_normalTail.antitone h.2),
    (strictAnti_normalTail.antitone h.1).trans (fineTail_sound hl).2⟩

private def checkValue (w b σ a l u : ℚ) (grade : ℕ) : Bool :=
  let X := (endpoint w b 0 σ a grade 20).1
  let D := (endpoint w b b σ a grade 20).1
  validEndpoint w b 0 a grade 20 && validEndpoint w b b a grade 20 &&
    decide
      ((0 ≤ X.lo ∧ 0 ≤ evalTerms X.lo (primTerms fineLower)) ∧
       (0 ≤ X.hi ∧ 0 ≤ evalTerms X.hi (primTerms fineLower)) ∧
       (0 ≤ D.lo ∧ 0 ≤ evalTerms D.lo (primTerms fineLower)) ∧
       (0 ≤ D.hi ∧ 0 ≤ evalTerms D.hi (primTerms fineLower)) ∧
       0 ≤ (rangeTail X).lo ∧ 0 < (rangeTail D).lo ∧
       l < ((rangeTail X).div (rangeTail D)).lo ∧
       ((rangeTail X).div (rangeTail D)).hi < u)

private theorem point_enclosure {w b σ a l u : ℚ} {grade : ℕ}
    (hb : 0 < b) (hσ : 0 < σ) (ha : b ≤ a) (h : checkValue w b σ a l u grade = true) :
    (l : ℝ) < scaledRatio w b σ (gamma grade 20) a ∧
      scaledRatio w b σ (gamma grade 20) a < (u : ℝ) := by
  simp only [checkValue, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hX, hD⟩, hXlo, hXhi, hDlo, hDhi, hXpos, hDpos, hl, hu⟩ := h
  have hx := rangeTail_sound (endpoint_sound hσ hX).1 hXlo hXhi
  have hd := rangeTail_sound (endpoint_sound hσ hD).1 hDlo hDhi
  have hr := Bounds.holds_div hx hd hXpos hDpos
  rw [scaledRatio_eq (Rat.cast_pos.mpr hb) (Rat.cast_le.mpr ha)]
  simpa only [Rat.cast_zero] using
    And.intro ((Rat.cast_lt.mpr hl).trans_le hr.1) (hr.2.trans_lt (Rat.cast_lt.mpr hu))

/-- The reported endpoint values (rounded to four decimals) in the re-entry example. -/
theorem reentry_endpoint_values :
    (1.05585 < scaledRatio 0.001 0.001 0.04 0.05 0.003 ∧
      scaledRatio 0.001 0.001 0.04 0.05 0.003 < 1.05595) ∧
    (1.05475 < scaledRatio 0.001 0.001 0.04 0.05 0.001 ∧
      scaledRatio 0.001 0.001 0.04 0.05 0.001 < 1.05485) ∧
    (1.23215 < scaledRatio 0.001 0.001 0.04 0.30 0.003 ∧
      scaledRatio 0.001 0.001 0.04 0.30 0.003 < 1.23225) ∧
    (1.24075 < scaledRatio 0.001 0.001 0.04 0.30 0.001 ∧
      scaledRatio 0.001 0.001 0.04 0.30 0.001 < 1.24085) ∧
    (2.11395 < scaledRatio 0.001 0.001 0.04 0.50 0.003 ∧
      scaledRatio 0.001 0.001 0.04 0.50 0.003 < 2.11405) ∧
    (2.09525 < scaledRatio 0.001 0.001 0.04 0.50 0.001 ∧
      scaledRatio 0.001 0.001 0.04 0.50 0.001 < 2.09535) := by
  have h1 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 1) (a := 0.003) (l := 1.05585) (u := 1.05595)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 1) (a := 0.001) (l := 1.05475) (u := 1.05485)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 6) (a := 0.003) (l := 1.23215) (u := 1.23225)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 6) (a := 0.001) (l := 1.24075) (u := 1.24085)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 10) (a := 0.003) (l := 2.11395) (u := 2.11405)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := point_enclosure (w := 0.001) (b := 0.001) (σ := 0.04) (grade := 10) (a := 0.001) (l := 2.09525) (u := 2.09535)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [gamma] at h1 h2 h3 h4 h5 h6 ⊢
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The reported endpoint values (rounded to one decimal) in the log-utility example. -/
theorem narrow_spark_log_endpoint_values :
    (30.65 < scaledRatio 2 0.50 0.10 1 1.50 ∧ scaledRatio 2 0.50 0.10 1 1.50 < 30.75) ∧
    (14.55 < scaledRatio 2 0.50 0.10 1 0.50 ∧ scaledRatio 2 0.50 0.10 1 0.50 < 14.65) := by
  have h1 := point_enclosure (grade := 20) (w := 2) (b := 0.50) (σ := 0.10) (a := 1.50)
    (l := 30.65) (u := 30.75) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := point_enclosure (grade := 20) (w := 2) (b := 0.50) (σ := 0.10) (a := 0.50)
    (l := 14.55) (u := 14.65) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [gamma] at h1 h2 ⊢
  exact ⟨h1, h2⟩

open CurvaturePanels ProbabilityTheory in
private theorem log_exchange_and_education_tails :
    StrictAntiOn (fun a =>
      normalTail (cutoff (1/10) (1/2) 0 1 a) +
      normalTail (Real.log (6/5 + 2*a) - Real.log (7/10 + 2*a))) (Icc (1/2 : ℝ) (3/2)) := by
  let X := cutoff (1/10) (1/2) 0 1
  let E := fun a : ℝ => Real.log (6/5 + 2*a) - Real.log (7/10 + 2*a)
  let M := fun a : ℝ => 1 / ((7/10 + 2*a) * (6/5 + 2*a))
  let exchangeSlope := slope (1/10) (1/2) 0 1
  let pdf := gaussianPDFReal 0 1
  have hd (a : ℝ) (ha : a ∈ Icc (1/2 : ℝ) (3/2)) :
      HasDerivAt (fun a => normalTail (X a) + normalTail (E a))
        (-(pdf (X a) * exchangeSlope a) + pdf (E a) * M a) a := by
    have ha₀ : 0 ≤ a := by linarith [ha.1]
    have h₁ : (0 : ℝ) < 6/5 + 2*a := by linarith [ha.1]
    have h₂ : (0 : ℝ) < 7/10 + 2*a := by linarith [ha.1]
    have hX : HasDerivAt X (exchangeSlope a) a :=
      hasDerivAt_cutoff (by linarith [ha.1]) (by linarith [ha.1])
    have hU := (Real.hasDerivAt_log h₁.ne').comp a
      (((hasDerivAt_id a).const_mul (2:ℝ)).const_add (6/5))
    have hY := (Real.hasDerivAt_log h₂.ne').comp a
      (((hasDerivAt_id a).const_mul (2:ℝ)).const_add (7/10))
    have hE : HasDerivAt E (-M a) a := by
      convert hU.sub hY using 1
      · funext t
        simp only [E, Function.comp_def, id_eq, Pi.sub_apply, add_comm]
      · dsimp [M]
        field_simp (disch := positivity)
        ring
    convert ((hasDerivAt_normalTail (X a)).comp a hX).add
      ((hasDerivAt_normalTail (E a)).comp a hE) using 1
    · rfl
    · ring
  change StrictAntiOn (fun a => normalTail (X a) + normalTail (E a)) _
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
  intro a ha
  have ha' := interior_subset ha
  have ha₀ : 0 ≤ a := by linarith [ha'.1]
  have h₁ : (0 : ℝ) < 6/5 + 2*a := by linarith [ha'.1]
  have h₂ : (0 : ℝ) < 7/10 + 2*a := by linarith [ha'.1]
  have h₃ : (0 : ℝ) < 1/5 + 2*a := by linarith [ha'.1]
  have h₄ : (0 : ℝ) < 7/10 + a := by linarith [ha'.1]
  have hm : 0 < M a := by dsimp [M]; positivity
  have hf : 0 < normalFactor := (by norm_num : (0 : ℝ) < 0.3989422803).trans_le
    normalFactor_bounds.1
  have hx₀ : 0 ≤ X a := cutoff_nonneg (by norm_num) (by norm_num) le_rfl ha'.1
  have hx₁ : X a ≤ 1/2 := by
    have hxy : (1/5 + 2*a) / (7/10 + a) ≤ 3/2 := by
      apply (div_le_iff₀ h₄).mpr
      linarith [ha'.2]
    have h := Real.log_le_sub_one_of_pos (div_pos h₃ h₄)
    rw [Real.log_div h₃.ne' h₄.ne'] at h
    have he : X a = Real.log (1/5 + 2*a) - Real.log (7/10 + a) := by
      simp only [X, cutoff, add_zero, crra, ite_true]
      congr 2 <;> ring
    linarith
  have hpdfE : pdf (E a) ≤ normalFactor := by
    change gaussianPDFReal 0 1 (E a) ≤ _
    rw [normal_density]
    have he := Real.exp_le_one_iff.mpr (show -(1/2:ℝ) * (E a)^2 ≤ 0 by
      nlinarith [sq_nonneg (E a)])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hf.le
  have hpdfX : (7/8) * normalFactor ≤ pdf (X a) := by
    change (7/8) * normalFactor ≤ gaussianPDFReal 0 1 (X a)
    rw [normal_density, mul_comm (7/8 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hf.le
    have hsq : X a ^ 2 ≤ 1/4 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
    have he := Real.add_one_le_exp (-(1/2:ℝ) * X a ^ 2)
    linarith
  have hslope : (6/5) * M a ≤ exchangeSlope a := by
    have he : exchangeSlope a = (6/5) / ((1/5 + 2*a) * (7/10 + a)) := by
      simp only [exchangeSlope, CurvaturePanels.slope, Real.rpow_neg_one, add_zero]
      rw [show 2 * (1/10 + a) = 1/5 + 2*a by ring,
          show 2 * (1/10) + a + 1/2 = 7/10 + a by ring]
      field_simp (disch := positivity)
      ring
    rw [he]
    change (6/5) * (1 / ((7/10 + 2*a) * (6/5 + 2*a))) ≤ _
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos h₃ h₄)
    exact mul_le_mul (by linarith) (by linarith [ha'.1]) h₄.le h₂.le
  have hcomp : pdf (E a) * M a < pdf (X a) * exchangeSlope a := calc
    _ ≤ normalFactor * M a := mul_le_mul_of_nonneg_right hpdfE hm.le
    _ < ((7/8) * normalFactor) * ((6/5) * M a) := by nlinarith [mul_pos hf hm]
    _ ≤ _ := mul_le_mul hpdfX hslope (by positivity)
      ((by positivity : 0 ≤ (7/8) * normalFactor).trans hpdfX)
  linarith

open CurvaturePanels in
/-- For the reported log-utility parameters, same-background marriages fall as the degree
price falls throughout the upper branch from 3b to b. -/
theorem log_same_background :
    StrictMonoOn (illustrationBackground Real.log) (Icc (1/2 : ℝ) (3/2)) := by
  have hD : StrictAntiOn (fun a => normalTail (cutoff (1/10) (1/2) (1/2) 1 a))
      (Ici (1/2 : ℝ)) := fun _ hx _ hy hxy =>
    strictAnti_normalTail (cutoff_strictMono
      (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) le_rfl hx hy hxy)
  have eqn (a : ℝ) (ha : 1/2 ≤ a) :
      illustrationBackground Real.log a =
        100 - (25/2) *
          ((normalTail (cutoff (1/10) (1/2) 0 1 a) +
            normalTail (Real.log (6/5 + 2*a) - Real.log (7/10 + 2*a))) +
           normalTail (cutoff (1/10) (1/2) (1/2) 1 a) +
           normalTail (utilityCutoff Real.log (3/5) (1/10))) := by
    unfold illustrationBackground
    have hX :
        utilityCutoff Real.log (1/10 + a) (3/5) = cutoff (1/10) (1/2) 0 1 a := by
      simp only [utilityCutoff, cutoff, max_eq_left (by linarith : 3/5 ≤ 1/10 + a),
        crra, ite_true, add_zero]
      congr 2
      ring
    have hD' :
        utilityCutoff Real.log (3/5 + a) (1/10) = cutoff (1/10) (1/2) (1/2) 1 a := by
      simp only [utilityCutoff, cutoff, max_eq_left (by linarith : 1/10 ≤ 3/5 + a),
        crra, ite_true]
      congr 2 <;> ring
    have hE :
        utilityCutoff Real.log (3/5 + a) (1/10 + a) =
          Real.log (6/5 + 2*a) - Real.log (7/10 + 2*a) := by
      simp only [utilityCutoff, max_eq_left (by linarith : 1/10 + a ≤ 3/5 + a)]
      congr 2 <;> ring
    rw [hX, hD', hE]
    ring
  intro a ha c hc hac
  rw [eqn a ha.1, eqn c hc.1]
  have h₁ := log_exchange_and_education_tails ha hc hac
  have h₂ := hD ha.1 hc.1 hac
  linarith

/-- With curvature three, the two reported endpoint shares reverse the benchmark direction. -/
theorem crra_three_same_background_reversal :
    illustrationBackground (crra 3) (3/2) < illustrationBackground (crra 3) (1/2) := by
  rw [← crraThree_eq]
  have h₁ := crraThree_background_a_3_2.2
  have h₂ := crraThree_background_a_1_2.1
  linarith

end MatchingDoors.CurvatureReentry
