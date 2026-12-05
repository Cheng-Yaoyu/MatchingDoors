module

public import MatchingDoors.CurvatureGrid
public import MatchingDoors.CurvaturePanels
public import MatchingDoors.CurvatureEndpoint
public import MatchingDoors.CurvatureLog

/-! # Exact monotonicity certificates at selected curvatures for the Appendix B.5 calibration -/

@[expose] public section

namespace MatchingDoors.CurvatureCertificate

open NormalBounds
open Set MeasureTheory ProbabilityTheory

/-- Curvature is recorded in tenths, so the exponent numerator is a natural number. -/
noncomputable def gamma (grade : ℕ) : ℝ := (grade : ℝ) / 10

private def incomeBounds (grade : ℕ) (u y : ℚ) : Bounds × Bounds :=
  if grade = 10 then
    (logRatioBounds u y, Bounds.point (2/u - 1/y))
  else
    let p := 10 - grade
    let U := powRange u p 10
    let Y := powRange y p 10
    (if u = y then Bounds.point 0 else ((U.sub Y).scale (10 / (p : ℚ))).snap,
     ((U.scale (2/u)).sub (Y.scale (1/y))).snap)

private def validIncome (grade : ℕ) (u y : ℚ) : Bool :=
  decide (0 < u ∧ 0 < y ∧ grade ≤ 10) &&
  if grade = 10 then validLogRatio u y
  else validPowRange u (10-grade) 10 && validPowRange y (10-grade) 10

private theorem income_sound {grade : ℕ} {u y : ℚ} (h : validIncome grade u y = true) :
    (incomeBounds grade u y).1.Holds
        (MatchingDoors.crra (gamma grade) u - MatchingDoors.crra (gamma grade) y) ∧
    (incomeBounds grade u y).2.Holds
        (2 * (u : ℝ) ^ (-gamma grade) - (y : ℝ) ^ (-gamma grade)) := by
  simp only [validIncome, Bool.and_eq_true, decide_eq_true_eq] at h
  have hu : 0 < (u : ℝ) := Rat.cast_pos.mpr h.1.1
  have hy : 0 < (y : ℝ) := Rat.cast_pos.mpr h.1.2.1
  by_cases hg : grade = 10
  · subst grade
    have hg' : gamma 10 = 1 := by norm_num [gamma]
    simp only [ite_true] at h
    simp only [incomeBounds, ite_true, hg', MatchingDoors.crra, Real.rpow_neg_one]
    refine ⟨logRatioBounds_sound h.2, ?_⟩
    unfold Bounds.point Bounds.Holds
    push_cast
    simp only [div_eq_mul_inv, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have hg' : gamma grade ≠ 1 := by
      intro he
      exact hg (by exact_mod_cast (show (grade : ℝ) = 10 by unfold gamma at he; linarith))
    have hp : 0 < 10 - grade := by omega
    have hq : ((10 - grade : ℕ) : ℝ) / 10 = 1 - gamma grade := by
      rw [Nat.cast_sub h.1.2.2]
      simp only [gamma, Nat.cast_ofNat]
      ring
    have hq' : ((10 / ((10 - grade : ℕ) : ℚ) : ℚ) : ℝ) = 1 / (1 - gamma grade) := by
      rw [← hq]
      push_cast
      field_simp
    simp only [ite_eq_right hg, Bool.and_eq_true] at h
    have hU := powRange_sound h.2.1
    have hY := powRange_sound h.2.2
    simp only [Nat.cast_ofNat] at hU hY
    rw [hq] at hU hY
    simp only [incomeBounds, ite_eq_right hg, MatchingDoors.crra, ite_eq_right hg']
    constructor
    · by_cases he : u = y
      · subst y
        simp [Bounds.point, Bounds.Holds]
      · rw [ite_eq_right he]
        have hc : (0 : ℚ) ≤ 10 / ((10 - grade : ℕ) : ℚ) := by positivity
        have hb := Bounds.holds_snap (Bounds.holds_scale (Bounds.holds_sub hU hY) hc)
        rw [hq'] at hb
        convert hb using 1
        ring
    · have hu' : (0 : ℚ) ≤ 2/u := div_nonneg (by norm_num) h.1.1.le
      have hy' : (0 : ℚ) ≤ 1/y := div_nonneg (by norm_num) h.1.2.1.le
      have hb := Bounds.holds_snap
        (Bounds.holds_sub (Bounds.holds_scale hU hu') (Bounds.holds_scale hY hy'))
      have eu : (u : ℝ) ^ (-gamma grade) = (u : ℝ) ^ (1-gamma grade) / u := by
        rw [show -gamma grade = (1-gamma grade)-1 by ring, Real.rpow_sub_one hu.ne']
      have ey : (y : ℝ) ^ (-gamma grade) = (y : ℝ) ^ (1-gamma grade) / y := by
        rw [show -gamma grade = (1-gamma grade)-1 by ring, Real.rpow_sub_one hy.ne']
      rw [eu, ey]
      push_cast at hb
      convert hb using 1
      ring

private def qOutside (w k a : ℚ) : ℚ := 2 * (w + a + k)
private def qMeeting (w a : ℚ) : ℚ := 2*w + a + 1/2

private def endpoint (w k a : ℚ) (grade : ℕ) : Bounds × Bounds :=
  let I := incomeBounds grade (qOutside w k a) (qMeeting w a)
  (hazardRange I.1, I.2)

private def validEndpoint (w k a : ℚ) (grade : ℕ) : Bool :=
  let u := qOutside w k a
  let y := qMeeting w a
  validIncome grade u y && validHazardRange (incomeBounds grade u y).1

private theorem endpoint_sound {w k a : ℚ} {grade : ℕ} (h : validEndpoint w k a grade = true) :
    (endpoint w k a grade).1.Holds
      (hazard normalTail (gaussianPDFReal 0 1) (CurvaturePanels.cutoff w (1/2) k (gamma grade) a)) ∧
    (endpoint w k a grade).2.Holds (CurvaturePanels.slope w (1/2) k (gamma grade) a) := by
  simp only [validEndpoint, Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := income_sound h.1
  have hh := hazardRange_sound hc h.2
  simpa only [endpoint, CurvaturePanels.cutoff, CurvaturePanels.slope, qOutside, qMeeting,
    Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using And.intro hh hs

/-- Evaluate the exact sign test on one closed price interval. -/
private def checkPanel (w l r : ℚ) (grade : ℕ) (positive : Bool) : Bool :=
  let XL := endpoint w 0 l grade
  let XR := endpoint w 0 r grade
  let DL := endpoint w (1/2) l grade
  let DR := endpoint w (1/2) r grade
  (validEndpoint w 0 l grade && validEndpoint w 0 r grade &&
   validEndpoint w (1/2) l grade && validEndpoint w (1/2) r grade) &&
  if positive then
    decide (0 ≤ DL.1.lo ∧ 0 ≤ DR.2.lo ∧ 0 ≤ XR.1.hi ∧ 0 ≤ XL.2.lo ∧
      XR.1.hi * XL.2.hi < DL.1.lo * DR.2.lo)
  else
    decide (0 ≤ XL.1.lo ∧ 0 ≤ XR.2.lo ∧ 0 ≤ DR.1.hi ∧ 0 ≤ DL.2.lo ∧
      DR.1.hi * DL.2.hi < XL.1.lo * XR.2.lo)

private theorem checked_products {A B C D : Bounds} {a b c d : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hc : C.Holds c) (hd : D.Holds d)
    (hp : 0 ≤ A.lo ∧ 0 ≤ B.lo ∧ 0 ≤ C.hi ∧ 0 ≤ D.lo ∧ C.hi * D.hi < A.lo * B.lo) :
    c*d < a*b := by
  obtain ⟨pa, pb, pc, pd, h⟩ := hp
  have h₁ := mul_le_mul hc.2 hd.2 ((Rat.cast_nonneg.mpr pd).trans hd.1) (Rat.cast_nonneg.mpr pc)
  have h₂ := mul_le_mul ha.1 hb.1 (Rat.cast_nonneg.mpr pb)
    ((Rat.cast_nonneg.mpr pa).trans ha.1)
  have hm : (C.hi : ℝ) * D.hi < (A.lo : ℝ) * B.lo := by exact_mod_cast h
  exact (h₁.trans_lt hm).trans_le h₂

/-- Positive means the ratio strictly increases with the degree price. -/
noncomputable def priceSign (w l r : ℚ) (grade : ℕ) (positive : Bool) : Prop :=
  let ratio := CurvaturePanels.curvatureRatio w (1/2) (gamma grade)
  if positive then StrictMonoOn ratio (Icc (l : ℝ) (r : ℝ))
  else StrictAntiOn ratio (Icc (l : ℝ) (r : ℝ))

private theorem checkPanel_sound {w l r : ℚ} {grade : ℕ} {positive : Bool}
    (hw : 0 < w) (hg : 0 < grade) (hg1 : grade ≤ 10)
    (hl : 1/2 ≤ l) (hlr : l ≤ r) (h : checkPanel w l r grade positive = true) :
    priceSign w l r grade positive := by
  simp only [checkPanel, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨xL, xR⟩, dL⟩, dR⟩, h⟩ := h
  have xL' := endpoint_sound xL
  have xR' := endpoint_sound xR
  have dL' := endpoint_sound dL
  have dR' := endpoint_sound dR
  have hw' : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hg' : 0 < gamma grade := by unfold gamma; positivity
  have hg1' : gamma grade ≤ 1 := by
    have hg'' : (grade : ℝ) ≤ 10 := by exact_mod_cast hg1
    unfold gamma
    linarith
  have hl' : (1/2 : ℝ) ≤ (l : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le.mpr hl : (((1/2 : ℚ) : ℝ)) ≤ (l : ℝ))
  have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  cases positive
  · simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
    unfold priceSign
    simp only [Bool.false_eq_true, ite_false]
    apply CurvaturePanels.panel_anti hw' (by norm_num) hg' hg1' hl' hlr'
    have hi := checked_products xL'.1 xR'.2 dR'.1 dL'.2 h
    simpa only [CurvaturePanels.normalHazard, Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] using hi
  · simp only [ite_true, decide_eq_true_eq] at h
    unfold priceSign
    simp only [ite_true]
    apply CurvaturePanels.panel_mono hw' (by norm_num) hg' hg1' hl' hlr'
    have hi := checked_products dL'.1 dR'.2 xR'.1 xL'.2 h
    simpa only [CurvaturePanels.normalHazard, Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] using hi

/-- Adaptive subdivision uses only rational midpoints and the signed interval checker. -/
private def checkGrid (w : ℚ) (grade : ℕ) (positive : Bool) (l r : ℚ) : ℕ → Bool
  | 0 => checkPanel w l r grade positive
  | n+1 =>
    if checkPanel w l r grade positive then true
    else
      let m := (l+r)/2
      checkGrid w grade positive l m n && checkGrid w grade positive m r n

private theorem checkGrid_sound {w : ℚ} {grade : ℕ} {positive : Bool}
    (hw : 0 < w) (hg : 0 < grade) (hg1 : grade ≤ 10) (depth : ℕ) {l r : ℚ}
    (hl : 1/2 ≤ l) (hlr : l ≤ r) (h : checkGrid w grade positive l r depth = true) :
    priceSign w l r grade positive := by
  induction depth generalizing l r with
  | zero => exact checkPanel_sound hw hg hg1 hl hlr h
  | succ n ih =>
    change (if checkPanel w l r grade positive then true
      else checkGrid w grade positive l ((l+r)/2) n &&
           checkGrid w grade positive ((l+r)/2) r n) = true at h
    split at h
    · next hc => exact checkPanel_sound hw hg hg1 hl hlr hc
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

/-- At base income `0.1`, each entry records curvature in tenths and whether the
exchange ratio increases with the degree price. -/
def gridWPointOne : List (ℕ × Bool) :=
  [(1,true), (2,true), (3,true), (5,false), (6,false), (8,false), (10,false)]
def gridWPointFive : List (ℕ × Bool) :=
  [(1,true), (2,true), (3,true), (4,true), (5,false), (6,false), (8,false), (10,false)]
def gridWOne : List (ℕ × Bool) :=
  [(1,true), (2,true), (3,true), (4,true), (5,true), (6,false), (8,false), (10,false)]
def gridWTwo : List (ℕ × Bool) :=
  [(1,true), (2,true), (3,true), (4,true), (5,true), (6,true), (8,false), (10,false)]

private def checkReported (w : ℚ) (entries : List (ℕ × Bool)) : Bool :=
  entries.all fun (grade, positive) =>
    decide (0 < grade ∧ grade ≤ 10) &&
      checkGrid w grade positive (1/2) (3/2) 12

private theorem reported_sound {w : ℚ} {entries : List (ℕ × Bool)}
    (hw : 0 < w) (h : checkReported w entries = true) :
    ∀ entry ∈ entries, priceSign w (1/2) (3/2) entry.1 entry.2 := by
  intro entry he
  have hc := List.all_eq_true.mp h entry he
  obtain ⟨grade, positive⟩ := entry
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact checkGrid_sound hw hc.1.1 hc.1.2 12 le_rfl (by norm_num) hc.2

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem report_w_point_one :
    ∀ entry ∈ gridWPointOne, priceSign (1/10) (1/2) (3/2) entry.1 entry.2 :=
  reported_sound (by norm_num) (by decide +kernel)

theorem report_w_point_five :
    ∀ entry ∈ gridWPointFive, priceSign (1/2) (1/2) (3/2) entry.1 entry.2 :=
  reported_sound (by norm_num) (by decide +kernel)

theorem report_w_one :
    ∀ entry ∈ gridWOne, priceSign 1 (1/2) (3/2) entry.1 entry.2 :=
  reported_sound (by norm_num) (by decide +kernel)

theorem report_w_two :
    ∀ entry ∈ gridWTwo, priceSign 2 (1/2) (3/2) entry.1 entry.2 :=
  reported_sound (by norm_num) (by decide +kernel)

end MatchingDoors.CurvatureCertificate
