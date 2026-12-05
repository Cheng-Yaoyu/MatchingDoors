module

public import MatchingDoors.CurvatureCutoff
public import MatchingDoors.CurvatureReentry

/-! # Upper bounds on the capped curvature in Appendix B.5 -/

@[expose] public section

namespace MatchingDoors.CurvatureBounds

open Set CurvatureReentry

/-- Strict decrease on a nontrivial price subinterval at curvature `γ` bounds the
capped initial curvature interval from above by `γ`. -/
theorem capped_cutoff_le_of_panel {w b σ γ l r : ℝ} (hγ : 0 ≤ γ)
    (hl : b ≤ l) (hr : r ≤ 3 * b) (hlr : l < r)
    (h : StrictAntiOn (scaledRatio w b σ γ) (Icc l r)) : cappedCRRACutoff w b σ ≤ γ := by
  apply capped_crra_cutoff_le_of_not_strictMonoOn hγ
  intro hm
  have hx := hm ⟨hl, hlr.le.trans hr⟩ ⟨hl.trans hlr.le, hr⟩ hlr
  have hy := h ⟨le_rfl, hlr.le⟩ ⟨hlr.le, le_rfl⟩ hlr
  exact (not_lt_of_ge hy.le) hx

private theorem checked_upper {w l r : ℚ} {grade : ℕ}
    (hw : 0 < w) (hg : 0 < grade) (hg1 : grade ≤ 500)
    (hl : 1/2 ≤ l) (hr : r ≤ 3/2) (hlr : l < r)
    (h : checkPanel w (1/2) 1 l r grade 500 false = true) :
    cappedCRRACutoff w (1/2) 1 ≤ gamma grade 500 := by
  have hp := checkPanel_sound hw (by norm_num) (by norm_num) hg hg1 hl h
  have hγ : 0 ≤ gamma grade 500 := by unfold gamma; positivity
  have hl' : (1/2 : ℝ) ≤ (l : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr hl : (((1/2 : ℚ) : ℝ)) ≤ (l : ℝ))
  have hr' : (r : ℝ) ≤ 3 * (1/2 : ℝ) := by
    convert (Rat.cast_le.mpr hr : (r : ℝ) ≤ ↑(3/2 : ℚ)) using 1
    norm_num
  have hlr' : (l : ℝ) < (r : ℝ) := by exact_mod_cast hlr
  have hp' : StrictAntiOn (scaledRatio w (1/2) 1 (gamma grade 500)) (Icc (l : ℝ) (r : ℝ)) := by
    simpa only [priceSign, Bool.false_eq_true, ite_false, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hp
  exact capped_cutoff_le_of_panel hγ hl' hr' hlr' hp'

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- For base income 0.10, the decreasing price panel starts at `b`. -/
theorem report_cutoff_upper_point_one : cappedCRRACutoff 0.1 0.5 1 ≤ 0.392 := by
  have h := checked_upper (w := 0.1) (l := 0.5) (r := 0.50001) (grade := 196)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- For base income 0.25, the decreasing price panel starts at `b`. -/
theorem report_cutoff_upper_point_two_five : cappedCRRACutoff 0.25 0.5 1 ≤ 0.436 := by
  have h := checked_upper (w := 0.25) (l := 0.5) (r := 0.50001) (grade := 218)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- For base income 0.50, the decreasing price panel ends at `3 * b`. -/
theorem report_cutoff_upper_point_five : cappedCRRACutoff 0.5 0.5 1 ≤ 0.486 := by
  have h := checked_upper (w := 0.5) (l := 1.49999) (r := 1.5) (grade := 243)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- For base income 1, the decreasing price panel ends at `3 * b`. -/
theorem report_cutoff_upper_one : cappedCRRACutoff 1 0.5 1 ≤ 0.540 := by
  have h := checked_upper (w := 1) (l := 1.49999) (r := 1.5) (grade := 270)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- For base income 2, the decreasing price panel ends at `3 * b`. -/
theorem report_cutoff_upper_two : cappedCRRACutoff 2 0.5 1 ≤ 0.610 := by
  have h := checked_upper (w := 2) (l := 1.49999) (r := 1.5) (grade := 305)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

/-- For base income 5, the decreasing price panel ends at `3 * b`. -/
theorem report_cutoff_upper_five : cappedCRRACutoff 5 0.5 1 ≤ 0.706 := by
  have h := checked_upper (w := 5) (l := 1.49999) (r := 1.5) (grade := 353)
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
  norm_num [gamma] at h ⊢
  exact h

end MatchingDoors.CurvatureBounds
