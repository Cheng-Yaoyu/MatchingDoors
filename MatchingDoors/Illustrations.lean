module

public import MatchingDoors.Intervals
public import MatchingDoors.Extensions
public import MatchingDoors.LinearResults
public import MatchingDoors.NormalHazard
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Numerical illustrations in Appendix B.4–B.6 -/

@[expose] public section

open MatchingDoors.NormalBounds

namespace MatchingDoors

/-- Each closed enclosure is contained inside the relevant rounding interval. -/
def Enclosed (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

private theorem normalTail_neg (x : ℝ) : normalTail (-x) = 1 - normalTail x := by
  have h := intervalIntegral.integral_comp_neg
    (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (a := 0) (b := x)
  simp only [neg_zero, neg_sq] at h
  rw [show (∫ t in -x..0, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = _ from
    (intervalIntegral.integral_symm (a := 0) (b := -x))] at h
  rw [normalTail_integral, normalTail_integral]
  have h := congrArg (normalFactor * ·) h
  simp only [mul_neg] at h
  linarith only [h]

private theorem bracket_tail {q r l u : ℚ} {x : ℝ}
    (hx : Enclosed q r x)
    (h₁ : 0 ≤ r) (h₂ : 0 ≤ evalTerms r (primTerms lower))
    (h₃ : l ≤ (tailBounds r).lo)
    (h₄ : 0 ≤ q) (h₅ : 0 ≤ evalTerms q (primTerms lower))
    (h₆ : (tailBounds q).hi ≤ u) :
    Enclosed l u (normalTail x) := by
  exact ⟨(Rat.cast_le.mpr h₃).trans <| (tailBounds_holds h₁ h₂).1.trans
    (strictAnti_normalTail.antitone hx.2),
    (strictAnti_normalTail.antitone hx.1).trans <| (tailBounds_holds h₄ h₅).2.trans
    (Rat.cast_le.mpr h₆)⟩

private theorem exp_bracket {x : ℝ} (hx : |x| ≤ 1) :
    Enclosed
      ((∑ m ∈ Finset.range 10, x ^ m / m.factorial) -
        |x| ^ 10 * (11 / (3628800 * 10)))
      ((∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
        |x| ^ 10 * (11 / (3628800 * 10))) (Real.exp x) := by
  have h := Real.exp_bound hx (n := 10) (by decide)
  norm_num at h
  have hh := abs_sub_le_iff.mp h
  constructor <;> linarith only [hh.1, hh.2]

private theorem bracket_log {l u q : ℝ} (hq : 0 < q)
    (h₁ : |l| ≤ 1) (h₂ : |u| ≤ 1)
    (h₃ : (∑ m ∈ Finset.range 10, l ^ m / m.factorial) +
        |l| ^ 10 * (11 / (3628800 * 10)) ≤ q)
    (h₄ : q ≤ (∑ m ∈ Finset.range 10, u ^ m / m.factorial) -
        |u| ^ 10 * (11 / (3628800 * 10))) : Enclosed l u (Real.log q) :=
  ⟨(Real.le_log_iff_exp_le hq).mpr ((exp_bracket h₁).2.trans h₃),
    (Real.log_le_iff_le_exp hq).mpr (h₄.trans (exp_bracket h₂).1)⟩

private theorem rational_bracket {q : ℚ} : Enclosed q q (q : ℝ) := ⟨le_rfl, le_rfl⟩

private theorem log_cutoff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    utilityCutoff Real.log x y = Real.log (2 * max x y / (x + y)) := by
  rw [utilityCutoff, Real.log_div (by positivity) (by positivity)]

noncomputable def crraThree (w : ℝ) : ℝ := -(1 / (2 * w ^ 2))

theorem crraThree_eq : crraThree = crra 3 := by
  funext w
  simp only [crra, crraThree, show (3 : ℝ) ≠ 1 by norm_num, ite_false,
    show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]
  ring

noncomputable def illustrationX (u : ℝ → ℝ) (a : ℝ) : ℝ :=
  (25 / 2) * normalTail (exchangeThreshold u (1 / 10) (1 / 2) a)

noncomputable def illustrationRatio (u : ℝ → ℝ) (w a : ℝ) : ℝ :=
  utilityRatio u normalTail w a (1 / 2)

noncomputable def illustrationBackground (u : ℝ → ℝ) (a : ℝ) : ℝ :=
  100 - (25 / 2) *
    (normalTail (utilityCutoff u (3 / 5 + a) (1 / 10 + a)) +
     normalTail (utilityCutoff u (3 / 5) (1 / 10)) +
     normalTail (utilityCutoff u (3 / 5 + a) (1 / 10)) +
     normalTail (utilityCutoff u (1 / 10 + a) (3 / 5)))

private theorem enclose_ratio {xl xu yl yu l u x y : ℝ}
    (hx : Enclosed xl xu x) (hy : Enclosed yl yu y)
    (hyl : 0 < yl) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h₁ : l * yu ≤ xl) (h₂ : xu ≤ u * yl) : Enclosed l u (x / y) := by
  have hpos := hyl.trans_le hy.1
  constructor
  · apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left hy.2 hl).trans (h₁.trans hx.1)
  · apply (div_le_iff₀ hpos).mpr
    exact hx.2.trans (h₂.trans (mul_le_mul_of_nonneg_left hy.1 hu))

-- The two rational endpoints are first checked against the exponential series.
-- Then the Gaussian Taylor certificate is evaluated at each endpoint.
local macro "log_tail" l:term "," u:term : tactic =>
  `(tactic| (apply bracket_tail (q := $l) (r := $u)
             · apply bracket_log <;> norm_num [Finset.sum_range_succ]
             all_goals decide +kernel))

local macro "rational_tail" q:term : tactic =>
  `(tactic| (apply bracket_tail (q := $q) (r := $q) rational_bracket
             all_goals decide +kernel))

/-! ## B.5. Pointwise numerical examples -/

theorem log_X_a_3_4 :
    Enclosed 5.45501 5.46499 (illustrationX Real.log (3 / 4)) := by
  have h1 : Enclosed (436804 / 1000000 : ℚ) (436813 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (17 / 20) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (159062 / 1000000), (159067 / 1000000)
  unfold illustrationX exchangeThreshold
  norm_num at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem log_X_a_1_4 :
    Enclosed 5.09501 5.10499 (illustrationX Real.log (1 / 4)) := by
  have h1 : Enclosed (407637 / 1000000 : ℚ) (407646 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (7 / 20) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (233612 / 1000000), (233617 / 1000000)
  unfold illustrationX exchangeThreshold
  norm_num at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem log_X_asymmetry : illustrationX Real.log (1 / 4) < illustrationX Real.log (3 / 4) := by
  linarith [log_X_a_1_4.2, log_X_a_3_4.1]

theorem crraThree_X_a_6_1 :
    Enclosed 6.20501 6.21499 (illustrationX crraThree (6 / 1)) := by
  have h1 : Enclosed (496892 / 1000000 : ℚ) (496901 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (61 / 10) (3 / 5))) := by
    rw [show utilityCutoff crraThree (61 / 10) (3 / 5) = ((259875 / 33407138) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (259875 / 33407138)
  unfold illustrationX exchangeThreshold
  norm_num at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem crraThree_X_a_1_1 :
    Enclosed 5.89501 5.90499 (illustrationX crraThree (1 / 1)) := by
  have h1 : Enclosed (472210 / 1000000 : ℚ) (472219 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (11 / 10) (3 / 5))) := by
    rw [show utilityCutoff crraThree (11 / 10) (3 / 5) = ((4875 / 69938) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (4875 / 69938)
  unfold illustrationX exchangeThreshold
  norm_num at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem crraThree_X_a_1_2 :
    Enclosed 6.24501 6.25499 (illustrationX crraThree (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (3 / 5) (3 / 5))) := by
    rw [show utilityCutoff crraThree (3 / 5) (3 / 5) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  unfold illustrationX exchangeThreshold
  norm_num at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem crraThree_X_nonmonotone :
    illustrationX crraThree 1 < illustrationX crraThree 6 ∧
    illustrationX crraThree 6 < illustrationX crraThree (1 / 2) := by
  constructor
  · linarith [crraThree_X_a_1_1.2, crraThree_X_a_6_1.1]
  · linarith [crraThree_X_a_6_1.2, crraThree_X_a_1_2.1]

theorem log_ratio_w_1_10_a_3_2 :
    Enclosed 1.36501 1.37499 (illustrationRatio Real.log (1 / 10) (3 / 2)) := by
  have h1 : Enclosed (353940 / 1000000 : ℚ) (353949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (8 / 5) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (374691 / 1000000), (374696 / 1000000)
  have h2 : Enclosed (258932 / 1000000 : ℚ) (258941 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (21 / 10) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (646625 / 1000000), (646630 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem log_ratio_w_1_10_a_1_1 :
    Enclosed 1.50501 1.51499 (illustrationRatio Real.log (1 / 10) (1 / 1)) := by
  have h1 : Enclosed (398265 / 1000000 : ℚ) (398274 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (11 / 10) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (257827 / 1000000), (257832 / 1000000)
  have h2 : Enclosed (263518 / 1000000 : ℚ) (263527 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (8 / 5) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (632520 / 1000000), (632525 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem log_ratio_w_1_10_a_1_2 :
    Enclosed 1.83501 1.84499 (illustrationRatio Real.log (1 / 10) (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 5) (3 / 5))) := by
    rw [show utilityCutoff Real.log (3 / 5) (3 / 5) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  have h2 : Enclosed (272208 / 1000000 : ℚ) (272217 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (11 / 10) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (606133 / 1000000), (606138 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem log_ratio_w_1_10_a_1_4 :
    Enclosed 1.44501 1.45499 (illustrationRatio Real.log (1 / 10) (1 / 4)) := by
  have h1 : Enclosed (407637 / 1000000 : ℚ) (407646 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (7 / 20) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (233612 / 1000000), (233617 / 1000000)
  have h2 : Enclosed (280305 / 1000000 : ℚ) (280314 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (17 / 20) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (581919 / 1000000), (581924 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem log_ratio_w_1_10_a_0_1 :
    Enclosed 0.99501 1.00499 (illustrationRatio Real.log (1 / 10) (0 / 1)) := by
  have h1 : Enclosed (294940 / 1000000 : ℚ) (294949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (1 / 10) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (538994 / 1000000), (538999 / 1000000)
  have h2 : Enclosed (294940 / 1000000 : ℚ) (294949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 5) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (538994 / 1000000), (538999 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_1_2_a_3_2 :
    Enclosed 1.26501 1.27499 (illustrationRatio Real.log (1 / 2) (3 / 2)) := by
  have h1 : Enclosed (386791 / 1000000 : ℚ) (386800 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (2 / 1) (1 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (287680 / 1000000), (287685 / 1000000)
  have h2 : Enclosed (304732 / 1000000 : ℚ) (304741 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (5 / 2) (1 / 2))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (510823 / 1000000), (510828 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_1_1_a_3_2 :
    Enclosed 1.19501 1.20499 (illustrationRatio Real.log (1 / 1) (3 / 2)) := by
  have h1 : Enclosed (411707 / 1000000 : ℚ) (411716 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (5 / 2) (3 / 2))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (223141 / 1000000), (223146 / 1000000)
  have h2 : Enclosed (342563 / 1000000 : ℚ) (342572 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 1) (1 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (405463 / 1000000), (405468 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_2_1_a_3_2 :
    Enclosed 1.12501 1.13499 (illustrationRatio Real.log (2 / 1) (3 / 2)) := by
  have h1 : Enclosed (438741 / 1000000 : ℚ) (438750 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (7 / 2) (5 / 2))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (154148 / 1000000), (154153 / 1000000)
  have h2 : Enclosed (386791 / 1000000 : ℚ) (386800 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (4 / 1) (2 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (287680 / 1000000), (287685 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_5_1_a_3_2 :
    Enclosed 1.0668 1.0670 (illustrationRatio Real.log (5 / 1) (3 / 2)) := by
  have h1 : Enclosed (468097 / 1000000 : ℚ) (468106 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (13 / 2) (11 / 2))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (80040 / 1000000), (80045 / 1000000)
  have h2 : Enclosed (438741 / 1000000 : ℚ) (438750 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (7 / 1) (5 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (154148 / 1000000), (154153 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_1_2_a_1_2 :
    Enclosed 1.45501 1.46499 (illustrationRatio Real.log (1 / 2) (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (1 / 1) (1 / 1))) := by
    rw [show utilityCutoff Real.log (1 / 1) (1 / 1) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  have h2 : Enclosed (342563 / 1000000 : ℚ) (342572 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 2) (1 / 2))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (405463 / 1000000), (405468 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_1_1_a_1_2 :
    Enclosed 1.28501 1.29499 (illustrationRatio Real.log (1 / 1) (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 2) (3 / 2))) := by
    rw [show utilityCutoff Real.log (3 / 2) (3 / 2) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  have h2 : Enclosed (386791 / 1000000 : ℚ) (386800 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (2 / 1) (1 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (287680 / 1000000), (287685 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_2_1_a_1_2 :
    Enclosed 1.16501 1.17499 (illustrationRatio Real.log (2 / 1) (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (5 / 2) (5 / 2))) := by
    rw [show utilityCutoff Real.log (5 / 2) (5 / 2) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  have h2 : Enclosed (427661 / 1000000 : ℚ) (427670 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 1) (2 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (182319 / 1000000), (182324 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem log_ratio_w_5_1_a_1_2 :
    Enclosed 1.0744 1.0746 (illustrationRatio Real.log (5 / 1) (1 / 2)) := by
  have h1 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (11 / 2) (11 / 2))) := by
    rw [show utilityCutoff Real.log (11 / 2) (11 / 2) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  have h2 : Enclosed (465327 / 1000000 : ℚ) (465336 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (6 / 1) (5 / 1))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (87009 / 1000000), (87014 / 1000000)
  unfold illustrationRatio utilityRatio exchangeThreshold diagonalThreshold
  norm_num at h1 h2 ⊢
  exact enclose_ratio h1 h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem log_ratio_w_1_10_reversal :
    illustrationRatio Real.log (1 / 10) (3 / 2) < illustrationRatio Real.log (1 / 10) (1 / 2) := by
  linarith [log_ratio_w_1_10_a_3_2.2, log_ratio_w_1_10_a_1_2.1]

theorem log_ratio_w_1_2_reversal :
    illustrationRatio Real.log (1 / 2) (3 / 2) < illustrationRatio Real.log (1 / 2) (1 / 2) := by
  linarith [log_ratio_w_1_2_a_3_2.2, log_ratio_w_1_2_a_1_2.1]

theorem log_ratio_w_1_1_reversal :
    illustrationRatio Real.log (1 / 1) (3 / 2) < illustrationRatio Real.log (1 / 1) (1 / 2) := by
  linarith [log_ratio_w_1_1_a_3_2.2, log_ratio_w_1_1_a_1_2.1]

theorem log_ratio_w_2_1_reversal :
    illustrationRatio Real.log (2 / 1) (3 / 2) < illustrationRatio Real.log (2 / 1) (1 / 2) := by
  linarith [log_ratio_w_2_1_a_3_2.2, log_ratio_w_2_1_a_1_2.1]

theorem log_ratio_w_5_1_reversal :
    illustrationRatio Real.log (5 / 1) (3 / 2) < illustrationRatio Real.log (5 / 1) (1 / 2) := by
  linarith [log_ratio_w_5_1_a_3_2.2, log_ratio_w_5_1_a_1_2.1]

theorem log_background_a_3_2 :
    Enclosed 82.9501 83.0499 (illustrationBackground Real.log (3 / 2)) := by
  have h1 : Enclosed (449564 / 1000000 : ℚ) (449573 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (21 / 10) (8 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (126749 / 1000000), (126754 / 1000000)
  have h2 : Enclosed (294940 / 1000000 : ℚ) (294949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 5) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (538994 / 1000000), (538999 / 1000000)
  have h3 : Enclosed (258932 / 1000000 : ℚ) (258941 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (21 / 10) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (646625 / 1000000), (646630 / 1000000)
  have h4 : Enclosed (353940 / 1000000 : ℚ) (353949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (8 / 5) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (374691 / 1000000), (374696 / 1000000)
  unfold illustrationBackground
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem log_background_a_1_2 :
    Enclosed 81.6501 81.7499 (illustrationBackground Real.log (1 / 2)) := by
  have h1 : Enclosed (398265 / 1000000 : ℚ) (398274 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (11 / 10) (3 / 5))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (257827 / 1000000), (257832 / 1000000)
  have h2 : Enclosed (294940 / 1000000 : ℚ) (294949 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 5) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (538994 / 1000000), (538999 / 1000000)
  have h3 : Enclosed (272208 / 1000000 : ℚ) (272217 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (11 / 10) (1 / 10))) := by
    rw [log_cutoff _ _ (by norm_num) (by norm_num)]
    conv in Real.log _ => norm_num [max_def]
    log_tail (606133 / 1000000), (606138 / 1000000)
  have h4 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff Real.log (3 / 5) (3 / 5))) := by
    rw [show utilityCutoff Real.log (3 / 5) (3 / 5) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  unfold illustrationBackground
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem crraThree_background_a_3_2 :
    Enclosed 78.7501 78.8499 (illustrationBackground crraThree (3 / 2)) := by
  have h1 : Enclosed (496733 / 1000000 : ℚ) (496742 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (21 / 10) (8 / 5))) := by
    rw [show utilityCutoff crraThree (21 / 10) (8 / 5) = ((9875 / 1207458) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (9875 / 1207458)
  have h2 : Enclosed (250410 / 1000000 : ℚ) (250419 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (3 / 5) (1 / 10))) := by
    rw [show utilityCutoff crraThree (3 / 5) (1 / 10) = ((2375 / 3528) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (2375 / 3528)
  have h3 : Enclosed (470118 / 1000000 : ℚ) (470127 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (21 / 10) (1 / 10))) := by
    rw [show utilityCutoff crraThree (21 / 10) (1 / 10) = ((4000 / 53361) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (4000 / 53361)
  have h4 : Enclosed (478273 / 1000000 : ℚ) (478282 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (8 / 5) (3 / 5))) := by
    rw [show utilityCutoff crraThree (8 / 5) (3 / 5) = ((3375 / 61952) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (3375 / 61952)
  unfold illustrationBackground
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem crraThree_background_a_1_2 :
    Enclosed 79.6501 79.7499 (illustrationBackground crraThree (1 / 2)) := by
  have h1 : Enclosed (472210 / 1000000 : ℚ) (472219 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (11 / 10) (3 / 5))) := by
    rw [show utilityCutoff crraThree (11 / 10) (3 / 5) = ((4875 / 69938) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (4875 / 69938)
  have h2 : Enclosed (250410 / 1000000 : ℚ) (250419 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (3 / 5) (1 / 10))) := by
    rw [show utilityCutoff crraThree (3 / 5) (1 / 10) = ((2375 / 3528) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (2375 / 3528)
  have h3 : Enclosed (403643 / 1000000 : ℚ) (403652 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (11 / 10) (1 / 10))) := by
    rw [show utilityCutoff crraThree (11 / 10) (1 / 10) = ((2125 / 8712) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (2125 / 8712)
  have h4 : Enclosed (499996 / 1000000 : ℚ) (500004 / 1000000 : ℚ)
      (normalTail (utilityCutoff crraThree (3 / 5) (3 / 5))) := by
    rw [show utilityCutoff crraThree (3 / 5) (3 / 5) = ((0 / 1) : ℚ) by
      norm_num [utilityCutoff, crraThree, max_def]]
    rational_tail (0 / 1)
  unfold illustrationBackground
  norm_num at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ## B.4. Xu’s reported cell shares -/

private theorem tail_0_2 :
    Enclosed (42074027 / 100000000 : ℚ) (42074032 / 100000000 : ℚ) (normalTail (0.2 : ℚ)) := by
  rational_tail 0.2

private theorem tail_0_3 :
    Enclosed (38208855 / 100000000 : ℚ) (38208860 / 100000000 : ℚ) (normalTail (0.3 : ℚ)) := by
  rational_tail 0.3

private theorem tail_0_5 :
    Enclosed (30853751 / 100000000 : ℚ) (30853756 / 100000000 : ℚ) (normalTail (0.5 : ℚ)) := by
  rational_tail 0.5

private theorem tail_0_7 :
    Enclosed (24196363 / 100000000 : ℚ) (24196368 / 100000000 : ℚ) (normalTail (0.7 : ℚ)) := by
  rational_tail 0.7

private theorem tail_0_8 :
    Enclosed (21185537 / 100000000 : ℚ) (21185542 / 100000000 : ℚ) (normalTail (0.8 : ℚ)) := by
  rational_tail 0.8

private theorem tail_1_3 :
    Enclosed (9680046 / 100000000 : ℚ) (9680051 / 100000000 : ℚ) (normalTail (1.3 : ℚ)) := by
  rational_tail 1.3

private theorem tail_2_0 :
    Enclosed (22748 / 1000000 : ℚ) (22753 / 1000000 : ℚ) (normalTail (2.0 : ℚ)) := by
  rational_tail 2.0

noncomputable def xuSameBackground (p11 p10 p01 p00 a : ℝ) : ℝ :=
  100 * (1 - mixed (p11 * p10 + p01 * p00) (p11 * p00) (p10 * p01)
    normalTail (1 / 2) a (1 / 2))

theorem xu_odds_ratios :
    Enclosed 4.37501 4.38499 ((0.099 * 0.460) / (0.025 * 0.416)) ∧
    Enclosed 8.78501 8.79499 ((0.085 * 0.500) / (0.012 * 0.403)) := by
  norm_num [Enclosed]

theorem gaussian_switch_value :
    Enclosed 1.64501 1.65499 (Real.exp (1 / 2)) := by
  rcases exp_bracket (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) with ⟨h₁, h₂⟩
  norm_num [Finset.sum_range_succ] at h₁ h₂
  constructor <;> linarith

theorem xu_odds_above_gaussian_switch :
    Real.exp (1 / 2) < (0.099 * 0.460) / (0.025 * 0.416) ∧
    Real.exp (1 / 2) < (0.085 * 0.500) / (0.012 * 0.403) := by
  constructor <;> linarith [gaussian_switch_value.2]

private theorem xu_sameBackground_mono {p11 p10 p01 p00 : ℝ}
    (hx : 0 < p10 * p01) (hd : 0 < p11 * p00)
    (hθ : Real.exp (1 / 2) < (p11 * p00) / (p10 * p01)) :
    StrictMonoOn (xuSameBackground p11 p10 p01 p00) (Set.Icc 0 (3 / 2)) := by
  let k := p11 * p10 + p01 * p00
  let d := p11 * p00
  let x := p10 * p01
  let g := fun a => 1 - mixed k d x normalTail (1 / 2) a (1 / 2)
  have hcont : Continuous normalTail := continuous_iff_continuousAt.mpr
    fun a => (hasDerivAt_normalTail a).continuousAt
  have hlower : StrictMonoOn g (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · apply Continuous.continuousOn
      unfold g mixed
      fun_prop
    · intro a ha
      rw [interior_Icc] at ha
      change 0 < deriv (fun t => 1 - mixed k d x normalTail (1 / 2) t (1 / 2)) a
      have hf := ProbabilityTheory.gaussianPDFReal_pos 0 1 (a + 1 / 2) one_ne_zero
      apply (same_origin_below_rate_iff ha.2 hx hf
        (hasDerivAt_normalTail _) (hasDerivAt_normalTail _)).1.mpr
      simp only [normal_density]
      have hn : normalFactor ≠ 0 := by unfold normalFactor; positivity
      rw [show (normalFactor * Real.exp (-(1 / 2 : ℝ) * (1 / 2 - a) ^ 2)) /
          (normalFactor * Real.exp (-(1 / 2 : ℝ) * (a + 1 / 2) ^ 2)) = Real.exp a by
        rw [mul_div_mul_left _ _ hn, ← Real.exp_sub]
        congr 1
        ring]
      exact (Real.exp_le_exp.mpr ha.2.le).trans_lt hθ
  have hupper : StrictMonoOn g (Set.Ici (1 / 2)) := by
    intro a ha c hc hac
    have ha' : (1 / 2 : ℝ) ≤ a := ha
    have hc' : (1 / 2 : ℝ) ≤ c := hc
    dsimp [g, mixed]
    rw [abs_of_nonneg (sub_nonneg.mpr ha'), abs_of_nonneg (sub_nonneg.mpr hc')]
    have h₁ : d * normalTail (c + 1 / 2) < d * normalTail (a + 1 / 2) :=
      mul_lt_mul_of_pos_left (strictAnti_normalTail (add_lt_add_left hac (1 / 2))) hd
    have h₂ : x * normalTail (c - 1 / 2) < x * normalTail (a - 1 / 2) :=
      mul_lt_mul_of_pos_left (strictAnti_normalTail (sub_lt_sub_right hac (1 / 2))) hx
    linarith only [h₁, h₂]
  intro a ha c hc hac
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  change g a < g c
  by_cases ha' : a < 1 / 2
  · rcases le_or_gt c (1 / 2) with hc' | hc'
    · exact hlower ⟨ha.1, ha'.le⟩ ⟨hc.1, hc'⟩ hac
    · exact (hlower ⟨ha.1, ha'.le⟩ ⟨by norm_num, le_rfl⟩ ha').trans
        (hupper le_rfl hc'.le hc')
  · exact hupper (le_of_not_gt ha') ((le_of_not_gt ha').trans hac.le) hac

theorem xu_men_same_background_strictMono :
    StrictMonoOn (xuSameBackground 0.099 0.025 0.416 0.460) (Set.Icc 0 (3 / 2)) :=
  xu_sameBackground_mono (by norm_num) (by norm_num) xu_odds_above_gaussian_switch.1

theorem xu_women_same_background_strictMono :
    StrictMonoOn (xuSameBackground 0.085 0.012 0.403 0.500) (Set.Icc 0 (3 / 2)) :=
  xu_sameBackground_mono (by norm_num) (by norm_num) xu_odds_above_gaussian_switch.2

theorem xu_men_same_background :
    Enclosed 87.4501 87.5499 (xuSameBackground 0.099 0.025 0.416 0.460 (3 / 2)) ∧
    Enclosed 84.5501 84.6499 (xuSameBackground 0.099 0.025 0.416 0.460 0) := by
  have h₁ := tail_0_5
  have h₂ := tail_2_0
  have h₃ : Enclosed (158655 / 1000000 : ℚ) (158656 / 1000000 : ℚ) (normalTail (1 : ℚ)) := by
    rational_tail 1
  norm_num [xuSameBackground, mixed] at h₁ h₂ h₃ ⊢
  exact ⟨⟨by linarith [h₁.2, h₂.2, h₃.2], by linarith [h₁.1, h₂.1, h₃.1]⟩,
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩⟩

theorem xu_women_same_background :
    Enclosed 87.1501 87.2499 (xuSameBackground 0.085 0.012 0.403 0.500 (3 / 2)) ∧
    Enclosed 84.5501 84.6499 (xuSameBackground 0.085 0.012 0.403 0.500 0) := by
  have h₁ := tail_0_5
  have h₂ := tail_2_0
  have h₃ : Enclosed (158655 / 1000000 : ℚ) (158656 / 1000000 : ℚ) (normalTail (1 : ℚ)) := by
    rational_tail 1
  norm_num [xuSameBackground, mixed] at h₁ h₂ h₃ ⊢
  exact ⟨⟨by linarith [h₁.2, h₂.2, h₃.2], by linarith [h₁.1, h₂.1, h₃.1]⟩,
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩⟩

/-! ## B.6. Own-type expectations in the equal-share gender example -/

theorem gender_normal_probabilities :
    Enclosed 0.61501 0.62499 (normalTail (-0.3)) ∧
    Enclosed 0.37501 0.38499 (normalTail 0.3) := by
  rw [show (-0.3 : ℝ) = -(0.3 : ℝ) by norm_num, normalTail_neg]
  have h := tail_0_3
  norm_num at h
  exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩,
    ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem gender_example_cutoffs :
    genderCutoff 0.5 0.8 0.2 (false, true) (true, false) = -0.3 ∧
    genderCutoff 0.5 0.8 0.2 (true, false) (false, true) = 0.3 := by
  norm_num [genderCutoff, value, max_def]

theorem gender_example_acceptance :
    Enclosed 0.61501 0.62499
      (normalTail (genderCutoff 0.5 0.8 0.2 (false, true) (true, false))) ∧
    Enclosed 0.37501 0.38499
      (normalTail (genderCutoff 0.5 0.8 0.2 (true, false) (false, true))) := by
  rw [gender_example_cutoffs.1, gender_example_cutoffs.2]
  exact gender_normal_probabilities

private noncomputable def genderTailExpression : ℝ :=
  (2 * (normalTail 0.2 - normalTail 0.8) + normalTail 0.7 - normalTail 1.3 +
    normalTail (-0.3) - normalTail 0.3) / 8

private theorem gender_mass_enclosure : Enclosed 0.0997501 0.0998499 genderTailExpression := by
  unfold genderTailExpression
  rw [show (-0.3 : ℝ) = -(0.3 : ℝ) by norm_num, normalTail_neg]
  have h₂ := tail_0_2
  have h₃ := tail_0_3
  have h₇ := tail_0_7
  have h₈ := tail_0_8
  have h₁₃ := tail_1_3
  norm_num at h₂ h₃ h₇ h₈ h₁₃
  exact ⟨by linarith [h₂.1, h₃.2, h₇.1, h₈.2, h₁₃.2],
    by linarith [h₂.2, h₃.1, h₇.2, h₈.1, h₁₃.1]⟩

noncomputable def exampleGenderMass : Kind → Kind → ℝ :=
  genderFirstMass (fun _ => 1 / 4) normalTail 0.5 0.8 0.2

noncomputable def exampleRemainingMen (i : Kind) : ℝ :=
  1 / 4 - ∑ j, exampleGenderMass i j

noncomputable def exampleRemainingWomen (i : Kind) : ℝ :=
  1 / 4 - ∑ j, exampleGenderMass j i

/-- Mass of men and women without an own-type partner under own-type expectations.
The two populations have total mass two. -/
noncomputable def genderExampleUnmatched : ℝ :=
  ∑ i : Kind, ((exampleRemainingMen i - min (exampleRemainingMen i) (exampleRemainingWomen i)) +
    (exampleRemainingWomen i - min (exampleRemainingMen i) (exampleRemainingWomen i)))

private theorem genderExampleUnmatched_eq : genderExampleUnmatched = genderTailExpression := by
  unfold genderExampleUnmatched genderTailExpression
  simp only [gender_unmatched_type, exampleRemainingMen, exampleRemainingWomen,
    Fintype.sum_prod_type, Fintype.sum_bool, exampleGenderMass]
  norm_num [genderFirstMass, genderCutoff, value, max_def]
  have h1 := strictAnti_normalTail (show (0.2 : ℝ) < 0.8 by norm_num)
  have h2 := strictAnti_normalTail (show (0.7 : ℝ) < 1.3 by norm_num)
  have h3 := strictAnti_normalTail (show (-0.3 : ℝ) < 0.3 by norm_num)
  simp only [show (1 : ℝ) / 5 = 0.2 by norm_num, show (4 : ℝ) / 5 = 0.8 by norm_num,
    show (7 : ℝ) / 10 = 0.7 by norm_num, show (13 : ℝ) / 10 = 1.3 by norm_num,
    show (3 : ℝ) / 10 = 0.3 by norm_num]
  repeat' first | rw [abs_of_nonneg (by linarith only [h1,h2,h3])]
                | rw [abs_of_nonpos (by linarith only [h1,h2,h3])]
  ring

theorem gender_example_unmatched :
    Enclosed 0.0997501 0.0998499 genderExampleUnmatched := by
  rw [genderExampleUnmatched_eq]
  exact gender_mass_enclosure

theorem gender_example_unmatched_percent :
    Enclosed 4.9501 5.0499 (100 * genderExampleUnmatched / 2) := by
  exact ⟨by linarith [gender_example_unmatched.1], by linarith [gender_example_unmatched.2]⟩

end MatchingDoors
