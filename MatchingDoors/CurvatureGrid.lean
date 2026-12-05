module

public import MatchingDoors.Intervals
public import MatchingDoors.NormalHazard
public import MatchingDoors.Extensions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Certified exchange ratios at curvature 0.4 (Appendix B.5) -/

@[expose] public section

namespace MatchingDoors.CurvatureGrid

open NormalBounds

noncomputable def intermediateRatio (a : ℝ) : ℝ :=
  utilityRatio (crra (2 / 5)) normalTail (1 / 10) a (1 / 2)

private theorem power_bracket {x l h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (ha : l ^ (5 : ℕ) ≤ x ^ (3 : ℕ)) (hb : x ^ (3 : ℕ) ≤ h ^ (5 : ℕ)) :
    l ≤ x ^ (3/5 : ℝ) ∧ x ^ (3/5 : ℝ) ≤ h := by
  have he : (x ^ (3/5 : ℝ)) ^ (5 : ℕ) = x ^ (3 : ℕ) := by
    rw [← Real.rpow_mul_natCast hx]
    rw [show (3/5 : ℝ) * (5:ℕ) = (3:ℝ) by norm_num, Real.rpow_ofNat]
  have hp : 0 ≤ x ^ (3/5 : ℝ) := Real.rpow_nonneg hx _
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) hp (he ▸ ha),
    le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) hh (he ▸ hb)⟩

private def rangeTail (l h : ℚ) : Bounds := ⟨(tailBounds h).lo, (tailBounds l).hi⟩

private theorem rangeTail_sound {l h : ℚ} {x : ℝ}
    (hx : (l : ℝ) ≤ x ∧ x ≤ (h : ℝ))
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (pl : 0 ≤ evalTerms l (primTerms lower)) (ph : 0 ≤ evalTerms h (primTerms lower)) :
    (rangeTail l h).Holds (normalTail x) :=
  ⟨(tailBounds_holds hh ph).1.trans (strictAnti_normalTail.antitone hx.2),
   (strictAnti_normalTail.antitone hx.1).trans (tailBounds_holds hl pl).2⟩

private theorem range_ratio {x y : ℝ} {xl xh yl yh l h : ℚ}
    (hx : (xl : ℝ) ≤ x ∧ x ≤ (xh : ℝ)) (hy : (yl : ℝ) ≤ y ∧ y ≤ (yh : ℝ))
    (cert : (0 ≤ xl ∧ 0 ≤ xh ∧ 0 ≤ yl ∧ 0 ≤ yh) ∧
      (0 ≤ evalTerms xl (primTerms lower) ∧ 0 ≤ evalTerms xh (primTerms lower) ∧
       0 ≤ evalTerms yl (primTerms lower) ∧ 0 ≤ evalTerms yh (primTerms lower)) ∧
      (0 ≤ (rangeTail xl xh).lo ∧ 0 < (rangeTail yl yh).lo) ∧
      (l < ((rangeTail xl xh).div (rangeTail yl yh)).lo ∧
       ((rangeTail xl xh).div (rangeTail yl yh)).hi < h)) :
    (l : ℝ) < normalTail x / normalTail y ∧ normalTail x / normalTail y < (h : ℝ) := by
  rcases cert with ⟨⟨ax, bx, ay, by'⟩, ⟨cx, dx, cy, dy⟩, ⟨nx, py⟩, ⟨hlt, hgt⟩⟩
  have hx' := rangeTail_sound hx ax bx cx dx
  have hy' := rangeTail_sound hy ay by' cy dy
  have hb := Bounds.holds_div hx' hy' nx py
  exact ⟨(Rat.cast_lt.mpr hlt).trans_le hb.1, hb.2.trans_lt (Rat.cast_lt.mpr hgt)⟩

private theorem expanded_intermediate {a : ℝ} (ha : 1/2 ≤ a) :
    intermediateRatio a = normalTail ((0.2 + 2*a) ^ (3/5 : ℝ) / (3/5) -
      (0.7+a) ^ (3/5 : ℝ) / (3/5)) /
      normalTail ((1.2 + 2*a) ^ (3/5 : ℝ) / (3/5) - (0.7+a) ^ (3/5 : ℝ) / (3/5)) := by
  unfold intermediateRatio utilityRatio exchangeThreshold diagonalThreshold utilityCutoff
  rw [max_eq_left (by linarith : (1/10 : ℝ) + 1/2 ≤ 1/10 + a),
      max_eq_left (by linarith : (1/10 : ℝ) ≤ 1/10 + a + 1/2)]
  unfold crra
  simp only [ite_eq_right (by norm_num : (2/5 : ℝ) ≠ 1), show (1 - 2/5 : ℝ) = 3/5 by norm_num]
  have h₁ : 2 * (1/10 + a) = 0.2 + 2*a := by ring
  have h₂ : 1/10 + a + (1/10 + 1/2) = 0.7+a := by ring
  have h₃ : 2 * (1/10 + a + 1/2) = 1.2 + 2*a := by ring
  have h₄ : 1/10 + a + 1/2 + 1/10 = 0.7+a := by ring
  rw [h₁, h₂, h₃, h₄]

set_option maxRecDepth 10000 in
theorem intermediate_at_three_b :
    ((2.4405 : ℚ) : ℝ) < intermediateRatio 1.5 ∧
    intermediateRatio 1.5 < ((2.4415 : ℚ) : ℝ) := by
  rw [expanded_intermediate (by norm_num)]
  simp only [show (0.2 + 2*1.5 : ℝ) = 3.2 by norm_num,
    show (0.7+1.5 : ℝ) = 2.2 by norm_num, show (1.2+2*1.5 : ℝ) = 4.2 by norm_num]
  have hx := power_bracket (x := 3.2) (l := 2.0095091) (h := 2.0095092)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy := power_bracket (x := 2.2) (l := 1.6049208) (h := 1.6049209)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz := power_bracket (x := 4.2) (l := 2.3656450) (h := 2.3656451)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply range_ratio (xl := 0.674313) (xh := 0.674315) (yl := 1.267873) (yh := 1.267875)
  · constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · constructor <;> push_cast <;> linarith [hz.1, hz.2, hy.1, hy.2]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem intermediate_at_point_six_four :
    ((2.4085 : ℚ) : ℝ) < intermediateRatio 0.64 ∧
    intermediateRatio 0.64 < ((2.4095 : ℚ) : ℝ) := by
  rw [expanded_intermediate (by norm_num)]
  simp only [show (0.2 + 2*0.64 : ℝ) = 1.48 by norm_num,
    show (0.7+0.64 : ℝ) = 1.34 by norm_num, show (1.2+2*0.64 : ℝ) = 2.48 by norm_num]
  have hx := power_bracket (x := 1.48) (l := 1.2651937) (h := 1.2651938)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hy := power_bracket (x := 1.34) (l := 1.1919632) (h := 1.1919633)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz := power_bracket (x := 2.48) (l := 1.7245310) (h := 1.7245311)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply range_ratio (xl := 0.122050) (xh := 0.122052) (yl := 0.887612) (yh := 0.887614)
  · constructor <;> push_cast <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · constructor <;> push_cast <;> linarith [hz.1, hz.2, hy.1, hy.2]
  · decide +kernel

set_option maxRecDepth 10000 in
theorem intermediate_at_b :
    ((2.4105 : ℚ) : ℝ) < intermediateRatio 0.5 ∧
    intermediateRatio 0.5 < ((2.4115 : ℚ) : ℝ) := by
  rw [expanded_intermediate (by norm_num)]
  simp only [show (0.2 + 2*0.5 : ℝ) = 1.2 by norm_num,
    show (0.7+0.5 : ℝ) = 1.2 by norm_num, show (1.2+2*0.5 : ℝ) = 2.2 by norm_num, sub_self]
  have hy := power_bracket (x := 1.2) (l := 1.1156006) (h := 1.1156007)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz := power_bracket (x := 2.2) (l := 1.6049208) (h := 1.6049209)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply range_ratio (xl := 0) (xh := 0) (yl := 0.815533) (yh := 0.815535)
  · norm_num
  · constructor <;> push_cast <;> linarith [hz.1, hz.2, hy.1, hy.2]
  · decide +kernel

/-- At curvature `0.4`, the exchange ratio falls and then rises across the three
certified prices in `[b, 3 * b]`. -/
theorem intermediate_nonmonotone :
    ¬ MonotoneOn intermediateRatio (Set.Icc (0.5 : ℝ) 1.5) ∧
    ¬ AntitoneOn intermediateRatio (Set.Icc (0.5 : ℝ) 1.5) := by
  constructor
  · intro h
    have hi := h (show (0.5 : ℝ) ∈ Set.Icc (0.5 : ℝ) 1.5 by norm_num [Set.mem_Icc])
      (show (0.64 : ℝ) ∈ Set.Icc (0.5 : ℝ) 1.5 by norm_num [Set.mem_Icc])
      (by norm_num : (0.5 : ℝ) ≤ 0.64)
    have hx := intermediate_at_b.1
    have hy := intermediate_at_point_six_four.2
    norm_num at hx hy
    linarith
  · intro h
    have hi := h (show (0.64 : ℝ) ∈ Set.Icc (0.5 : ℝ) 1.5 by norm_num [Set.mem_Icc])
      (show (1.5 : ℝ) ∈ Set.Icc (0.5 : ℝ) 1.5 by norm_num [Set.mem_Icc])
      (by norm_num : (0.64 : ℝ) ≤ 1.5)
    have hx := intermediate_at_point_six_four.2
    have hy := intermediate_at_three_b.1
    norm_num at hx hy
    linarith

end MatchingDoors.CurvatureGrid
