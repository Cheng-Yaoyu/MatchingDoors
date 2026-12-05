module

public import MatchingDoors.GenderEquilibrium
public import MatchingDoors.Accounting
public import MatchingDoors.Intervals
public import MatchingDoors.NormalHazard
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-! # The equal-share normal equilibrium in Appendix B.6 -/

@[expose] public section

namespace MatchingDoors.GenderExample

open NormalBounds Set ProbabilityTheory
open scoped NNReal

abbrev Coordinates := Fin 4 → ℝ

/-- The four continuation values that receive contributions from the residual pool:
Ace man, Neither man, Both woman, and Heir woman, in that order. -/
def center : Coordinates := ![0.4824969491, 0.0429120686, 1.2013623691, 0.7095138744]

def region : Set Coordinates := Metric.closedBall center 0.000001

noncomputable def shares : Kind → ℝ := fun _ => 1 / 4

noncomputable def husbandValue := value (1 / 2) (4 / 5)
noncomputable def wifeValue := value (1 / 2) (1 / 5)

noncomputable def expectations (z : Coordinates) : GenderExpectations :=
  ⟨fun i => if i.2 then wifeValue i else if i.1 then z 0 else z 1,
   fun i => if i.2 then if i.1 then z 2 else z 3 else husbandValue i⟩

private theorem coordinate_dist (z w : Coordinates) (i : Fin 4) :
    |z i - w i| ≤ dist z w := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist z w i

private theorem coordinate_bounds {z : Coordinates} (hz : z ∈ region) (i : Fin 4) :
    center i - 0.000001 ≤ z i ∧ z i ≤ center i + 0.000001 := by
  have h := abs_le.mp ((coordinate_dist z center i).trans (Metric.mem_closedBall.mp hz))
  constructor <;> linarith only [h.1, h.2]

private noncomputable def cell (t : ℝ) : ℝ := normalTail t / 16

private theorem cell_lipschitz {t u d : ℝ} (h : |t - u| ≤ d) :
    |cell t - cell u| ≤ d / 40 := by
  have hL : LipschitzWith (0.4 : ℝ≥0) normalTail := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_normalTail x).differentiableAt)
    intro x
    rw [(hasDerivAt_normalTail x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_pos 0 1 x one_ne_zero).le,
      normal_density]
    have h₀ : 0 ≤ normalFactor := by linarith [normalFactor_bounds.1]
    have h₁ := Real.exp_le_one_iff.mpr (show -(1 / 2 : ℝ) * x ^ 2 ≤ 0 by
      nlinarith [sq_nonneg x])
    have h₂ := mul_le_mul_of_nonneg_left h₁ h₀
    rw [mul_one] at h₂
    change _ ≤ (0.4 : ℝ)
    linarith only [h₂, normalFactor_bounds.2]
  have h' := hL.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq] at h'
  change _ ≤ (0.4 : ℝ) * |t - u| at h'
  rw [cell, cell, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  linarith only [h, h']

private theorem normalTail_neg (t : ℝ) : normalTail (-t) = 1 - normalTail t := by
  have h := intervalIntegral.integral_comp_neg
    (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (a := 0) (b := t)
  simp only [neg_zero, neg_sq] at h
  rw [intervalIntegral.integral_symm (a := 0) (b := -t)] at h
  rw [normalTail_integral, normalTail_integral]
  have h := congrArg (normalFactor * ·) h
  simp only [mul_neg] at h
  linarith only [h]

private theorem cell_interval {q l u : ℚ} (hq : 0 ≤ q)
    (h0 : 0 ≤ evalTerms q (primTerms lower))
    (hl : 16 * l ≤ (tailBounds q).lo) (hu : (tailBounds q).hi ≤ 16 * u) :
    (l : ℝ) ≤ cell q ∧ cell q ≤ (u : ℝ) := by
  have h := tailBounds_holds hq h0
  have hl' : ((16 * l : ℚ) : ℝ) ≤ ((tailBounds q).lo : ℝ) := Rat.cast_le.mpr hl
  have hu' : ((tailBounds q).hi : ℝ) ≤ ((16 * u : ℚ) : ℝ) := Rat.cast_le.mpr hu
  push_cast at hl' hu'
  simp only [Bounds.Holds] at h
  constructor <;> unfold cell <;> linarith only [h.1, h.2, hl', hu']

/-- The reduced cutoff matrix. Rows list the husband and columns the wife, in
Both, Ace, Heir, Neither order. The region determines the binding vote. -/
private def cutoff (z : Coordinates) (i j : Kind) : ℝ :=
  match i, j with
  | (true, true), (true, true) => 0
  | (true, true), (true, false) => 0.2
  | (true, true), (false, true) => 0.5
  | (true, true), (false, false) => 0.7
  | (true, false), (true, true) => z 2 - 0.5
  | (true, false), (true, false) => 0
  | (true, false), (false, true) => z 0 - 0.2
  | (true, false), (false, false) => z 0
  | (false, true), (true, true) => z 2 - 0.8
  | (false, true), (true, false) => -0.3
  | (false, true), (false, true) => 0
  | (false, true), (false, false) => 0.2
  | (false, false), (true, true) => z 2
  | (false, false), (true, false) => 0.5
  | (false, false), (false, true) => z 3
  | (false, false), (false, false) => z 1

private theorem cutoff_eq {z : Coordinates} (hz : z ∈ region) (i j : Kind) :
    genderEndogenousCutoff husbandValue wifeValue (expectations z) i j = cutoff z i j := by
  have h0 := coordinate_bounds hz (0 : Fin 4)
  have h1 := coordinate_bounds hz (1 : Fin 4)
  have h2 := coordinate_bounds hz (2 : Fin 4)
  have h3 := coordinate_bounds hz (3 : Fin 4)
  norm_num [center, Matrix.cons_val_zero, Matrix.cons_val_succ] at h0 h1 h2 h3
  rcases i with ⟨ei, oi⟩
  rcases j with ⟨ej, oj⟩
  cases ei <;> cases oi <;> cases ej <;> cases oj <;>
    norm_num [genderEndogenousCutoff, expectations, husbandValue, wifeValue, value, cutoff] <;>
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem first_eq {z : Coordinates} (hz : z ∈ region) (i j : Kind) :
    genderFirstRoundMass shares normalTail husbandValue wifeValue (expectations z) i j =
      cell (cutoff z i j) := by
  rw [genderFirstRoundMass, genderFirstRoundProbability, cutoff_eq hz, shares, shares, cell]
  ring

private structure Remaining where
  aceMen : ℝ
  neitherMen : ℝ
  bothWomen : ℝ
  heirWomen : ℝ
  aceLeft : ℝ
  neitherLeft : ℝ
  bothLeft : ℝ
  heirLeft : ℝ
  pool : ℝ

/-- Singles are initial masses minus the corresponding first-round row or column.
The residual masses take the difference and cancel the diagonal cell. -/
private noncomputable def remaining (z : Coordinates) : Remaining :=
  let ab := cell (z 2 - 0.5)
  let ah := cell (z 0 - 0.2)
  let an := cell (z 0)
  let hb := cell (z 2 - 0.8)
  let nb := cell (z 2)
  let nh := cell (z 3)
  let nn := cell (z 1)
  let s0 := cell 0
  let s2 := cell 0.2
  let sm3 := cell (-0.3)
  let s5 := cell 0.5
  let s7 := cell 0.7
  ⟨0.25 - (ab + s0 + ah + an),
   0.25 - (nb + s5 + nh + nn),
   0.25 - (s0 + ab + hb + nb),
   0.25 - (s5 + ah + s0 + nh),
   s2 + sm3 + s5 - ab - ah - an,
   s7 + an + s2 - nb - s5 - nh,
   s2 + s5 + s7 - ab - hb - nb,
   hb + sm3 + s2 - s5 - ah - nh,
   2 * s2 + sm3 + s7 - ab - ah - nb - nh⟩

private theorem pool_sum (z : Coordinates) :
    (remaining z).pool = (remaining z).aceLeft + (remaining z).neitherLeft ∧
    (remaining z).pool = (remaining z).bothLeft + (remaining z).heirLeft := by
  constructor <;> unfold remaining <;> dsimp only <;> ring

private noncomputable def meanW (r : Remaining) := 0.2 + 0.5 * (r.bothLeft / r.pool)
private noncomputable def meanM (r : Remaining) := 0.5 * (r.aceLeft / r.pool)

private noncomputable def update (z : Coordinates) : Coordinates :=
  let r := remaining z
  ![0.5 + r.aceLeft / r.aceMen * (meanW r - 0.5),
    r.neitherLeft / r.neitherMen * meanW r,
    1.3 + r.bothLeft / r.bothWomen * (meanM r - 1.3),
    0.8 + r.heirLeft / r.heirWomen * (meanM r - 0.8)]

private structure NearCenter (r : Remaining) (e : ℝ) : Prop where
  aceMen : 0.159684614 - e ≤ r.aceMen ∧ r.aceMen ≤ 0.159684614 + e
  neitherMen : 0.178423031 - e ≤ r.neitherMen ∧ r.neitherMen ≤ 0.178423031 + e
  bothWomen : 0.174973721 - e ≤ r.bothWomen ∧ r.bothWomen ≤ 0.174973721 + e
  heirWomen : 0.160229900 - e ≤ r.heirWomen ∧ r.heirWomen ≤ 0.160229900 + e
  aceLeft : 0.025133942 - e ≤ r.aceLeft ∧ r.aceLeft ≤ 0.025133942 + e
  neitherLeft : 0.019692796 - e ≤ r.neitherLeft ∧ r.neitherLeft ≤ 0.019692796 + e
  bothLeft : 0.016926314 - e ≤ r.bothLeft ∧ r.bothLeft ≤ 0.016926314 + e
  heirLeft : 0.027900424 - e ≤ r.heirLeft ∧ r.heirLeft ≤ 0.027900424 + e
  pool : 0.044826738 - e ≤ r.pool ∧ r.pool ≤ 0.044826738 + e


set_option maxHeartbeats 2000000 in
private theorem remaining_center : NearCenter (remaining center) 0.000000001 := by
  have hs2 := cell_interval (q := 0.2) (l := 0.02629626815) (u := 0.02629626818)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hs2
  have hs3 := cell_interval (q := 0.3) (l := 0.02388053610) (u := 0.02388053613)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hs3
  have hs5 := cell_interval (q := 0.5) (l := 0.01928359616) (u := 0.01928359619)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hs5
  have hs7 := cell_interval (q := 0.7) (l := 0.01512272825) (u := 0.01512272828)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hs7
  have hab := cell_interval (q := 0.7013623691) (l := 0.01509615311) (u := 0.01509615314)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hab
  have hah := cell_interval (q := 0.2824969491) (l := 0.02429882766) (u := 0.02429882769)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hah
  have han := cell_interval (q := 0.4824969491) (l := 0.01967040515) (u := 0.01967040518)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at han
  have hhb := cell_interval (q := 0.4013623691) (l := 0.02150479220) (u := 0.02150479223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hhb
  have hnb := cell_interval (q := 1.2013623691) (l := 0.00717533332) (u := 0.00717533335)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hnb
  have hnh := cell_interval (q := 0.7095138744) (l := 0.01493767638) (u := 0.01493767641)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hnh
  have hnn := cell_interval (q := 0.0429120686) (l := 0.03018036337) (u := 0.03018036340)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at hnn
  have hs0 : cell 0 = 0.03125 := by norm_num [cell, normalTail_zero]
  have hsm3 : (0.03861946387 : ℝ) ≤ cell (-0.3) ∧ cell (-0.3) ≤ 0.03861946390 := by
    rw [cell, show (-0.3 : ℝ) = -(0.3 : ℝ) by norm_num, normalTail_neg]
    unfold cell at hs3
    constructor <;> linarith only [hs3.1,hs3.2]
  constructor <;> norm_num [remaining, center, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    constructor <;> linarith only [hs0, hsm3.1, hsm3.2, hs2.1, hs2.2, hs3.1, hs3.2, hs5.1, hs5.2, hs7.1, hs7.2, hab.1, hab.2, hah.1, hah.2, han.1, han.2, hhb.1, hhb.2, hnb.1, hnb.2, hnh.1, hnh.2, hnn.1, hnn.2]


private structure Nearby (r s : Remaining) (d : ℝ) : Prop where
  aceMen : |r.aceMen - s.aceMen| ≤ 0.075 * d
  neitherMen : |r.neitherMen - s.neitherMen| ≤ 0.075 * d
  bothWomen : |r.bothWomen - s.bothWomen| ≤ 0.075 * d
  heirWomen : |r.heirWomen - s.heirWomen| ≤ 0.075 * d
  aceLeft : |r.aceLeft - s.aceLeft| ≤ 0.075 * d
  neitherLeft : |r.neitherLeft - s.neitherLeft| ≤ 0.075 * d
  bothLeft : |r.bothLeft - s.bothLeft| ≤ 0.075 * d
  heirLeft : |r.heirLeft - s.heirLeft| ≤ 0.075 * d
  pool : |r.pool - s.pool| ≤ 0.1 * d


private theorem remaining_diff (z w : Coordinates) : Nearby (remaining z) (remaining w) (dist z w) := by
  have h (i : Fin 4) (a : ℝ) : |cell (z i - a) - cell (w i - a)| ≤ dist z w / 40 :=
    cell_lipschitz (by convert coordinate_dist z w i using 2; ring)
  have h0 := abs_le.mp (cell_lipschitz (coordinate_dist z w 0))
  have h1 := abs_le.mp (cell_lipschitz (coordinate_dist z w 1))
  have h2 := abs_le.mp (cell_lipschitz (coordinate_dist z w 2))
  have h3 := abs_le.mp (cell_lipschitz (coordinate_dist z w 3))
  have hab := abs_le.mp (h 2 0.5)
  have hah := abs_le.mp (h 0 0.2)
  have hhb := abs_le.mp (h 2 0.8)
  constructor <;> unfold remaining <;> dsimp only <;> rw [abs_le] <;>
    constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,
      hab.1,hab.2,hah.1,hah.2,hhb.1,hhb.2,dist_nonneg (x := z) (y := w)]

private theorem remaining_region {z : Coordinates} (hz : z ∈ region) :
    NearCenter (remaining z) 0.000000101 := by
  have hd := remaining_diff z center
  have hz := Metric.mem_closedBall.mp hz
  constructor
  · have h := abs_le.mp hd.aceMen
    have c := remaining_center.aceMen
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.neitherMen
    have c := remaining_center.neitherMen
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.bothWomen
    have c := remaining_center.bothWomen
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.heirWomen
    have c := remaining_center.heirWomen
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.aceLeft
    have c := remaining_center.aceLeft
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.neitherLeft
    have c := remaining_center.neitherLeft
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.bothLeft
    have c := remaining_center.bothLeft
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.heirLeft
    have c := remaining_center.heirLeft
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]
  · have h := abs_le.mp hd.pool
    have c := remaining_center.pool
    constructor <;> linarith only [h.1,h.2,c.1,c.2,hz]


private theorem quotient_enclosure {a b al au bl bu l u : ℝ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu)
    (hl : l * bu ≤ al) (hu : au ≤ u * bl)
    (hbl : 0 < bl) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) :
    l ≤ a / b ∧ a / b ≤ u := by
  have hb0 := hbl.trans_le hb.1
  exact ⟨(le_div_iff₀ hb0).2 ((mul_le_mul_of_nonneg_left hb.2 hl0).trans (hl.trans ha.1)),
    (div_le_iff₀ hb0).2 (ha.2.trans (hu.trans (mul_le_mul_of_nonneg_left hb.1 hu0)))⟩

private theorem product_enclosure {a b al au bl bu : ℝ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu) (hal : 0 ≤ al) (hbl : 0 ≤ bl) :
    al * bl ≤ a * b ∧ a * b ≤ au * bu :=
  ⟨mul_le_mul ha.1 hb.1 hbl (hal.trans ha.1), mul_le_mul ha.2 hb.2 (hbl.trans hb.1)
    (hal.trans (ha.1.trans ha.2))⟩

private theorem difference_of_ratios {a b c d errA errB B R : ℝ}
    (ha : |a - c| ≤ errA) (hb : |b - d| ≤ errB)
    (hB : 0 < B) (hbl : B ≤ b) (hd : d ≠ 0) (hr : |c / d| ≤ R) :
    |a / b - c / d| ≤ (errA + R * errB) / B := by
  have hbpos := hB.trans_le hbl
  have hnonneg : 0 ≤ |c / d| := abs_nonneg _
  have hr0 := hnonneg.trans hr
  have herrB := (abs_nonneg _).trans hb
  rw [show a / b - c / d = ((a - c) - (c / d) * (b - d)) / b by
    field_simp; ring, abs_div, abs_of_pos hbpos]
  refine div_le_div_of_nonneg_right ?_ hbpos.le |>.trans
    (div_le_div_of_nonneg_left (add_nonneg ((abs_nonneg _).trans ha) (mul_nonneg hr0 herrB)) hB hbl)
  exact (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add ha (mul_le_mul hr hb (abs_nonneg _) hr0))

private theorem difference_of_products {a b c d errA errB A B : ℝ}
    (ha : |a - c| ≤ errA) (hb : |b - d| ≤ errB) (ha0 : |c| ≤ A) (hb0 : |b| ≤ B) :
    |a * b - c * d| ≤ errA * B + A * errB := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb0 (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul ha0 hb (abs_nonneg _) ((abs_nonneg _).trans ha0))

private theorem center_mem : center ∈ region :=
  Metric.mem_closedBall.mpr (by rw [dist_self]; norm_num)

private theorem center_residual : dist (update center) center ≤ 0.0000001 := by
  let r := remaining center
  have b := remaining_center
  have a := quotient_enclosure b.aceLeft b.aceMen (l := 0.15739738) (u := 0.15739741)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n := quotient_enclosure b.neitherLeft b.neitherMen (l := 0.110371372) (u := 0.110371413)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w := quotient_enclosure b.bothLeft b.bothWomen (l := 0.096736299) (u := 0.096736329)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := quotient_enclosure b.heirLeft b.heirWomen (l := 0.174127436) (u := 0.174127474)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pw := quotient_enclosure b.bothLeft b.pool (l := 0.37759410) (u := 0.37759420)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pm := quotient_enclosure b.aceLeft b.pool (l := 0.56069081) (u := 0.56069091)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have qW : 0.38879705 ≤ meanW r ∧ meanW r ≤ 0.38879710 := by
    unfold meanW
    constructor <;> linarith only [pw.1, pw.2]
  have qM : 0.280345405 ≤ meanM r ∧ meanM r ≤ 0.280345455 := by
    unfold meanM
    constructor <;> linarith only [pm.1, pm.2]
  have da : 0.11120290 ≤ 0.5 - meanW r ∧ 0.5 - meanW r ≤ 0.11120295 := by
    constructor <;> linarith only [qW.1,qW.2]
  have dw : 1.019654545 ≤ 1.3 - meanM r ∧ 1.3 - meanM r ≤ 1.019654595 := by
    constructor <;> linarith only [qM.1,qM.2]
  have dh : 0.519654545 ≤ 0.8 - meanM r ∧ 0.8 - meanM r ≤ 0.519654595 := by
    constructor <;> linarith only [qM.1,qM.2]
  have ra := product_enclosure a da (by norm_num) (by norm_num)
  have rn := product_enclosure n qW (by norm_num) (by norm_num)
  have rw := product_enclosure w dw (by norm_num) (by norm_num)
  have rh := product_enclosure h dh (by norm_num) (by norm_num)
  refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  have ea : (update center) 0 = 0.5 - r.aceLeft / r.aceMen * (0.5 - meanW r) := by
    change 0.5 + r.aceLeft / r.aceMen * (meanW r - 0.5) = _
    ring
  have ew : (update center) 2 = 1.3 - r.bothLeft / r.bothWomen * (1.3 - meanM r) := by
    change 1.3 + r.bothLeft / r.bothWomen * (meanM r - 1.3) = _
    ring
  have eh : (update center) 3 = 0.8 - r.heirLeft / r.heirWomen * (0.8 - meanM r) := by
    change 0.8 + r.heirLeft / r.heirWomen * (meanM r - 0.8) = _
    ring
  fin_cases i
  · change -(0.0000001 : ℝ) ≤ (update center) 0 - 0.4824969491 ∧
        (update center) 0 - 0.4824969491 ≤ 0.0000001
    rw [ea]
    constructor <;> linarith only [ra.1,ra.2]
  · change -(0.0000001 : ℝ) ≤ r.neitherLeft / r.neitherMen * meanW r - 0.0429120686 ∧
        r.neitherLeft / r.neitherMen * meanW r - 0.0429120686 ≤ 0.0000001
    constructor <;> linarith only [rn.1,rn.2]
  · change -(0.0000001 : ℝ) ≤ (update center) 2 - 1.2013623691 ∧
        (update center) 2 - 1.2013623691 ≤ 0.0000001
    rw [ew]
    constructor <;> linarith only [rw.1,rw.2]
  · change -(0.0000001 : ℝ) ≤ (update center) 3 - 0.7095138744 ∧
        (update center) 3 - 0.7095138744 ≤ 0.0000001
    rw [eh]
    constructor <;> linarith only [rh.1,rh.2]



private theorem region_ratios {z : Coordinates} (hz : z ∈ region) :
    let r := remaining z
    (0 ≤ r.aceLeft / r.aceMen ∧ r.aceLeft / r.aceMen ≤ 0.2) ∧
    (0 ≤ r.neitherLeft / r.neitherMen ∧ r.neitherLeft / r.neitherMen ≤ 0.2) ∧
    (0 ≤ r.bothLeft / r.bothWomen ∧ r.bothLeft / r.bothWomen ≤ 0.1) ∧
    (0 ≤ r.heirLeft / r.heirWomen ∧ r.heirLeft / r.heirWomen ≤ 0.2) ∧
    (0.37 ≤ r.bothLeft / r.pool ∧ r.bothLeft / r.pool ≤ 0.39) ∧
    (0.55 ≤ r.aceLeft / r.pool ∧ r.aceLeft / r.pool ≤ 0.58) := by
  have b := remaining_region hz
  exact ⟨quotient_enclosure b.aceLeft b.aceMen (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      quotient_enclosure b.neitherLeft b.neitherMen (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      quotient_enclosure b.bothLeft b.bothWomen (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      quotient_enclosure b.heirLeft b.heirWomen (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      quotient_enclosure b.bothLeft b.pool (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      quotient_enclosure b.aceLeft b.pool (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩

private theorem update_dist {z w : Coordinates} (hz : z ∈ region) (hw : w ∈ region) :
    dist (update z) (update w) ≤ 0.8 * dist z w := by
  let r := remaining z
  let s := remaining w
  let d := dist z w
  have hd : 0 ≤ dist z w := dist_nonneg
  have b := remaining_region hz
  have c := remaining_region hw
  have nearby := remaining_diff z w
  obtain ⟨za, zn, zb, zh, zwf, zwm⟩ := region_ratios hz
  obtain ⟨wa, wn, wb, wh, wwf, wwm⟩ := region_ratios hw
  have a : |r.aceLeft / r.aceMen - s.aceLeft / s.aceMen| ≤ 0.6 * d := by
    have h := difference_of_ratios nearby.aceLeft nearby.aceMen (B := 0.15) (R := 0.2)
      (by norm_num) (by linarith only [b.aceMen.1]) (by linarith only [c.aceMen.1])
      (by simpa only [abs_of_nonneg wa.1] using wa.2)
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h]
  have n : |r.neitherLeft / r.neitherMen - s.neitherLeft / s.neitherMen| ≤ 0.6 * d := by
    have h := difference_of_ratios nearby.neitherLeft nearby.neitherMen (B := 0.15) (R := 0.2)
      (by norm_num) (by linarith only [b.neitherMen.1]) (by linarith only [c.neitherMen.1])
      (by simpa only [abs_of_nonneg wn.1] using wn.2)
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h]
  have k : |r.bothLeft / r.bothWomen - s.bothLeft / s.bothWomen| ≤ 0.5 * d := by
    have h := difference_of_ratios nearby.bothLeft nearby.bothWomen (B := 0.17) (R := 0.1)
      (by norm_num) (by linarith only [b.bothWomen.1]) (by linarith only [c.bothWomen.1])
      (by simpa only [abs_of_nonneg wb.1] using wb.2)
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h, hd]
  have j : |r.heirLeft / r.heirWomen - s.heirLeft / s.heirWomen| ≤ 0.6 * d := by
    have h := difference_of_ratios nearby.heirLeft nearby.heirWomen (B := 0.15) (R := 0.2)
      (by norm_num) (by linarith only [b.heirWomen.1]) (by linarith only [c.heirWomen.1])
      (by simpa only [abs_of_nonneg wh.1] using wh.2)
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h]
  have wf : |meanW r - meanW s| ≤ 1.6 * d := by
    have h := difference_of_ratios nearby.bothLeft nearby.pool (B := 0.044) (R := 0.39)
      (by norm_num) (by linarith only [b.pool.1]) (by linarith only [c.pool.1])
      (by rw [abs_of_nonneg (show 0 ≤ _ from (by norm_num : (0 : ℝ) ≤ 0.37).trans wwf.1)];
          exact wwf.2)
    unfold meanW
    rw [show 0.2 + 0.5 * (r.bothLeft / r.pool) - (0.2 + 0.5 * (s.bothLeft / s.pool)) =
      0.5 * (r.bothLeft / r.pool - s.bothLeft / s.pool) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5)]
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h, hd]
  have wm : |meanM r - meanM s| ≤ 1.6 * d := by
    have h := difference_of_ratios nearby.aceLeft nearby.pool (B := 0.044) (R := 0.58)
      (by norm_num) (by linarith only [b.pool.1]) (by linarith only [c.pool.1])
      (by rw [abs_of_nonneg (show 0 ≤ _ from (by norm_num : (0 : ℝ) ≤ 0.55).trans wwm.1)];
          exact wwm.2)
    unfold meanM
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5)]
    dsimp only [r, s, d] at h ⊢
    ring_nf at h ⊢
    linarith only [h, hd]
  have wfa : |meanW r - 0.5| ≤ 0.12 := by
    rw [abs_le]
    unfold meanW
    constructor <;> linarith only [zwf.1, zwf.2]
  have wfn : |meanW r| ≤ 0.4 := by
    rw [abs_le]
    unfold meanW
    constructor <;> linarith only [zwf.1, zwf.2]
  have wmb : |meanM r - 1.3| ≤ 1.03 := by
    rw [abs_le]
    unfold meanM
    constructor <;> linarith only [zwm.1, zwm.2]
  have wmh : |meanM r - 0.8| ≤ 0.53 := by
    rw [abs_le]
    unfold meanM
    constructor <;> linarith only [zwm.1, zwm.2]
  have hd' : 0 ≤ d := hd
  have shift (x y c : ℝ) : x - c - (y - c) = x - y := by ring
  refine (dist_pi_le_iff (mul_nonneg (by norm_num) hd)).2 fun i => ?_
  rw [Real.dist_eq]
  fin_cases i
  · change |0.5 + r.aceLeft / r.aceMen * (meanW r - 0.5) -
        (0.5 + s.aceLeft / s.aceMen * (meanW s - 0.5))| ≤ 0.8 * d
    rw [add_sub_add_left_eq_sub]
    have h := difference_of_products (A := 0.2) (B := 0.12) a
      (show |meanW r - 0.5 - (meanW s - 0.5)| ≤ _ by simpa only [shift] using wf)
      (by rw [abs_of_nonneg (show 0 ≤ s.aceLeft / s.aceMen from wa.1)]; exact wa.2) wfa
    linarith only [h, hd']
  · change |r.neitherLeft / r.neitherMen * meanW r -
        s.neitherLeft / s.neitherMen * meanW s| ≤ 0.8 * d
    have h := difference_of_products (A := 0.2) (B := 0.4) n wf
      (by rw [abs_of_nonneg (show 0 ≤ s.neitherLeft / s.neitherMen from wn.1)]; exact wn.2) wfn
    linarith only [h, hd']
  · change |1.3 + r.bothLeft / r.bothWomen * (meanM r - 1.3) -
        (1.3 + s.bothLeft / s.bothWomen * (meanM s - 1.3))| ≤ 0.8 * d
    rw [add_sub_add_left_eq_sub]
    have h := difference_of_products (A := 0.1) (B := 1.03) k
      (show |meanM r - 1.3 - (meanM s - 1.3)| ≤ _ by simpa only [shift] using wm)
      (by rw [abs_of_nonneg (show 0 ≤ s.bothLeft / s.bothWomen from wb.1)]; exact wb.2) wmb
    linarith only [h, hd']
  · change |0.8 + r.heirLeft / r.heirWomen * (meanM r - 0.8) -
        (0.8 + s.heirLeft / s.heirWomen * (meanM s - 0.8))| ≤ 0.8 * d
    rw [add_sub_add_left_eq_sub]
    have h := difference_of_products (A := 0.2) (B := 0.53) j
      (show |meanM r - 0.8 - (meanM s - 0.8)| ≤ _ by simpa only [shift] using wm)
      (by rw [abs_of_nonneg (show 0 ≤ s.heirLeft / s.heirWomen from wh.1)]; exact wh.2) wmh
    linarith only [h, hd']

private theorem update_maps : MapsTo update region region := by
  intro z hz
  apply Metric.mem_closedBall.mpr
  have ht := dist_triangle (update z) (update center) center
  linarith only [ht, update_dist hz center_mem, Metric.mem_closedBall.mp hz, center_residual]

private theorem local_fixed_point : ∃! z : Coordinates, z ∈ region ∧ update z = z := by
  let K : ℝ≥0 := 0.8
  have hK : ContractingWith K (update_maps.restrict update region region) := by
    refine ⟨by norm_num [K], LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    exact update_dist z.2 w.2
  obtain ⟨z, hz, hfix, _, _⟩ := hK.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    update_maps center_mem (edist_ne_top _ _)
  refine ⟨z, ⟨hz, hfix⟩, fun w ⟨hw, hwfix⟩ => ?_⟩
  have h := update_dist hz hw
  rw [hfix, hwfix] at h
  exact (dist_eq_zero.mp (by linarith [dist_nonneg (x := z) (y := w)])).symm


private noncomputable abbrev men (z : Coordinates) := genderRemainingMen shares normalTail husbandValue wifeValue
  (expectations z)

private noncomputable abbrev women (z : Coordinates) := genderRemainingWomen shares normalTail husbandValue wifeValue
  (expectations z)

private theorem singles_eq {z : Coordinates} (hz : z ∈ region) :
    let r := remaining z
    men z ace = r.aceMen ∧ men z neither = r.neitherMen ∧
    women z both = r.bothWomen ∧ women z heir = r.heirWomen ∧
    men z ace - women z ace = r.aceLeft ∧ men z neither - women z neither = r.neitherLeft ∧
    women z both - men z both = r.bothLeft ∧ women z heir - men z heir = r.heirLeft := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [men, women, genderRemainingMen, genderRemainingWomen, Fintype.sum_prod_type,
      Fintype.sum_bool, first_eq hz, cutoff, shares, remaining] <;> ring

private theorem left_men_if {z : Coordinates} (hz : z ∈ region) (i : Kind) :
    genderLeftMen (men z) (women z) i =
      if i = ace then (remaining z).aceLeft
      else if i = neither then (remaining z).neitherLeft else 0 := by
  obtain ⟨_, _, _, _, ha, hn, hb, hh⟩ := singles_eq hz
  have b := remaining_region hz
  have hA : women z ace ≤ men z ace := by linarith only [ha, b.aceLeft.1]
  have hN : women z neither ≤ men z neither := by linarith only [hn, b.neitherLeft.1]
  have hB : men z both ≤ women z both := by linarith only [hb, b.bothLeft.1]
  have hH : men z heir ≤ women z heir := by linarith only [hh, b.heirLeft.1]
  rcases i with ⟨e, o⟩
  cases e <;> cases o <;>
    norm_num [genderLeftMen, genderOwnMass, min_eq_left hB, min_eq_left hH,
      min_eq_right hA, min_eq_right hN, ha, hn]

private theorem left_women_if {z : Coordinates} (hz : z ∈ region) (i : Kind) :
    genderLeftWomen (men z) (women z) i =
      if i = both then (remaining z).bothLeft
      else if i = heir then (remaining z).heirLeft else 0 := by
  obtain ⟨_, _, _, _, ha, hn, hb, hh⟩ := singles_eq hz
  have b := remaining_region hz
  have hA : women z ace ≤ men z ace := by linarith only [ha, b.aceLeft.1]
  have hN : women z neither ≤ men z neither := by linarith only [hn, b.neitherLeft.1]
  have hB : men z both ≤ women z both := by linarith only [hb, b.bothLeft.1]
  have hH : men z heir ≤ women z heir := by linarith only [hh, b.heirLeft.1]
  rcases i with ⟨e, o⟩
  cases e <;> cases o <;>
    norm_num [genderLeftWomen, genderOwnMass, min_eq_left hB, min_eq_left hH,
      min_eq_right hA, min_eq_right hN, hb, hh]

private theorem pool_eq {z : Coordinates} (hz : z ∈ region) :
    genderPoolMass (men z) (women z) = (remaining z).pool := by
  rw [(pool_sum z).1]
  simp [genderPoolMass, left_men_if hz, Fintype.sum_prod_type]

private theorem means_eq {z : Coordinates} (hz : z ∈ region) :
    genderMeanWomen (men z) (women z) wifeValue = meanW (remaining z) ∧
    genderMeanMen (men z) (women z) husbandValue = meanM (remaining z) := by
  have h := (pool_sum z).2
  have hn : (remaining z).pool ≠ 0 := by linarith only [(remaining_region hz).pool.1]
  constructor
  · simp [genderMeanWomen, meanW, pool_eq hz, left_women_if hz, Fintype.sum_prod_type,
      wifeValue, value]
    field_simp
    linarith only [h]
  · simp [genderMeanMen, meanM, pool_eq hz, left_men_if hz, Fintype.sum_prod_type,
      husbandValue, value]
    ring

private theorem expected_men_rewrite (m f v : Kind → ℝ) (i : Kind) (hm : m i ≠ 0) :
    genderExpectedMen m f v i =
      v i + genderLeftMen m f i / m i * (genderMeanWomen m f v - v i) := by
  simp only [genderExpectedMen, genderOwnChanceMen, hm, ite_false, genderLeftMen]
  rw [sub_div, div_self hm]
  ring

private theorem expected_women_rewrite (m f v : Kind → ℝ) (i : Kind) (hf : f i ≠ 0) :
    genderExpectedWomen m f v i =
      v i + genderLeftWomen m f i / f i * (genderMeanMen m f v - v i) := by
  simp only [genderExpectedWomen, genderOwnChanceWomen, hf, ite_false, genderLeftWomen]
  rw [sub_div, div_self hf]
  ring

private theorem update_eq {z : Coordinates} (hz : z ∈ region) :
    genderExpectationUpdate shares normalTail husbandValue wifeValue (expectations z) =
      expectations (update z) := by
  have hS (t : ℝ) : normalTail t < 1 := by
    linarith only [normalTail_neg t, normalTail_pos (-t)]
  obtain ⟨hm, hf⟩ := gender_remaining_pos
    (p := shares) (vM := husbandValue) (vF := wifeValue) (E := expectations z)
    (fun _ => by norm_num [shares]) (by norm_num [shares, Fintype.sum_prod_type, Fintype.sum_bool]) hS
  obtain ⟨ha, hn, hb, hh, _, _, _, _⟩ := singles_eq hz
  obtain ⟨hw, hv⟩ := means_eq hz
  change GenderExpectations.mk (genderExpectedMen (men z) (women z) wifeValue)
      (genderExpectedWomen (men z) (women z) husbandValue) = _
  unfold expectations
  rw [GenderExpectations.mk.injEq]
  constructor
  · funext i
    rw [expected_men_rewrite _ _ _ _ (hm i).ne', hw, left_men_if hz]
    rcases i with ⟨e, o⟩
    cases e <;> cases o <;> simp only [ha, hn] <;>
      norm_num [wifeValue, value, update, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · funext i
    rw [expected_women_rewrite _ _ _ _ (hf i).ne', hv, left_women_if hz]
    rcases i with ⟨e, o⟩
    cases e <;> cases o <;> simp only [hb, hh] <;>
      norm_num [husbandValue, value, update, Matrix.cons_val_zero, Matrix.cons_val_succ]

/-- There is exactly one equilibrium of the stated form in the certified local region. -/
theorem existsUnique_equilibrium_in_region :
    ∃! z : Coordinates, z ∈ region ∧
      GenderEquilibrium shares normalTail husbandValue wifeValue (expectations z) := by
  obtain ⟨z, ⟨hz, hfix⟩, hu⟩ := local_fixed_point
  refine ⟨z, ⟨hz, ?_⟩, fun w ⟨hw, hwe⟩ => hu w ⟨hw, ?_⟩⟩
  · unfold GenderEquilibrium
    rw [update_eq hz, hfix]
  · unfold GenderEquilibrium at hwe
    rw [update_eq hw] at hwe
    funext i
    fin_cases i
    · exact congrArg (fun e : GenderExpectations => e.men ace) hwe
    · exact congrArg (fun e : GenderExpectations => e.men neither) hwe
    · exact congrArg (fun e : GenderExpectations => e.women both) hwe
    · exact congrArg (fun e : GenderExpectations => e.women heir) hwe


private noncomputable def first (E : GenderExpectations) :=
  genderFirstRoundMass shares normalTail husbandValue wifeValue E

private noncomputable def second (E : GenderExpectations) :=
  genderSecondRoundMass shares normalTail husbandValue wifeValue E

private noncomputable def final (E : GenderExpectations) :=
  genderFinalMass shares normalTail husbandValue wifeValue E

private theorem second_cells {z : Coordinates} (hz : z ∈ region) :
    second (expectations z) heir ace = 0 ∧
    second (expectations z) ace heir =
      (remaining z).aceLeft * (remaining z).heirLeft / (remaining z).pool := by
  constructor <;> simp [second, genderSecondRoundMass, genderSecondMass, genderRandomMass,
    left_men_if hz, left_women_if hz, pool_eq hz]

/-- After all feasible own-type matches, the residual men are Aces and Neithers,
and the residual women are Boths and Heirs. -/
structure ResidualTypes (E : GenderExpectations) : Prop where
  men : ∀ i, 0 < genderLeftMen
    (genderRemainingMen shares normalTail husbandValue wifeValue E)
    (genderRemainingWomen shares normalTail husbandValue wifeValue E) i ↔ i = ace ∨ i = neither
  women : ∀ i, 0 < genderLeftWomen
    (genderRemainingMen shares normalTail husbandValue wifeValue E)
    (genderRemainingWomen shares normalTail husbandValue wifeValue E) i ↔ i = both ∨ i = heir

private theorem residual_types_in_region {z : Coordinates} (hz : z ∈ region) :
    ResidualTypes (expectations z) := by
  have hr := remaining_region hz
  have ha : 0 < (remaining z).aceLeft := by linarith only [hr.aceLeft.1]
  have hn : 0 < (remaining z).neitherLeft := by linarith only [hr.neitherLeft.1]
  have hb : 0 < (remaining z).bothLeft := by linarith only [hr.bothLeft.1]
  have hh : 0 < (remaining z).heirLeft := by linarith only [hr.heirLeft.1]
  constructor
  · intro i
    rw [left_men_if hz]
    rcases i with ⟨e,o⟩
    cases e <;> cases o <;> simp [ha, hn]
  · intro i
    rw [left_women_if hz]
    rcases i with ⟨e,o⟩
    cases e <;> cases o <;> simp [hb, hh]

/-- Rounding intervals for the equal-share example. Couple shares and the share of
people in the residual pool are expressed as percentages. -/
structure ReportNumbers (E : GenderExpectations) : Prop where
  heirAceCutoff : genderEndogenousCutoff husbandValue wifeValue E heir ace = -0.30
  aceHeirCutoff : genderEndogenousCutoff husbandValue wifeValue E ace heir ∈ Ioo 0.275 0.285
  heirAceFirst : 100 * genderFirstRoundMass shares normalTail husbandValue wifeValue E heir ace ∈
    Ioo 3.855 3.865
  aceHeirFirst : 100 * genderFirstRoundMass shares normalTail husbandValue wifeValue E ace heir ∈
    Ioo 2.425 2.435
  heirAceSecond : genderSecondRoundMass shares normalTail husbandValue wifeValue E heir ace = 0
  aceHeirSecond : 100 * genderSecondRoundMass shares normalTail husbandValue wifeValue E ace heir ∈
    Ioo 1.555 1.565
  heirAceFinal : 100 * genderFinalMass shares normalTail husbandValue wifeValue E heir ace ∈
    Ioo 3.855 3.865
  aceHeirFinal : 100 * genderFinalMass shares normalTail husbandValue wifeValue E ace heir ∈
    Ioo 3.985 3.995
  residualTypes : ResidualTypes E
  residualPool : 100 * genderPoolMass (genderRemainingMen shares normalTail husbandValue wifeValue E)
    (genderRemainingWomen shares normalTail husbandValue wifeValue E) ∈ Ioo 4.45 4.55

private theorem report_in_region {z : Coordinates} (hz : z ∈ region) :
    ReportNumbers (expectations z) := by
  let E := expectations z
  let r := remaining z
  have hz0 := coordinate_bounds hz 0
  norm_num [center, Matrix.cons_val_zero] at hz0
  have tHA : genderEndogenousCutoff husbandValue wifeValue E heir ace = -0.30 := by
    rw [cutoff_eq hz]
    norm_num [cutoff]
  have tAH : genderEndogenousCutoff husbandValue wifeValue E ace heir ∈ Ioo 0.275 0.285 := by
    rw [cutoff_eq hz]
    change 0.275 < z 0 - 0.2 ∧ z 0 - 0.2 < 0.285
    constructor <;> linarith only [hz0.1, hz0.2]
  have ha := cell_interval (q := 0.3) (l := 0.02388053610) (u := 0.02388053613)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb := cell_interval (q := 0.2824969491) (l := 0.02429882766) (u := 0.02429882769)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at ha hb
  have hHA : (0.03861946 : ℝ) ≤ first E heir ace ∧ first E heir ace ≤ 0.03861947 := by
    rw [first, first_eq hz, cutoff, cell, show (-0.3 : ℝ) = -(0.3 : ℝ) by norm_num,
      normalTail_neg]
    unfold cell at ha
    constructor <;> linarith only [ha.1, ha.2]
  have hAH : (0.02429880 : ℝ) ≤ first E ace heir ∧ first E ace heir ≤ 0.02429886 := by
    rw [first, first_eq hz, cutoff]
    have h : |z 0 - 0.2 - 0.2824969491| ≤ 0.000001 := by
      rw [abs_le]
      constructor <;> linarith only [hz0.1, hz0.2]
    have hd := abs_le.mp (cell_lipschitz h)
    constructor <;> linarith only [hd.1, hd.2, hb.1, hb.2]
  obtain ⟨sHA, sAH⟩ := second_cells hz
  have b := remaining_region hz
  have ratio := quotient_enclosure b.aceLeft b.pool (l := 0.56068) (u := 0.56070)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have prod := product_enclosure ratio b.heirLeft (by norm_num) (by norm_num)
  have secondAH : (0.0156431 : ℝ) ≤ second E ace heir ∧ second E ace heir ≤ 0.0156439 := by
    rw [sAH, mul_comm, mul_div_assoc]
    constructor <;> linarith only [prod.1, prod.2]
  have fHA : final E heir ace = first E heir ace := by
    change first E heir ace + second E heir ace = _
    rw [sHA, add_zero]
  have fAH : final E ace heir = first E ace heir + second E ace heir := rfl
  refine ⟨tHA, tAH, ?_, ?_, sHA, ?_, ?_, ?_, residual_types_in_region hz, ?_⟩
  · change 3.855 < 100 * first E heir ace ∧ 100 * first E heir ace < 3.865
    constructor <;> linarith only [hHA.1, hHA.2]
  · change 2.425 < 100 * first E ace heir ∧ 100 * first E ace heir < 2.435
    constructor <;> linarith only [hAH.1, hAH.2]
  · change 1.555 < 100 * second E ace heir ∧ 100 * second E ace heir < 1.565
    constructor <;> linarith only [secondAH.1, secondAH.2]
  · change 3.855 < 100 * final E heir ace ∧ 100 * final E heir ace < 3.865
    rw [fHA]
    constructor <;> linarith only [hHA.1, hHA.2]
  · change 3.985 < 100 * final E ace heir ∧ 100 * final E ace heir < 3.995
    rw [fAH]
    constructor <;> linarith only [hAH.1, hAH.2, secondAH.1, secondAH.2]
  · change 4.45 < 100 * genderPoolMass (men z) (women z) ∧
        100 * genderPoolMass (men z) (women z) < 4.55
    rw [pool_eq hz]
    constructor <;> linarith only [b.pool.1, b.pool.2]

/-- Appendix B.6 has a standard normal equilibrium with the reported thresholds,
first-round shares, residual contribution, and final shares. -/
theorem equal_shares_equilibrium :
    ∃ E, GenderEquilibrium shares normalTail husbandValue wifeValue E ∧ ReportNumbers E := by
  obtain ⟨z, ⟨hz, he⟩, _⟩ := existsUnique_equilibrium_in_region
  exact ⟨expectations z, he, report_in_region hz⟩

/-- The equilibrium reverses the directional frequencies of the two exchange pairings. -/
theorem equal_shares_reversal :
    ∃ E, GenderEquilibrium shares normalTail husbandValue wifeValue E ∧
      genderEndogenousCutoff husbandValue wifeValue E heir ace <
        genderEndogenousCutoff husbandValue wifeValue E ace heir ∧
      genderFirstRoundMass shares normalTail husbandValue wifeValue E ace heir <
        genderFirstRoundMass shares normalTail husbandValue wifeValue E heir ace ∧
      genderFinalMass shares normalTail husbandValue wifeValue E heir ace <
        genderFinalMass shares normalTail husbandValue wifeValue E ace heir := by
  obtain ⟨E, hE, r⟩ := equal_shares_equilibrium
  exact ⟨E, hE,
    by linarith only [r.heirAceCutoff, r.aceHeirCutoff.1],
    by linarith only [r.aceHeirFirst.2, r.heirAceFirst.1],
    by linarith only [r.heirAceFinal.2, r.aceHeirFinal.1]⟩

end MatchingDoors.GenderExample
