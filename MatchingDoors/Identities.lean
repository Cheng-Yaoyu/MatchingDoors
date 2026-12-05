module

public import MatchingDoors.Equilibrium
public import Mathlib.Analysis.Real.Sqrt

/-! # The observed matching table, exchange odds, and education correlation -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

theorem finalMass_comm (p v : Kind → ℝ) (S : ℝ → ℝ) (i j : Kind) :
    finalMass p v S i j = finalMass p v S j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [finalMass, h, Ne.symm h, firstMass_comm p v S i j]

theorem final_column (p v : Kind → ℝ) (S : ℝ → ℝ) (j : Kind) :
    ∑ i, finalMass p v S i j = p j := by
  simpa only [finalMass_comm p v S _ j] using final_row p v S j

/-- The share of an unordered pair of distinct types divided by its random-meeting share.
Both type shares are read from the row marginals of the final table. -/
noncomputable def observedPairRate (M : Kind → Kind → ℝ) (i j : Kind) : ℝ :=
  (M i j + M j i) / (2 * (∑ k, M i k) * ∑ k, M j k)

theorem observedPairRate_finalMass {p : Kind → ℝ} (v : Kind → ℝ) (S : ℝ → ℝ)
    {i j : Kind} (hij : i ≠ j) (hi : 0 < p i) (hj : 0 < p j) :
    observedPairRate (finalMass p v S) i j = S |v i - v j| := by
  rw [observedPairRate, final_off_diagonal p v S hij, final_row, final_row]
  field_simp [hi.ne', hj.ne']

/-- In the linear benchmark the two observed Both-pair rates identify the side of the
exchange peak, including equality at the crossing. -/
theorem observedPairRate_identifies_prices {p : Kind → ℝ} {a b : ℝ} {S : ℝ → ℝ} {D : Set ℝ}
    (hp : ∀ i, 0 < p i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : StrictAntiOn S D) (haD : a ∈ D) (hbD : b ∈ D) :
    let R := observedPairRate (finalMass p (value a b) S) both
    (R heir < R ace ↔ b < a) ∧ (R heir = R ace ↔ a = b) ∧ (R ace < R heir ↔ a < b) := by
  dsimp only
  rw [observedPairRate_finalMass _ _ (by decide : both ≠ heir) (hp _) (hp _),
    observedPairRate_finalMass _ _ (by decide : both ≠ ace) (hp _) (hp _)]
  simpa [value, both, ace, heir, abs_of_nonneg ha, abs_of_nonneg hb] using
    And.intro (hS.lt_iff_gt haD hbD) ⟨hS.injOn.eq_iff haD hbD, hS.lt_iff_gt hbD haD⟩

theorem finalMass_nonneg {p v : Kind → ℝ} {S : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ j, p j = 1) (hS : ∀ t, S t ≤ 1)
    (hgap : ∀ i j, 0 ≤ S |v i - v j|) (i j : Kind) :
    0 ≤ finalMass p v S i j := by
  apply add_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hgap i j))
  split
  · exact remaining_nonneg hp hsum hS i
  · exact le_rfl

theorem tail_mem_unitInterval {f : ℝ → ℝ} (hf : Integrable f)
    (hn : ∀ x, 0 ≤ f x) (hm : ∫ x, f x = 1) (t : ℝ) :
    tail f t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => hn _), ?_⟩
  rw [← hm]
  exact setIntegral_le_integral hf (Filter.Eventually.of_forall hn)

theorem value_gap_mem_support {a b amax : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmax : a ≤ amax) (i j : Kind) :
    |value a b i - value a b j| ∈ Icc 0 (amax + b) := by
  have hv (k : Kind) : 0 ≤ value a b k ∧ value a b k ≤ a + b := by
    rcases k with ⟨(_|_), (_|_)⟩ <;> simp [value] <;> (try constructor) <;> linarith
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [(hv i).1, (hv i).2, (hv j).1, (hv j).2]

/-- The support assumption gives positive acceptance for every admissible meeting. -/
theorem tail_positive_at_value_gap {f : ℝ → ℝ} (hf : Integrable f)
    {a b amax : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hmax : a ≤ amax)
    (hpos : ∀ t ∈ Ioo 0 (amax + b), 0 < f t)
    (hend : 0 < tail f (amax + b)) (i j : Kind) :
    0 < tail f |value a b i - value a b j| :=
  hend.trans_le ((tail_strictAntiOn hf hpos).antitoneOn
    (value_gap_mem_support ha hb hmax i j) ⟨by linarith, le_rfl⟩
    (value_gap_mem_support ha hb hmax i j).2)

/-- A normalized density and normalized type shares induce a probability mass table. -/
theorem final_tail_distribution {p v : Kind → ℝ} {f : ℝ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hf : Integrable f)
    (hn : ∀ x, 0 ≤ f x) (hm : ∫ x, f x = 1) :
    (∀ i j, 0 ≤ finalMass p v (tail f) i j) ∧ ∑ i, ∑ j, finalMass p v (tail f) i j = 1 := by
  exact ⟨finalMass_nonneg hp hsum (fun t => (tail_mem_unitInterval hf hn hm t).2)
    (fun i j => (tail_mem_unitInterval hf hn hm |v i - v j|).1), final_total p v (tail f) hsum⟩

/-- The report's rows and columns classify the first spouse relative to the second. -/
inductive Relative where
  | lower | equal | higher
  deriving DecidableEq

instance : Fintype Relative where
  elems := {.lower, .equal, .higher}
  complete x := by cases x <;> simp

def relative : Bool → Bool → Relative
  | false, true => .lower
  | true, false => .higher
  | _, _ => .equal

def Relative.reverse : Relative → Relative
  | .lower => .higher
  | .equal => .equal
  | .higher => .lower

theorem relative_reverse (x y : Bool) : relative y x = (relative x y).reverse := by
  cases x <;> cases y <;> rfl

/-- A cell of the 3-by-3 table sums all ordered type cells in the two categories. -/
def relativeMass (p v : Kind → ℝ) (S : ℝ → ℝ) (e o : Relative) : ℝ :=
  ∑ i, ∑ j, if relative i.1 j.1 = e ∧ relative i.2 j.2 = o then finalMass p v S i j else 0

theorem relativeMass_reverse (p v : Kind → ℝ) (S : ℝ → ℝ) (e o : Relative) :
    relativeMass p v S e o = relativeMass p v S e.reverse o.reverse := by
  unfold relativeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h (r s : Relative) : r.reverse = s.reverse ↔ r = s := by
    cases r <;> cases s <;> decide
  rw [relative_reverse j.1 i.1, relative_reverse j.2 i.2]
  simp only [h, finalMass_comm p v S j i]

theorem relativeMass_nonneg {p v : Kind → ℝ} {S : ℝ → ℝ}
    (h : ∀ i j, 0 ≤ finalMass p v S i j) (e o : Relative) :
    0 ≤ relativeMass p v S e o := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact h i j
  · exact le_rfl

theorem relativeMass_total (p v : Kind → ℝ) (S : ℝ → ℝ) (hp : ∑ i, p i = 1) :
    ∑ e, ∑ o, relativeMass p v S e o = 1 := by
  unfold relativeMass
  rw [show (∑ e : Relative, ∑ o : Relative, ∑ i : Kind, ∑ j : Kind,
      if relative i.1 j.1 = e ∧ relative i.2 j.2 = o then finalMass p v S i j else 0) =
      ∑ i : Kind, ∑ j : Kind, ∑ e : Relative, ∑ o : Relative,
      if relative i.1 j.1 = e ∧ relative i.2 j.2 = o then finalMass p v S i j else 0 by
    simp_rw [Finset.sum_comm (α := Kind) (γ := Relative)]]
  calc
    _ = ∑ i : Kind, ∑ j : Kind, finalMass p v S i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [ite_and, Finset.sum_ite_eq]
    _ = 1 := final_total p v S hp

private theorem sum_kinds (g : Kind → ℝ) :
    ∑ i, g i = g both + g ace + g heir + g neither := by
  simp [Fintype.sum_prod_type, both, ace, heir, neither]
  ring

private theorem relativeMass_exchange (p v : Kind → ℝ) (S : ℝ → ℝ) :
    relativeMass p v S .higher .lower = finalMass p v S ace heir := by
  simp only [relativeMass, sum_kinds]
  simp [relative]

private theorem relativeMass_doublyAdvantaged (p v : Kind → ℝ) (S : ℝ → ℝ) :
    relativeMass p v S .lower .lower = finalMass p v S neither both := by
  simp only [relativeMass, sum_kinds]
  simp [relative]

private theorem relativeMass_higherEqual (p v : Kind → ℝ) (S : ℝ → ℝ) :
    relativeMass p v S .higher .equal = finalMass p v S both heir + finalMass p v S ace neither := by
  simp only [relativeMass, sum_kinds]
  simp [relative]

def exchangeShare (p v : Kind → ℝ) (S : ℝ → ℝ) : ℝ :=
  finalMass p v S ace heir + finalMass p v S heir ace

def doublyAdvantagedShare (p v : Kind → ℝ) (S : ℝ → ℝ) : ℝ :=
  finalMass p v S both neither + finalMass p v S neither both

/-- The ordered exchange and doubly advantaged cells each carry half their couple share. -/
theorem exchangeShare_eq_relativeMass (p v : Kind → ℝ) (S : ℝ → ℝ) :
    exchangeShare p v S = 2 * relativeMass p v S .higher .lower := by
  rw [exchangeShare, relativeMass_exchange, finalMass_comm p v S heir ace]
  ring

theorem doublyAdvantagedShare_eq_relativeMass (p v : Kind → ℝ) (S : ℝ → ℝ) :
    doublyAdvantagedShare p v S = 2 * relativeMass p v S .lower .lower := by
  rw [doublyAdvantagedShare, relativeMass_doublyAdvantaged, finalMass_comm p v S both neither]
  ring

theorem exchangeShare_formula (p : Kind → ℝ) (S : ℝ → ℝ) (a b : ℝ) :
    exchangeShare p (value a b) S = 2 * (p ace * p heir) * S |a - b| :=
  exchange_eq_cells p S a b

theorem doublyAdvantagedShare_formula (p : Kind → ℝ) (S : ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    doublyAdvantagedShare p (value a b) S = 2 * (p both * p neither) * S (a + b) := by
  rw [doublyAdvantagedShare, final_off_diagonal _ _ _ (by decide : both ≠ neither)]
  simp [value, abs_of_nonneg (add_nonneg ha hb), mul_assoc]

theorem relativeMass_reference (p : Kind → ℝ) (S : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    relativeMass p (value a b) S .higher .equal =
      (p both * p heir + p ace * p neither) * S a := by
  rw [relativeMass_higherEqual]
  simp [finalMass, firstMass, value, abs_of_nonneg ha]
  ring

/-- SZX equation 2a, with the first spouse as husband. -/
noncomputable def szxOdds (p v : Kind → ℝ) (S : ℝ → ℝ) : ℝ :=
  (relativeMass p v S .higher .lower / relativeMass p v S .lower .lower) /
    (relativeMass p v S .higher .equal / relativeMass p v S .lower .equal)

theorem szxOdds_eq_coupleShares (p v : Kind → ℝ) (S : ℝ → ℝ)
    (href : relativeMass p v S .higher .equal ≠ 0) :
    szxOdds p v S = exchangeShare p v S / doublyAdvantagedShare p v S := by
  have h := relativeMass_reverse p v S .higher .equal
  change relativeMass p v S .higher .equal = relativeMass p v S .lower .equal at h
  rw [szxOdds, ← h, div_self href, div_one, exchangeShare_eq_relativeMass,
    doublyAdvantagedShare_eq_relativeMass, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- With acceptance one, the second-stage correction is zero and each joint mass is a product. -/
theorem random_finalMass (p v : Kind → ℝ) (hp : ∑ i, p i = 1) (i j : Kind) :
    finalMass p v (fun _ => 1) i j = p i * p j := by
  simp [finalMass, firstMass, ← Finset.mul_sum, hp]

theorem szxOdds_random {p : Kind → ℝ} {a b : ℝ} (hp : ∀ i, 0 < p i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    szxOdds p (value a b) (fun _ => 1) = (p ace * p heir) / (p both * p neither) := by
  have href : relativeMass p (value a b) (fun _ => 1) .higher .equal ≠ 0 := by
    rw [relativeMass_reference _ _ ha, mul_one]
    exact (add_pos (mul_pos (hp both) (hp heir)) (mul_pos (hp ace) (hp neither))).ne'
  rw [szxOdds_eq_coupleShares _ _ _ href, exchangeShare_formula,
    doublyAdvantagedShare_formula _ _ ha hb, mul_one, mul_one,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- SZX test 3 compares the observed odds with the odds in the random matching table. -/
theorem szx_test_three {p : Kind → ℝ} {S : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ i, 0 < p i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hSa : 0 < S a) (hSab : 0 < S (a + b)) :
    szxOdds p (value a b) S / szxOdds p (value a b) (fun _ => 1) = ratio S a b := by
  have hprod := add_pos (mul_pos (hp both) (hp heir)) (mul_pos (hp ace) (hp neither))
  have hobs : relativeMass p (value a b) S .higher .equal ≠ 0 := by
    rw [relativeMass_reference _ _ ha]
    exact (mul_pos hprod hSa).ne'
  rw [szxOdds_eq_coupleShares _ _ _ hobs, szxOdds_random hp ha hb, exchangeShare_formula,
    doublyAdvantagedShare_formula _ _ ha hb, ratio]
  field_simp [(hp both).ne', (hp neither).ne', (hp ace).ne', (hp heir).ne', hSab.ne']

theorem szx_test_three_tail {p : Kind → ℝ} {f : ℝ → ℝ} (hp : ∀ i, 0 < p i)
    (hf : Integrable f) {a b amax : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hmax : a ≤ amax)
    (hpos : ∀ t ∈ Ioo 0 (amax + b), 0 < f t) (hend : 0 < tail f (amax + b)) :
    szxOdds p (value a b) (tail f) / szxOdds p (value a b) (fun _ => 1) = ratio (tail f) a b := by
  have h := tail_positive_at_value_gap hf ha hb hmax hpos hend
  apply szx_test_three hp ha hb
  · simpa [value, abs_of_nonneg ha] using h ace neither
  · simpa [value, abs_of_nonneg (add_nonneg ha hb)] using h both neither

/-- The education table keeps the order of spouses and sums over both origins. -/
def educationMass (p v : Kind → ℝ) (S : ℝ → ℝ) (x y : Bool) : ℝ :=
  ∑ o : Bool, ∑ u : Bool, finalMass p v S (x, o) (y, u)

def degreeShare (p : Kind → ℝ) : ℝ := p both + p ace

theorem educationMass_nonneg {p v : Kind → ℝ} {S : ℝ → ℝ}
    (h : ∀ i j, 0 ≤ finalMass p v S i j) (x y : Bool) :
    0 ≤ educationMass p v S x y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h (x, i) (y, j)

theorem educationMass_comm (p v : Kind → ℝ) (S : ℝ → ℝ) (x y : Bool) :
    educationMass p v S x y = educationMass p v S y x := by
  unfold educationMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => finalMass_comm p v S (x, j) (y, i)

theorem educationMass_row (p v : Kind → ℝ) (S : ℝ → ℝ) (x : Bool) :
    ∑ y, educationMass p v S x y = ∑ o : Bool, p (x, o) := by
  unfold educationMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simpa only [Fintype.sum_prod_type] using final_row p v S (x, o)

theorem educationMass_true_row (p v : Kind → ℝ) (S : ℝ → ℝ) :
    educationMass p v S true true + educationMass p v S true false = degreeShare p := by
  simpa [degreeShare, add_comm] using educationMass_row p v S true

theorem educationMass_total (p v : Kind → ℝ) (S : ℝ → ℝ) (hp : ∑ i, p i = 1) :
    ∑ x, ∑ y, educationMass p v S x y = 1 := by
  simpa only [educationMass_row, ← Fintype.sum_prod_type] using hp

theorem mixedShare_education_eq (p v : Kind → ℝ) (S : ℝ → ℝ) :
    mixedShare Prod.fst p v S = educationMass p v S true false +
      educationMass p v S false true := by
  simp [mixedShare, sum_kinds, educationMass, add_assoc, add_left_comm, add_comm]

theorem educationMass_both_degree (p v : Kind → ℝ) (S : ℝ → ℝ) :
    educationMass p v S true true = degreeShare p - mixedShare Prod.fst p v S / 2 := by
  rw [mixedShare_education_eq, educationMass_comm p v S false true]
  linarith [educationMass_true_row p v S]

/-- Values of the Bernoulli variable indicating that a spouse holds a degree. -/
def degreeIndicator (x : Bool) : ℝ := if x then 1 else 0

/-- Expectation under the joint education distribution. -/
def educationExpectation (p v : Kind → ℝ) (S : ℝ → ℝ) (g : Bool → Bool → ℝ) : ℝ :=
  ∑ x, ∑ y, educationMass p v S x y * g x y

theorem educationExpectation_left (p v : Kind → ℝ) (S : ℝ → ℝ) :
    educationExpectation p v S (fun x _ => degreeIndicator x) = degreeShare p := by
  simpa [educationExpectation, degreeIndicator, add_comm] using educationMass_true_row p v S

theorem educationExpectation_right (p v : Kind → ℝ) (S : ℝ → ℝ) :
    educationExpectation p v S (fun _ y => degreeIndicator y) = degreeShare p := by
  simpa [educationExpectation, degreeIndicator, educationMass_comm p v S false true,
    add_comm] using educationMass_true_row p v S

noncomputable def educationPearson (p v : Kind → ℝ) (S : ℝ → ℝ) : ℝ :=
  let ex := educationExpectation p v S (fun x _ => degreeIndicator x)
  let ey := educationExpectation p v S (fun _ y => degreeIndicator y)
  educationExpectation p v S (fun x y => (degreeIndicator x - ex) * (degreeIndicator y - ey)) /
    (Real.sqrt (educationExpectation p v S (fun x _ => (degreeIndicator x - ex)^2)) *
      Real.sqrt (educationExpectation p v S (fun _ y => (degreeIndicator y - ey)^2)))

private theorem education_centered_moments (p v : Kind → ℝ) (S : ℝ → ℝ)
    (hp : ∑ i, p i = 1) :
    let lam := degreeShare p
    educationExpectation p v S (fun x _ => (degreeIndicator x - lam)^2) = lam * (1 - lam) ∧
    educationExpectation p v S (fun _ y => (degreeIndicator y - lam)^2) = lam * (1 - lam) ∧
    educationExpectation p v S (fun x y => (degreeIndicator x - lam) * (degreeIndicator y - lam)) =
      educationMass p v S true true - lam^2 := by
  dsimp only
  have ht := educationMass_total p v S hp
  simp only [Fintype.sum_bool, educationMass_comm p v S false true] at ht
  have hrow := educationMass_true_row p v S
  constructor
  · simp only [educationExpectation, Fintype.sum_bool, degreeIndicator, Bool.false_eq_true,
      ↓reduceIte, educationMass_comm p v S false true]
    linear_combination (degreeShare p)^2 * ht + (1 - 2 * degreeShare p) * hrow
  · constructor
    · simp only [educationExpectation, Fintype.sum_bool, degreeIndicator, Bool.false_eq_true,
        ↓reduceIte, educationMass_comm p v S false true]
      linear_combination (degreeShare p)^2 * ht + (1 - 2 * degreeShare p) * hrow
    · simp only [educationExpectation, Fintype.sum_bool, degreeIndicator, Bool.false_eq_true,
        ↓reduceIte, educationMass_comm p v S false true]
      linear_combination (degreeShare p)^2 * ht - 2 * degreeShare p * hrow

/-- FGK's Pearson correlation computed from both Bernoulli marginals of the final table. -/
theorem educationPearson_eq (p v : Kind → ℝ) (S : ℝ → ℝ) (hp : ∑ i, p i = 1)
    (hl : 0 < degreeShare p) (hu : degreeShare p < 1) :
    educationPearson p v S = 1 - mixedShare Prod.fst p v S / (2 * degreeShare p * (1 - degreeShare p)) := by
  obtain ⟨hleft, hright, hcov⟩ := education_centered_moments p v S hp
  have hv : 0 ≤ degreeShare p * (1 - degreeShare p) :=
    mul_nonneg hl.le (sub_nonneg.mpr hu.le)
  unfold educationPearson
  rw [educationExpectation_left, educationExpectation_right]
  dsimp only
  rw [hleft, hright, hcov, ← pow_two, Real.sq_sqrt hv, educationMass_both_degree]
  exact education_correlation hl hu

end MatchingDoors
