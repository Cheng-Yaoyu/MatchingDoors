module

public import MatchingDoors.Market
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Second-round matching with a residual pool (Appendix B.6) -/

@[expose] public section

namespace MatchingDoors

/-- The largest possible mass of own-type couples of type `i`. -/
def genderOwnMass (m f : Kind → ℝ) (i : Kind) : ℝ := min (m i) (f i)

def genderLeftMen (m f : Kind → ℝ) (i : Kind) : ℝ := m i - genderOwnMass m f i

def genderLeftWomen (m f : Kind → ℝ) (i : Kind) : ℝ := f i - genderOwnMass m f i

/-- Each sex has this mass in the residual pool when the singles have equal total masses. -/
def genderPoolMass (m f : Kind → ℝ) : ℝ := ∑ i, genderLeftMen m f i

/-- Independent random matching in the residual pool. Division by zero gives zero mass
when the pool is empty. The row is the husband's type and the column the wife's type. -/
noncomputable def genderRandomMass (m f : Kind → ℝ) (i j : Kind) : ℝ :=
  genderLeftMen m f i * genderLeftWomen m f j / genderPoolMass m f

noncomputable def genderSecondMass (m f : Kind → ℝ) (i j : Kind) : ℝ :=
  (if i = j then genderOwnMass m f i else 0) + genderRandomMass m f i j

theorem gender_own_nonneg {m f : Kind → ℝ} (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (i : Kind) : 0 ≤ genderOwnMass m f i := le_min (hm i) (hf i)

theorem gender_left_men_nonneg (m f : Kind → ℝ) (i : Kind) :
    0 ≤ genderLeftMen m f i := sub_nonneg.mpr (min_le_left _ _)

theorem gender_left_women_nonneg (m f : Kind → ℝ) (i : Kind) :
    0 ≤ genderLeftWomen m f i := sub_nonneg.mpr (min_le_right _ _)

theorem gender_pool_nonneg (m f : Kind → ℝ) : 0 ≤ genderPoolMass m f :=
  Finset.sum_nonneg fun i _ => gender_left_men_nonneg m f i

theorem gender_pool_balance {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) :
    ∑ i, genderLeftWomen m f i = genderPoolMass m f := by
  simp only [genderPoolMass, genderLeftWomen, genderLeftMen, Finset.sum_sub_distrib, hbal]

/-- The mass of people in the random pool counts both sexes. -/
theorem gender_pool_people {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) :
    ∑ i, (genderLeftMen m f i + genderLeftWomen m f i) = 2 * genderPoolMass m f := by
  rw [Finset.sum_add_distrib, gender_pool_balance hbal, ← genderPoolMass, two_mul]

theorem gender_left_men_eq_zero {m f : Kind → ℝ} (h0 : genderPoolMass m f = 0) (i : Kind) :
    genderLeftMen m f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => gender_left_men_nonneg m f j).mp h0 i
    (Finset.mem_univ i)

theorem gender_left_women_eq_zero {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i)
    (h0 : genderPoolMass m f = 0) (i : Kind) : genderLeftWomen m f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => gender_left_women_nonneg m f j).mp
    ((gender_pool_balance hbal).trans h0) i (Finset.mem_univ i)

theorem gender_random_nonneg (m f : Kind → ℝ) (i j : Kind) : 0 ≤ genderRandomMass m f i j :=
  div_nonneg (mul_nonneg (gender_left_men_nonneg m f i) (gender_left_women_nonneg m f j))
    (gender_pool_nonneg m f)

theorem gender_second_nonneg {m f : Kind → ℝ} (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (i j : Kind) : 0 ≤ genderSecondMass m f i j := by
  apply add_nonneg _ (gender_random_nonneg m f i j)
  split
  · exact gender_own_nonneg hm hf i
  · exact le_rfl

theorem gender_random_eq_zero {m f : Kind → ℝ} (h0 : genderPoolMass m f = 0) (i j : Kind) :
    genderRandomMass m f i j = 0 := by simp [genderRandomMass, h0]

/-- A type cannot have members of both sexes left over after own-type matching. -/
theorem gender_random_diagonal (m f : Kind → ℝ) (i : Kind) : genderRandomMass m f i i = 0 := by
  rcases le_total (m i) (f i) with h | h
  · simp [genderRandomMass, genderLeftMen, genderOwnMass, min_eq_left h]
  · simp [genderRandomMass, genderLeftWomen, genderOwnMass, min_eq_right h]

theorem gender_second_diagonal (m f : Kind → ℝ) (i : Kind) :
    genderSecondMass m f i i = genderOwnMass m f i := by
  simp [genderSecondMass, gender_random_diagonal]

theorem gender_random_row {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) (i : Kind) :
    ∑ j, genderRandomMass m f i j = genderLeftMen m f i := by
  simp only [genderRandomMass, ← Finset.sum_div, ← Finset.mul_sum, gender_pool_balance hbal]
  by_cases h0 : genderPoolMass m f = 0
  · simp [h0, gender_left_men_eq_zero h0 i]
  · exact mul_div_cancel_right₀ _ h0

theorem gender_random_column {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) (j : Kind) :
    ∑ i, genderRandomMass m f i j = genderLeftWomen m f j := by
  simp only [genderRandomMass, ← Finset.sum_div, ← Finset.sum_mul]
  change genderPoolMass m f * genderLeftWomen m f j / genderPoolMass m f = genderLeftWomen m f j
  by_cases h0 : genderPoolMass m f = 0
  · simp [h0, gender_left_women_eq_zero hbal h0 j]
  · rw [mul_comm]
    exact mul_div_cancel_right₀ _ h0

/-- The second round uses every remaining man, including when the random pool is empty. -/
theorem gender_second_row {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) (i : Kind) :
    ∑ j, genderSecondMass m f i j = m i := by
  simp [genderSecondMass, Finset.sum_add_distrib, gender_random_row hbal, genderLeftMen]

/-- The second round uses every remaining woman. -/
theorem gender_second_column {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) (j : Kind) :
    ∑ i, genderSecondMass m f i j = f j := by
  simp [genderSecondMass, Finset.sum_add_distrib, gender_random_column hbal, genderLeftWomen]

theorem gender_random_total {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) :
    ∑ i, ∑ j, genderRandomMass m f i j = genderPoolMass m f := by
  simp only [gender_random_row hbal, genderPoolMass]

theorem gender_second_total {m f : Kind → ℝ} (hbal : ∑ i, m i = ∑ i, f i) :
    ∑ i, ∑ j, genderSecondMass m f i j = ∑ i, m i := by
  simp only [gender_second_row hbal]

/-- An absent type may use the own-type value as its continuation value. Its probability
has no effect on the allocation. -/
noncomputable def genderOwnChanceMen (m f : Kind → ℝ) (i : Kind) : ℝ :=
  if m i = 0 then 1 else genderOwnMass m f i / m i

noncomputable def genderOwnChanceWomen (m f : Kind → ℝ) (i : Kind) : ℝ :=
  if f i = 0 then 1 else genderOwnMass m f i / f i

/-- Pool means default to zero in the empty-pool case, in which no one draws from the pool. -/
noncomputable def genderMeanWomen (m f vF : Kind → ℝ) : ℝ :=
  (∑ j, genderLeftWomen m f j * vF j) / genderPoolMass m f

noncomputable def genderMeanMen (m f vM : Kind → ℝ) : ℝ :=
  (∑ i, genderLeftMen m f i * vM i) / genderPoolMass m f

noncomputable def genderExpectedMen (m f vF : Kind → ℝ) (i : Kind) : ℝ :=
  genderOwnChanceMen m f i * vF i + (1 - genderOwnChanceMen m f i) * genderMeanWomen m f vF

noncomputable def genderExpectedWomen (m f vM : Kind → ℝ) (i : Kind) : ℝ :=
  genderOwnChanceWomen m f i * vM i + (1 - genderOwnChanceWomen m f i) * genderMeanMen m f vM

@[simp] theorem gender_expected_men_of_zero {m f vF : Kind → ℝ} {i : Kind} (h : m i = 0) :
    genderExpectedMen m f vF i = vF i := by simp [genderExpectedMen, genderOwnChanceMen, h]

@[simp] theorem gender_expected_women_of_zero {m f vM : Kind → ℝ} {i : Kind} (h : f i = 0) :
    genderExpectedWomen m f vM i = vM i := by simp [genderExpectedWomen, genderOwnChanceWomen, h]

theorem gender_expected_men_of_no_left {m f v : Kind → ℝ} {i : Kind}
    (h : genderLeftMen m f i = 0) : genderExpectedMen m f v i = v i := by
  have hown : genderOwnMass m f i = m i := (sub_eq_zero.mp h).symm
  by_cases hm : m i = 0
  · exact gender_expected_men_of_zero hm
  · simp [genderExpectedMen, genderOwnChanceMen, hown, hm]

theorem gender_expected_women_of_no_left {m f v : Kind → ℝ} {i : Kind}
    (h : genderLeftWomen m f i = 0) : genderExpectedWomen m f v i = v i := by
  have hown : genderOwnMass m f i = f i := (sub_eq_zero.mp h).symm
  by_cases hf : f i = 0
  · exact gender_expected_women_of_zero hf
  · simp [genderExpectedWomen, genderOwnChanceWomen, hown, hf]

private theorem own_chance_mem (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (if x = 0 then 1 else min x y / x) ∈ Set.Icc 0 1 := by
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg (le_min hx hy) hx,
      (div_le_one (lt_of_le_of_ne hx (Ne.symm h))).mpr (min_le_left _ _)⟩

theorem gender_own_chance_men_mem {m f : Kind → ℝ} (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (i : Kind) : genderOwnChanceMen m f i ∈ Set.Icc 0 1 := own_chance_mem _ _ (hm i) (hf i)

theorem gender_own_chance_women_mem {m f : Kind → ℝ} (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (i : Kind) : genderOwnChanceWomen m f i ∈ Set.Icc 0 1 := by
  simpa only [genderOwnChanceWomen, genderOwnMass, min_comm (m i) (f i)] using
    own_chance_mem _ _ (hf i) (hm i)

private theorem mass_mul_own_chance (x y : ℝ) (hy : 0 ≤ y) :
    x * (if x = 0 then 1 else min x y / x) = min x y := by
  by_cases h : x = 0
  · simp [h, min_eq_left hy]
  · rw [ite_eq_right h, ← mul_div_assoc, mul_comm x, mul_div_cancel_right₀ _ h]

private theorem weighted_random_sum (v left : Kind → ℝ) (x d : ℝ) :
    ∑ j, (x * left j / d) * v j = x * ((∑ j, left j * v j) / d) := by
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The male continuation formula equals the value of the actual second-round matches
weighted by their masses. This form also covers a type with no singles. -/
theorem gender_expected_men_weighted {m f : Kind → ℝ} (hf : ∀ i, 0 ≤ f i)
    (vF : Kind → ℝ) (i : Kind) :
    m i * genderExpectedMen m f vF i = ∑ j, genderSecondMass m f i j * vF j := by
  have hown : m i * genderOwnChanceMen m f i = genderOwnMass m f i :=
    mass_mul_own_chance _ _ (hf i)
  simp only [genderSecondMass, add_mul, Finset.sum_add_distrib, genderRandomMass]
  rw [weighted_random_sum]
  have hd : ∑ j, (if i = j then genderOwnMass m f i else 0) * vF j =
      genderOwnMass m f i * vF i := by simp
  rw [hd]
  simp only [genderExpectedMen, mul_add, ← mul_assoc, hown, mul_sub, mul_one, genderLeftMen,
    genderMeanWomen]

/-- The female continuation formula has the same interpretation by columns. -/
theorem gender_expected_women_weighted {m f : Kind → ℝ} (hm : ∀ i, 0 ≤ m i)
    (vM : Kind → ℝ) (j : Kind) :
    f j * genderExpectedWomen m f vM j = ∑ i, genderSecondMass m f i j * vM i := by
  have hown : f j * genderOwnChanceWomen m f j = genderOwnMass m f j := by
    simpa only [genderOwnChanceWomen, genderOwnMass, min_comm (m j) (f j)] using
      mass_mul_own_chance _ _ (hm j)
  simp only [genderSecondMass, add_mul, Finset.sum_add_distrib, genderRandomMass,
    mul_comm (genderLeftMen m f _) (genderLeftWomen m f j)]
  rw [weighted_random_sum]
  have hd : ∑ i, (if i = j then genderOwnMass m f i else 0) * vM i =
      genderOwnMass m f j * vM j := by simp
  rw [hd]
  simp only [genderExpectedWomen, mul_add, ← mul_assoc, hown, mul_sub, mul_one, genderLeftWomen,
    genderMeanMen]

private theorem weighted_value_mem {w v : Kind → ℝ} {x E l u : ℝ} (hx : 0 < x)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = x) (hE : x * E = ∑ i, w i * v i)
    (hv : ∀ i, v i ∈ Set.Icc l u) : E ∈ Set.Icc l u := by
  constructor
  · apply (mul_le_mul_iff_right₀ hx).mp
    rw [hE, ← hs, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).1 (hw i)
  · apply (mul_le_mul_iff_right₀ hx).mp
    rw [hE, ← hs, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hw i)

theorem gender_expected_men_mem {m f vF : Kind → ℝ} {l u : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i) (hbal : ∑ i, m i = ∑ i, f i)
    (hv : ∀ i, vF i ∈ Set.Icc l u) (i : Kind) : genderExpectedMen m f vF i ∈ Set.Icc l u := by
  rcases (hm i).eq_or_lt with h | h
  · simpa only [gender_expected_men_of_zero h.symm] using hv i
  · exact weighted_value_mem h (gender_second_nonneg hm hf i) (gender_second_row hbal i)
      (gender_expected_men_weighted hf vF i) hv

theorem gender_expected_women_mem {m f vM : Kind → ℝ} {l u : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i) (hbal : ∑ i, m i = ∑ i, f i)
    (hv : ∀ i, vM i ∈ Set.Icc l u) (j : Kind) : genderExpectedWomen m f vM j ∈ Set.Icc l u := by
  rcases (hf j).eq_or_lt with h | h
  · simpa only [gender_expected_women_of_zero h.symm] using hv j
  · exact weighted_value_mem h (fun i => gender_second_nonneg hm hf i j)
      (gender_second_column hbal j) (gender_expected_women_weighted hm vM j) hv

private theorem weighted_value_gt_of_zero_weight {w v : Kind → ℝ} {i k : Kind}
    {x E c : ℝ} (hx : 0 < x) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = x)
    (hE : x * E = ∑ j, w j * v j) (hwi : 0 < w i) (hwk : w k = 0)
    (hv : ∀ j, j ≠ k → c ≤ v j) (hstrict : c < v i) : c < E := by
  apply (mul_lt_mul_iff_right₀ hx).mp
  rw [hE, ← hs, Finset.sum_mul]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = k
    · simp [hj, hwk]
    · exact mul_le_mul_of_nonneg_left (hv j hj) (hw j)
  · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hstrict hwi⟩

/-- A strict own-type bound extends to the male expectation if it holds weakly for
every other type except one absent from the women's pool. -/
theorem gender_expected_men_gt_of_left_women_eq_zero {m f v : Kind → ℝ}
    {i k : Kind} {c : ℝ} (hm : ∀ j, 0 ≤ m j) (hf : ∀ j, 0 ≤ f j)
    (hbal : ∑ j, m j = ∑ j, f j) (hmi : 0 < m i) (hfi : 0 < f i) (hik : i ≠ k)
    (hzero : genderLeftWomen m f k = 0) (hv : ∀ j, j ≠ k → c ≤ v j)
    (hstrict : c < v i) : c < genderExpectedMen m f v i := by
  have hdiag : 0 < genderSecondMass m f i i := by
    rw [gender_second_diagonal, genderOwnMass]
    exact lt_min hmi hfi
  have hoff : genderSecondMass m f i k = 0 := by
    simp [genderSecondMass, hik, genderRandomMass, hzero]
  exact weighted_value_gt_of_zero_weight hmi (gender_second_nonneg hm hf i)
    (gender_second_row hbal i) (gender_expected_men_weighted hf v i) hdiag hoff hv hstrict

/-- A strict own-type bound extends to the female expectation if it holds weakly for
every other type except one absent from the men's pool. -/
theorem gender_expected_women_gt_of_left_men_eq_zero {m f v : Kind → ℝ}
    {i k : Kind} {c : ℝ} (hm : ∀ j, 0 ≤ m j) (hf : ∀ j, 0 ≤ f j)
    (hbal : ∑ j, m j = ∑ j, f j) (hmi : 0 < m i) (hfi : 0 < f i) (hik : i ≠ k)
    (hzero : genderLeftMen m f k = 0) (hv : ∀ j, j ≠ k → c ≤ v j)
    (hstrict : c < v i) : c < genderExpectedWomen m f v i := by
  have hdiag : 0 < genderSecondMass m f i i := by
    rw [gender_second_diagonal, genderOwnMass]
    exact lt_min hmi hfi
  have hoff : genderSecondMass m f k i = 0 := by
    simp [genderSecondMass, Ne.symm hik, genderRandomMass, hzero]
  exact weighted_value_gt_of_zero_weight hfi (fun j => gender_second_nonneg hm hf j i)
    (gender_second_column hbal i) (gender_expected_women_weighted hm v i) hdiag hoff hv hstrict

end MatchingDoors
