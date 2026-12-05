module

public import MatchingDoors.Model
public import MatchingDoors.Illustrations

/-! # Matching tables under general utility -/

open MeasureTheory Set ProbabilityTheory

@[expose] public section

namespace MatchingDoors

def utilityFirstMass (p income : Kind → ℝ) (u S : ℝ → ℝ) (i j : Kind) : ℝ :=
  p i * p j * S (utilityCutoff u (income i) (income j))

theorem utilityFirstMass_comm (p income : Kind → ℝ) (u S : ℝ → ℝ) (i j : Kind) :
    utilityFirstMass p income u S i j = utilityFirstMass p income u S j i := by
  simp [utilityFirstMass, mul_comm (p i) (p j), utilityCutoff_comm u (income i) (income j)]

theorem utility_remaining_balance (p income : Kind → ℝ) (u S : ℝ → ℝ) (i : Kind) :
    p i - ∑ j, utilityFirstMass p income u S i j =
      p i - ∑ j, utilityFirstMass p income u S j i := by
  congr 1
  exact Finset.sum_congr rfl fun j _ => utilityFirstMass_comm p income u S i j

theorem utility_remaining_nonneg {p income : Kind → ℝ} {u S : ℝ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ≤ 1) (i : Kind) :
    0 ≤ p i - ∑ j, utilityFirstMass p income u S i j := by
  apply sub_nonneg.mpr
  have h : ∑ j, utilityFirstMass p income u S i j ≤ ∑ j, p i * p j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (mul_nonneg (hp i) (hp j)) (hS _)
  simpa only [← Finset.mul_sum, hsum, mul_one] using h

/-- The same-type continuation matches fill the diagonal. -/
def utilityFinalMass (p income : Kind → ℝ) (u S : ℝ → ℝ) (i j : Kind) : ℝ :=
  utilityFirstMass p income u S i j +
    if i = j then p i - ∑ k, utilityFirstMass p income u S i k else 0

theorem utilityFinalMass_comm (p income : Kind → ℝ) (u S : ℝ → ℝ) (i j : Kind) :
    utilityFinalMass p income u S i j = utilityFinalMass p income u S j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [utilityFinalMass, h, Ne.symm h, utilityFirstMass_comm p income u S i j]

theorem utility_final_row (p income : Kind → ℝ) (u S : ℝ → ℝ) (i : Kind) :
    ∑ j, utilityFinalMass p income u S i j = p i := by
  simp [utilityFinalMass, Finset.sum_add_distrib]

theorem utility_final_column (p income : Kind → ℝ) (u S : ℝ → ℝ) (j : Kind) :
    ∑ i, utilityFinalMass p income u S i j = p j := by
  simpa only [utilityFinalMass_comm p income u S _ j] using utility_final_row p income u S j

theorem utility_final_distribution {p income : Kind → ℝ} {u S : ℝ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ∈ Icc 0 1) :
    (∀ i j, 0 ≤ utilityFinalMass p income u S i j) ∧
      ∑ i, ∑ j, utilityFinalMass p income u S i j = 1 := by
  refine ⟨?_, by simpa only [utility_final_row] using hsum⟩
  intro i j
  apply add_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hS _).1)
  split
  · exact utility_remaining_nonneg hp hsum (fun t => (hS t).2) i
  · exact le_rfl

theorem utility_off_diagonal (p income : Kind → ℝ) (u S : ℝ → ℝ)
    {i j : Kind} (h : i ≠ j) :
    utilityFinalMass p income u S i j + utilityFinalMass p income u S j i =
      2 * p i * p j * S (utilityCutoff u (income i) (income j)) := by
  rw [utilityFinalMass_comm p income u S j i]
  simp only [utilityFinalMass, ite_eq_right h, add_zero, utilityFirstMass]
  ring

/-- Nonlinear marriage probabilities, with monotonicity only on positive incomes. -/
theorem utility_marriage_probability {P : Measure ℝ} {μ : ℝ} {f u : ℝ → ℝ}
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : MonotoneOn u (Ioi 0))
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) :
    P {q | u (2 * x) + μ ≤ u (x + y) + q ∧ u (2 * y) + μ ≤ u (x + y) + q} =
      ENNReal.ofReal (tail f (utilityCutoff u x y)) := by
  have hmax : max (u (2 * x)) (u (2 * y)) = u (2 * max x y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (hu (by simpa using hx) (by simpa using hy) (by linarith))]
    · rw [max_eq_left h, max_eq_left (hu (by simpa using hy) (by simpa using hx) (by linarith))]
  have he : {q | u (2 * x) + μ ≤ u (x + y) + q ∧ u (2 * y) + μ ≤ u (x + y) + q} =
      Ici (μ + utilityCutoff u x y) := by
    ext q
    change (u (2 * x) + μ ≤ u (x + y) + q ∧ u (2 * y) + μ ≤ u (x + y) + q) ↔
      μ + utilityCutoff u x y ≤ q
    have he' : u (2 * x) + μ ≤ u (x + y) + q ∧ u (2 * y) + μ ≤ u (x + y) + q ↔
        max (u (2 * x)) (u (2 * y)) ≤ u (x + y) + q - μ := by
      rw [max_le_iff]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [he', hmax, utilityCutoff]
    constructor <;> intro h <;> linarith
  rw [he, quality_tail_probability hd hf hn]

theorem utilityFirstMass_eq_marriage_probability {P : Measure ℝ} {μ : ℝ} {f u : ℝ → ℝ}
    {p income : Kind → ℝ} (hi : ∀ i, 0 < income i) (hu : MonotoneOn u (Ioi 0))
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (i j : Kind) :
    utilityFirstMass p income u (tail f) i j = p i * p j *
      (P {q | u (2 * income i) + μ ≤ u (income i + income j) + q ∧
        u (2 * income j) + μ ≤ u (income i + income j) + q}).toReal := by
  rw [utility_marriage_probability (hi i) (hi j) hu hd hf hn, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg (fun _ => hn _)

def utilityExchangeShare (p income : Kind → ℝ) (u S : ℝ → ℝ) : ℝ :=
  utilityFinalMass p income u S ace heir + utilityFinalMass p income u S heir ace

def utilityDoublyAdvantagedShare (p income : Kind → ℝ) (u S : ℝ → ℝ) : ℝ :=
  utilityFinalMass p income u S both neither + utilityFinalMass p income u S neither both

def utilityIncome (w a b : ℝ) (i : Kind) : ℝ := w + value a b i

theorem utilityExchangeShare_eq (p : Kind → ℝ) (u S : ℝ → ℝ) (w a b : ℝ) :
    utilityExchangeShare p (utilityIncome w a b) u S =
      2 * p ace * p heir * S (exchangeThreshold u w b a) := by
  rw [utilityExchangeShare, utility_off_diagonal _ _ _ _ (by decide : ace ≠ heir)]
  simp [utilityIncome, exchangeThreshold, value]

theorem utilityDoublyAdvantagedShare_eq (p : Kind → ℝ) (u S : ℝ → ℝ) (w a b : ℝ) :
    utilityDoublyAdvantagedShare p (utilityIncome w a b) u S =
      2 * p both * p neither * S (diagonalThreshold u w b a) := by
  rw [utilityDoublyAdvantagedShare, utility_off_diagonal _ _ _ _ (by decide : both ≠ neither)]
  simp [utilityIncome, diagonalThreshold, value, add_assoc]

/-- The observed unordered X/D odds divided by the random-matching X/D odds. -/
theorem utility_normalized_odds {p : Kind → ℝ} (hp : ∀ i, 0 < p i) {u S : ℝ → ℝ}
    {w a b : ℝ} (hS : S (diagonalThreshold u w b a) ≠ 0) :
    (utilityExchangeShare p (utilityIncome w a b) u S /
      utilityDoublyAdvantagedShare p (utilityIncome w a b) u S) /
    (utilityExchangeShare p (utilityIncome w a b) u (fun _ => 1) /
      utilityDoublyAdvantagedShare p (utilityIncome w a b) u (fun _ => 1)) =
      utilityRatio u S w a b := by
  rw [utilityExchangeShare_eq, utilityDoublyAdvantagedShare_eq, utilityExchangeShare_eq,
    utilityDoublyAdvantagedShare_eq, utilityRatio]
  field_simp [(hp ace).ne', (hp heir).ne', (hp both).ne', (hp neither).ne', hS]

def utilityBackgroundShare (p income : Kind → ℝ) (u S : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, if i.2 = j.2 then utilityFinalMass p income u S i j else 0

private theorem sum_kinds (g : Kind → ℝ) :
    ∑ i, g i = g both + g ace + g heir + g neither := by
  simp [Fintype.sum_prod_type, both, ace, heir, neither]
  ring

/-- The mixed-background share comprises the four unordered pairs with unlike origins. -/
theorem utilityBackgroundShare_eq (p income : Kind → ℝ) (u S : ℝ → ℝ)
    (hsum : ∑ i, p i = 1) :
    utilityBackgroundShare p income u S = 1 -
      (2 * p both * p ace * S (utilityCutoff u (income both) (income ace)) +
       2 * p heir * p neither * S (utilityCutoff u (income heir) (income neither)) +
       2 * p both * p neither * S (utilityCutoff u (income both) (income neither)) +
       2 * p ace * p heir * S (utilityCutoff u (income ace) (income heir))) := by
  have h : ∑ i, ∑ j, utilityFinalMass p income u S i j = 1 := by
    simpa only [utility_final_row] using hsum
  simp only [utilityBackgroundShare, sum_kinds] at ⊢ h
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at ⊢
  linarith only [h, utility_off_diagonal p income u S (by decide : both ≠ ace),
    utility_off_diagonal p income u S (by decide : heir ≠ neither),
    utility_off_diagonal p income u S (by decide : both ≠ neither),
    utility_off_diagonal p income u S (by decide : ace ≠ heir)]

/-- Every type has probability one quarter in the nonlinear illustrations. -/
noncomputable def illustrationTypeShare (_ : Kind) : ℝ := 1 / 4

theorem illustrationTypeShare_total : ∑ i, illustrationTypeShare i = 1 := by
  norm_num [sum_kinds, illustrationTypeShare]

theorem illustration_table_distribution (u : ℝ → ℝ) (a : ℝ) :
    let M := utilityFinalMass illustrationTypeShare (utilityIncome (1 / 10) a (1 / 2)) u normalTail
    (∀ i j, 0 ≤ M i j) ∧ ∑ i, ∑ j, M i j = 1 := by
  refine utility_final_distribution (fun _ => by norm_num [illustrationTypeShare])
    illustrationTypeShare_total ?_
  intro t
  refine ⟨(normalTail_pos t).le, ?_⟩
  have h : gaussianReal 0 1 (Ici t) ≤ gaussianReal 0 1 univ := measure_mono (subset_univ _)
  rw [normalTail_measure, measure_univ, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h

theorem illustrationRatio_eq_table (u : ℝ → ℝ) (w a : ℝ) :
    let income := utilityIncome w a (1 / 2)
    illustrationRatio u w a =
      (utilityExchangeShare illustrationTypeShare income u normalTail /
        utilityDoublyAdvantagedShare illustrationTypeShare income u normalTail) /
      (utilityExchangeShare illustrationTypeShare income u (fun _ => 1) /
        utilityDoublyAdvantagedShare illustrationTypeShare income u (fun _ => 1)) := by
  exact (utility_normalized_odds (fun _ => by norm_num [illustrationTypeShare])
    (normalTail_pos _).ne').symm

theorem illustrationX_eq_table (u : ℝ → ℝ) (a : ℝ) :
    illustrationX u a = 100 * utilityExchangeShare illustrationTypeShare
      (utilityIncome (1 / 10) a (1 / 2)) u normalTail := by
  rw [utilityExchangeShare_eq, illustrationX]
  unfold illustrationTypeShare
  ring

theorem illustrationBackground_eq_table (u : ℝ → ℝ) (a : ℝ) :
    illustrationBackground u a = 100 * utilityBackgroundShare illustrationTypeShare
      (utilityIncome (1 / 10) a (1 / 2)) u normalTail := by
  rw [utilityBackgroundShare_eq _ _ _ _ illustrationTypeShare_total, illustrationBackground]
  have hboth : utilityIncome (1 / 10) a (1 / 2) both = 3 / 5 + a := by
    simp [utilityIncome, value]
    ring
  have hace : utilityIncome (1 / 10) a (1 / 2) ace = 1 / 10 + a := by
    simp [utilityIncome, value]
  have hheir : utilityIncome (1 / 10) a (1 / 2) heir = 3 / 5 := by
    norm_num [utilityIncome, value]
  have hneither : utilityIncome (1 / 10) a (1 / 2) neither = 1 / 10 := by
    simp [utilityIncome, value]
  rw [hboth, hace, hheir, hneither]
  unfold illustrationTypeShare
  ring

end MatchingDoors
