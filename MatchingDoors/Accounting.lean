module

public import MatchingDoors.Market
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Probability accounting from the ordered marriage table -/

@[expose] public section

namespace MatchingDoors

abbrev both : Kind := (true, true)
abbrev ace : Kind := (true, false)
abbrev heir : Kind := (false, true)
abbrev neither : Kind := (false, false)

/-- Random meetings cannot use more than the mass of any type. -/
theorem remaining_nonneg {p v : Kind → ℝ} {S : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ j, p j = 1) (hS : ∀ t, S t ≤ 1) (i : Kind) :
    0 ≤ p i - ∑ j, firstMass p v S i j := by
  have hle : ∑ j, firstMass p v S i j ≤ ∑ j, p i * p j := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_of_le_one_right (mul_nonneg (hp i) (hp j)) (hS _)
  rw [← Finset.mul_sum, hsum, mul_one] at hle
  exact sub_nonneg.mpr hle

def mixedShare (attr : Kind → Bool) (p v : Kind → ℝ) (S : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, if attr i = attr j then 0 else finalMass p v S i j

private theorem expand_types (g : Kind → ℝ) :
    ∑ i, g i = g both + g ace + g heir + g neither := by
  simp [Fintype.sum_prod_type, both, ace, heir, neither]
  ring

/-- Formula (5) by enumerating all sixteen cells, including the second-round diagonal. -/
theorem mixed_origin (p : Kind → ℝ) (S : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedShare Prod.snd p (value a b) S =
      mixed (p both * p ace + p heir * p neither) (p both * p neither) (p ace * p heir) S b a b := by
  have hn : |-a-b| = a+b := by rw [show -a-b = -(a+b) by ring, abs_neg, abs_of_nonneg (add_nonneg ha hb)]
  simp only [mixedShare, expand_types]
  simp [both, ace, heir, neither, mixed, finalMass, firstMass, value,
    abs_sub_comm b a, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
  ring_nf
  rw [hn]
  ring

theorem mixed_education (p : Kind → ℝ) (S : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedShare Prod.fst p (value a b) S =
      mixed (p both * p heir + p ace * p neither) (p both * p neither) (p ace * p heir) S a a b := by
  have hn : |-a-b| = a+b := by rw [show -a-b = -(a+b) by ring, abs_neg, abs_of_nonneg (add_nonneg ha hb)]
  simp only [mixedShare, expand_types]
  simp [both, ace, heir, neither, mixed, finalMass, firstMass, value,
    abs_sub_comm b a, abs_of_nonneg ha, abs_of_nonneg (add_nonneg ha hb)]
  ring_nf
  rw [hn]
  ring

theorem exchange_eq_cells (p : Kind → ℝ) (S : ℝ → ℝ) (a b : ℝ) :
    finalMass p (value a b) S ace heir + finalMass p (value a b) S heir ace =
      exchange (p ace * p heir) S a b := by
  rw [final_off_diagonal _ _ _ (by decide : ace ≠ heir)]
  change 2 * p ace * p heir * S |(a+0)-(0+b)| = 2 * (p ace * p heir) * S |a-b|
  simp only [add_zero, zero_add]
  ring

end MatchingDoors
