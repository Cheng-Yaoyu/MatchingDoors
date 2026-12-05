module

public import MatchingDoors.Game
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Marriage masses and sorting in the four-type market -/

@[expose] public section

namespace MatchingDoors

/-- Education first, family origin second. -/
abbrev Kind := Bool × Bool

/-- Household contribution of an individual. -/
def value (a b : ℝ) (i : Kind) : ℝ :=
  (if i.1 then a else 0) + (if i.2 then b else 0)

/-- First-round joint mass with the sexes in the specified order. -/
def firstMass (p v : Kind → ℝ) (S : ℝ → ℝ) (i j : Kind) : ℝ :=
  p i * p j * S |v i - v j|

theorem firstMass_comm (p v : Kind → ℝ) (S : ℝ → ℝ) (i j : Kind) :
    firstMass p v S i j = firstMass p v S j i := by
  simp [firstMass, abs_sub_comm (v i) (v j), mul_comm (p i) (p j)]

/-- Mass of singles of a given type on either side after the first round. -/
theorem remaining_balance (p v : Kind → ℝ) (S : ℝ → ℝ) (i : Kind) :
    p i - ∑ j, firstMass p v S i j = p i - ∑ j, firstMass p v S j i := by
  congr 1
  exact Finset.sum_congr rfl fun j _ => firstMass_comm p v S i j

/-- Second-round matches fill the diagonal of the joint table. -/
def finalMass (p v : Kind → ℝ) (S : ℝ → ℝ) (i j : Kind) : ℝ :=
  firstMass p v S i j + if i = j then p i - ∑ k, firstMass p v S i k else 0

theorem final_row (p v : Kind → ℝ) (S : ℝ → ℝ) (i : Kind) :
    ∑ j, finalMass p v S i j = p i := by
  simp [finalMass, Finset.sum_add_distrib]

theorem final_total (p v : Kind → ℝ) (S : ℝ → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, ∑ j, finalMass p v S i j = 1 := by simpa only [final_row] using hp

theorem final_off_diagonal (p v : Kind → ℝ) (S : ℝ → ℝ) {i j : Kind} (h : i ≠ j) :
    finalMass p v S i j + finalMass p v S j i = 2 * p i * p j * S |v i - v j| := by
  simp only [finalMass, ite_eq_right h, ite_eq_right (Ne.symm h), add_zero,
    firstMass_comm p v S j i]
  unfold firstMass
  ring

/-- Mixed-background and mixed-education shares are represented by the same function:
the first term groups pairs with a common, fixed or varying gap. -/
def mixed (k d x : ℝ) (S : ℝ → ℝ) (t a b : ℝ) : ℝ :=
  2 * (k * S t + d * S (a + b) + x * S |a - b|)

def exchange (x : ℝ) (S : ℝ → ℝ) (a b : ℝ) : ℝ := 2 * x * S |a - b|

noncomputable def ratio (S : ℝ → ℝ) (a b : ℝ) : ℝ := S |a - b| / S (a + b)

theorem ratio_comm (S : ℝ → ℝ) (a b : ℝ) : ratio S a b = ratio S b a := by
  simp [ratio, abs_sub_comm a b, add_comm a b]

/-- The survival function need only be strictly decreasing at the admissible gaps. -/
theorem exchange_lt_of_gap_lt {S : ℝ → ℝ} {D : Set ℝ} (hS : StrictAntiOn S D)
    {x a c b : ℝ} (hx : 0 < x) (ha : |a-b| ∈ D) (hc : |c-b| ∈ D)
    (h : |a - b| < |c - b|) : exchange x S c b < exchange x S a b := by
  exact mul_lt_mul_of_pos_left (hS ha hc h) (by positivity)

theorem exchange_peak {S : ℝ → ℝ} {D : Set ℝ} (hS : StrictAntiOn S D)
    {x a b : ℝ} (hx : 0 < x) (h0 : 0 ∈ D) (ha : |a-b| ∈ D) (hn : a ≠ b) :
    exchange x S a b < exchange x S b b := by
  apply exchange_lt_of_gap_lt hS hx _ ha
  · simpa using abs_pos.mpr (sub_ne_zero.mpr hn)
  · simpa using h0

theorem exchange_symmetric (S : ℝ → ℝ) (x b d : ℝ) :
    exchange x S (b+d) b = exchange x S (b-d) b := by simp [exchange]

theorem exchange_above {S : ℝ → ℝ} {D : Set ℝ} (hS : StrictAntiOn S D)
    {x a c b : ℝ} (hx : 0 < x) (hb : b ≤ a) (h : a < c)
    (ha : |a-b| ∈ D) (hc : |c-b| ∈ D) : exchange x S c b < exchange x S a b := by
  apply exchange_lt_of_gap_lt hS hx ha hc
  rw [abs_of_nonneg (by linarith : 0 ≤ a-b), abs_of_nonneg (by linarith : 0 ≤ c-b)]
  linarith

theorem exchange_below {S : ℝ → ℝ} {D : Set ℝ} (hS : StrictAntiOn S D)
    {x a c b : ℝ} (hx : 0 < x) (hb : c ≤ b) (h : a < c)
    (ha : |a-b| ∈ D) (hc : |c-b| ∈ D) : exchange x S a b < exchange x S c b := by
  apply exchange_lt_of_gap_lt hS hx hc ha
  rw [abs_of_nonpos (by linarith : c-b ≤ 0), abs_of_nonpos (by linarith : a-b ≤ 0)]
  linarith

/-- SZX's test 3 after inserting the four symmetric reference cells. -/
theorem normalized_odds (x d ref ref₀ sx sd : ℝ) (hx : x ≠ 0) (hd : d ≠ 0)
    (hr : ref ≠ 0) (hr₀ : ref₀ ≠ 0) (hs : sd ≠ 0) :
    (((x * sx / (d * sd)) / (ref / ref)) / ((x / d) / (ref₀ / ref₀))) = sx / sd := by
  field_simp

theorem education_correlation {lam m : ℝ} (hl : 0 < lam) (hu : lam < 1) :
    (lam - m / 2 - lam ^ 2) / (lam * (1 - lam)) = 1 - m / (2 * lam * (1-lam)) := by
  have hn : 1 - lam ≠ 0 := by linarith
  field_simp [hl.ne', hn]
  ring

end MatchingDoors
