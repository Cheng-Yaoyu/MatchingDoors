module

public import MatchingDoors.Game
public import Mathlib.Order.Interval.Set.Basic

/-! # Compensation in the linear benchmark (Appendix A) -/

@[expose] public section

open Set

namespace MatchingDoors

/-- A transfer `t` received by the first partner and paid by the second leaves the
sum of their gains from marrying unchanged. -/
theorem linear_transfer_gain_sum (v z q μ t : ℝ) :
    (v + z + q + t - (2 * v + μ)) + (v + z + q - t - (2 * z + μ)) = 2 * (q - μ) := by
  ring

/-- The endpoints of the compensation interval are the two partners' indifference
transfers. Transfers are measured as a payment to the first partner. -/
theorem linear_transfer_weak_gains_iff {v z q μ t : ℝ} :
    (2 * v + μ ≤ v + z + q + t ∧ 2 * z + μ ≤ v + z + q - t) ↔
      t ∈ Icc (v - z - (q - μ)) (v - z + (q - μ)) := by
  rw [mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem linear_transfer_strict_gains_iff {v z q μ t : ℝ} :
    (2 * v + μ < v + z + q + t ∧ 2 * z + μ < v + z + q - t) ↔
      t ∈ Ioo (v - z - (q - μ)) (v - z + (q - μ)) := by
  rw [mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Both partners can weakly prefer marrying exactly when the spark is at least its mean. -/
theorem exists_linear_transfer_weak_gains_iff {v z q μ : ℝ} :
    (∃ t : ℝ, 2 * v + μ ≤ v + z + q + t ∧ 2 * z + μ ≤ v + z + q - t) ↔ μ ≤ q := by
  simp only [linear_transfer_weak_gains_iff, ← Set.nonempty_def, nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- A spark strictly above its mean allows a transfer that leaves both partners
strictly better off than waiting. -/
theorem exists_linear_transfer_strict_gains_iff {v z q μ : ℝ} :
    (∃ t : ℝ, 2 * v + μ < v + z + q + t ∧ 2 * z + μ < v + z + q - t) ↔ μ < q := by
  simp only [linear_transfer_strict_gains_iff, ← Set.nonempty_def, nonempty_Ioo]
  constructor <;> intro h <;> linarith

end MatchingDoors
