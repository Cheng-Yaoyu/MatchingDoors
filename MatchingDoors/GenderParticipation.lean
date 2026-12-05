module

public import MatchingDoors.GenderEquilibrium

/-! # Positive remaining mass at a gender fixed point -/

@[expose] public section

namespace MatchingDoors

theorem gender_left_women_eq_zero_or_gender_left_men_eq_zero (m f : Kind → ℝ)
    (i : Kind) : genderLeftWomen m f i = 0 ∨ genderLeftMen m f i = 0 := by
  rcases le_total (f i) (m i) with h | h
  · exact Or.inl (by simp [genderLeftWomen, genderOwnMass, min_eq_right h])
  · exact Or.inr (by simp [genderLeftMen, genderOwnMass, min_eq_left h])

/-- One side can wait for an own-type partner at any same-type equilibrium meeting. -/
theorem gender_equilibrium_diagonal_cutoff_nonneg {p vM vF : Kind → ℝ} {S : ℝ → ℝ}
    {E : GenderExpectations} (hE : GenderEquilibrium p S vM vF E) (i : Kind) :
    0 ≤ genderEndogenousCutoff vM vF E i i := by
  obtain ⟨hm, hf⟩ := gender_equilibrium_iff.mp hE
  rcases gender_left_women_eq_zero_or_gender_left_men_eq_zero
    (genderRemainingMen p S vM vF E) (genderRemainingWomen p S vM vF E) i with hz | hz
  · have hv : E.women i = vM i := (hf i).trans (gender_expected_women_of_no_left hz)
    exact le_max_of_le_right (by rw [hv, sub_self])
  · have hv : E.men i = vF i := (hm i).trans (gender_expected_men_of_no_left hz)
    exact le_max_of_le_left (by rw [hv, sub_self])

/-- Strict rejection in same-type meetings leaves positive mass of each type on both sides. -/
theorem gender_equilibrium_remaining_pos {p vM vF : Kind → ℝ} {S : ℝ → ℝ}
    {E : GenderExpectations} (hE : GenderEquilibrium p S vM vF E)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ≤ 1)
    (hanti : Antitone S) (hzero : S 0 < 1) :
    (∀ i, 0 < genderRemainingMen p S vM vF E i) ∧
      (∀ j, 0 < genderRemainingWomen p S vM vF E j) := by
  have hle i j : genderFirstRoundMass p S vM vF E i j ≤ p i * p j :=
    mul_le_of_le_one_right (mul_pos (hp i) (hp j)).le (hS _)
  have hlt i : genderFirstRoundMass p S vM vF E i i < p i * p i :=
    mul_lt_of_lt_one_right (mul_pos (hp i) (hp i))
      ((hanti (gender_equilibrium_diagonal_cutoff_nonneg hE i)).trans_lt hzero)
  constructor
  · intro i
    apply sub_pos.mpr
    calc
      ∑ j, genderFirstRoundMass p S vM vF E i j < ∑ j, p i * p j :=
        Finset.sum_lt_sum (fun j _ => hle i j) ⟨i, Finset.mem_univ i, hlt i⟩
      _ = p i := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro j
    apply sub_pos.mpr
    calc
      ∑ i, genderFirstRoundMass p S vM vF E i j < ∑ i, p i * p j :=
        Finset.sum_lt_sum (fun i _ => hle i j) ⟨j, Finset.mem_univ j, hlt j⟩
      _ = p j := by rw [← Finset.sum_mul, hsum, one_mul]

end MatchingDoors
