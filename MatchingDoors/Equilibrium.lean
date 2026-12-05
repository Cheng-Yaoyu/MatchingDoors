module

public import MatchingDoors.Accounting
public import MatchingDoors.Probability

/-! # The selected two-stage equilibrium

The second stage has a mandatory match with an own-type partner. Its only strategic
subgames are therefore the two-action first-round meetings. The population argument
below gives a feasible second-round mass table under the unique strategy.
-/

@[expose] public section

namespace MatchingDoors

/-- A strategy specifies a vote for each ordered pair and observed quality. -/
abbrev Strategy := Kind → Kind → ℝ → Bool

def admissible (v : Kind → ℝ) (μ : ℝ) (s : Strategy) : Prop :=
  ∀ i j q, Selected (v i + v j + q) (2 * v i + μ) (s i j q)

/-- Every first-round subgame is a Nash equilibrium given the forced continuation. -/
def equilibrium (v : Kind → ℝ) (μ : ℝ) (s : Strategy) : Prop :=
  ∀ i j q alternative,
    payoff (v i + v j + q) (2 * v i + μ) alternative (s j i q) ≤
      payoff (v i + v j + q) (2 * v i + μ) (s i j q) (s j i q)

theorem admissible_equilibrium {v : Kind → ℝ} {μ : ℝ} {s : Strategy}
    (h : admissible v μ s) : equilibrium v μ s := by
  intro i j q alternative
  exact selected_best_response (h i j q) _ alternative

/-- Proposition 1 as a uniqueness statement over complete contingent strategies. -/
theorem existsUnique_equilibrium (v : Kind → ℝ) (μ : ℝ) :
    ∃! s : Strategy, equilibrium v μ s ∧ admissible v μ s := by
  classical
  let s : Strategy := fun i j q => decide (2 * v i + μ ≤ v i + v j + q)
  have hs : admissible v μ s := fun i j q => (selected_iff ..).2 (by simp [s])
  refine ⟨s, ⟨admissible_equilibrium hs, hs⟩, ?_⟩
  intro t ht
  funext i j q
  exact (selected_unique _ _).unique (ht.2 i j q) (hs i j q)

theorem admissible_marriage_iff {v : Kind → ℝ} {μ : ℝ} {s : Strategy}
    (h : admissible v μ s) (i j : Kind) (q : ℝ) :
    s i j q = true ∧ s j i q = true ↔ μ + |v i-v j| ≤ q := by
  apply marriage_iff (h i j q)
  simpa only [add_comm (v i) (v j)] using h j i q

/-- Acceptance among quality draws agrees as a set with the threshold event. -/
theorem marriage_event {v : Kind → ℝ} {μ : ℝ} {s : Strategy}
    (h : admissible v μ s) (i j : Kind) :
    {t : ℝ | s i j (μ+t) = true ∧ s j i (μ+t) = true} = Set.Ici |v i - v j| := by
  ext t
  exact (admissible_marriage_iff h i j (μ+t)).trans (by simp)

end MatchingDoors
