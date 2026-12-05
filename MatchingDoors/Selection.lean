module

public import MatchingDoors.Game
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Choice of elimination order in a first-round meeting -/

@[expose] public section

namespace MatchingDoors

/-- Weak dominance relative to the opponent's surviving actions. -/
def DominatesOn (m w : ℝ) (opposing : Set Bool) (better worse : Bool) : Prop :=
  (∀ vote ∈ opposing, payoff m w worse vote ≤ payoff m w better vote) ∧
    ∃ vote ∈ opposing, payoff m w worse vote < payoff m w better vote

/-- The surviving first and second player's actions, respectively. -/
abbrev ActionSets := Set Bool × Set Bool

/-- Delete one action that is weakly dominated by another surviving action. -/
inductive Elimination (m w₁ w₂ : ℝ) : ActionSets → ActionSets → Prop
  | first {A B : Set Bool} {better worse : Bool}
      (hb : better ∈ A) (hw : worse ∈ A) (hd : DominatesOn m w₁ B better worse) :
      Elimination m w₁ w₂ (A, B) (A \ {worse}, B)
  | second {A B : Set Bool} {better worse : Bool}
      (hb : better ∈ B) (hw : worse ∈ B) (hd : DominatesOn m w₂ A better worse) :
      Elimination m w₁ w₂ (A, B) (A, B \ {worse})

private theorem no_dominance_if_refused (m w : ℝ) {better worse : Bool} :
    ¬ DominatesOn m w {false} better worse := by
  simp [DominatesOn, payoff]

private theorem no_self_dominance (m w : ℝ) (opposing : Set Bool) (vote : Bool) :
    ¬ DominatesOn m w opposing vote vote := by
  simp [DominatesOn]

private theorem terminal_after_refusal (m w₁ w₂ : ℝ) (A : Set Bool) (T : ActionSets) :
    ¬ Elimination m w₁ w₂ (A, {false}) T := by
  intro h
  cases h with
  | first _ _ hd => exact no_dominance_if_refused m w₁ hd
  | second hb hw hd =>
    rw [Set.mem_singleton_iff] at hb hw
    subst_vars
    exact no_self_dominance m w₂ A false hd

private theorem full_without_no : (Set.univ : Set Bool) \ {false} = {true} := by
  ext v
  cases v <;> simp

private theorem full_without_yes : (Set.univ : Set Bool) \ {true} = {false} := by
  ext v
  cases v <;> simp

/-- When the first player strictly prefers marriage and the second strictly prefers waiting,
deleting the second player's yes first leaves both of the first player's votes. Deleting
the first player's no first leaves only yes. Both sequences end at terminal action sets. -/
theorem elimination_order_counterexample {m w₁ w₂ : ℝ} (h₁ : w₁ < m) (h₂ : m < w₂) :
    Elimination m w₁ w₂ (Set.univ, Set.univ) (Set.univ, {false}) ∧
    Elimination m w₁ w₂ (Set.univ, Set.univ) ({true}, Set.univ) ∧
    Elimination m w₁ w₂ ({true}, Set.univ) ({true}, {false}) ∧
    (∀ T, ¬ Elimination m w₁ w₂ (Set.univ, {false}) T) ∧
    (∀ T, ¬ Elimination m w₁ w₂ ({true}, {false}) T) ∧
    ((Set.univ, {false}) : ActionSets) ≠ ({true}, {false}) := by
  refine ⟨?_, ?_, ?_, terminal_after_refusal m w₁ w₂ Set.univ,
    terminal_after_refusal m w₁ w₂ {true}, ?_⟩
  · rw [← full_without_yes]
    exact Elimination.second (better := false) trivial trivial
      (by simpa [DominatesOn, Dominates] using dominates_no_iff.mpr h₂)
  · rw [← full_without_no]
    exact Elimination.first (better := true) trivial trivial
      (by simpa [DominatesOn, Dominates] using dominates_yes_iff.mpr h₁)
  · rw [← full_without_yes]
    exact Elimination.second (better := false) trivial trivial (by
      simp [DominatesOn, payoff, h₂, h₂.le])
  · intro h
    have hv : false ∈ (Set.univ : Set Bool) := trivial
    have hsets : (Set.univ : Set Bool) = {true} := congrArg Prod.fst h
    rw [hsets] at hv
    simp at hv

/-- Strict increase is compatible with a zero derivative, even at a positive argument. -/
theorem strictMono_exists_zero_derivative :
    ∃ u : ℝ → ℝ, StrictMono u ∧ HasDerivAt u 0 1 := by
  refine ⟨fun x => (x - 1) ^ 3, ?_, ?_⟩
  · exact (Odd.strictMono_pow (n := 3) (by decide)).comp
      (fun _ _ h => sub_lt_sub_right h 1)
  · simpa using (HasDerivAt.fun_pow ((hasDerivAt_id (1 : ℝ)).sub_const 1) 3)

end MatchingDoors
