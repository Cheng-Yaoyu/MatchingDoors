module

public import MatchingDoors.Accounting

/-! # Feasible prices and changes in the binding veto -/

@[expose] public section

namespace MatchingDoors

/-- The unique peak on the stated domain of prices, including when the crossing lies
outside it. -/
theorem exchange_unique_feasible_max {S : ℝ → ℝ} {x b A : ℝ} (hx : 0 < x)
    (hb : 0 < b) (hA : 0 ≤ A) (hS : StrictAntiOn S (Set.Icc 0 (A + b))) :
    min b A ∈ Set.Icc 0 A ∧ ∀ a ∈ Set.Icc 0 A, a ≠ min b A →
      exchange x S a b < exchange x S (min b A) b := by
  refine ⟨⟨le_min hb.le hA, min_le_right ..⟩, ?_⟩
  intro a ha hn
  have hgap {s : ℝ} (hs : s ∈ Set.Icc 0 A) : |s - b| ∈ Set.Icc 0 (A + b) :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  rcases le_total b A with h | h
  · rw [min_eq_left h] at hn ⊢
    exact exchange_peak hS hx ⟨le_rfl, by linarith⟩ (hgap ha) hn
  · rw [min_eq_right h] at hn ⊢
    exact exchange_below hS hx h (lt_of_le_of_ne ha.2 hn) (hgap ha) (hgap ⟨hA, le_rfl⟩)

/-- At positive prices only the Ace and Heir can reverse their strict income ranking
as the degree price changes and the background price is held fixed. -/
theorem only_exchange_reverses {a c b : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (i j : Kind) (h₁ : value a b i < value a b j) (h₂ : value c b j < value c b i) :
    (i = ace ∧ j = heir) ∨ (i = heir ∧ j = ace) := by
  obtain ⟨ie, io⟩ := i
  obtain ⟨je, jo⟩ := j
  cases ie <;> cases io <;> cases je <;> cases jo <;>
    simp_all [value, ace, heir] <;> linarith

end MatchingDoors
