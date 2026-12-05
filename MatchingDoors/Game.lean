module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The first-round meeting

Each person receives the marriage payoff only on mutual acceptance. The continuation
payoff includes a compulsory own-type marriage in the second round. All selection
conditions below refer to the original, simultaneous, two-action game.
-/

@[expose] public section

namespace MatchingDoors

/-- Payoff as a function of our vote and the partner's vote. -/
def payoff (marry wait : ℝ) (own other : Bool) : ℝ :=
  if own && other then marry else wait

/-- Weak dominance requires a strict gain against at least one opposing action. -/
def Dominates (marry wait : ℝ) (better worse : Bool) : Prop :=
  (∀ other, payoff marry wait worse other ≤ payoff marry wait better other) ∧
  ∃ other, payoff marry wait worse other < payoff marry wait better other

theorem dominates_yes_iff {m w : ℝ} : Dominates m w true false ↔ w < m := by
  simp [Dominates, payoff, Bool.forall_bool, Bool.exists_bool, and_iff_right_of_imp]
  exact le_of_lt

theorem dominates_no_iff {m w : ℝ} : Dominates m w false true ↔ m < w := by
  simp [Dominates, payoff, Bool.forall_bool, Bool.exists_bool, and_iff_right_of_imp]
  exact le_of_lt

/-- Undominated action, with yes on indifference. -/
def Selected (m w : ℝ) (x : Bool) : Prop :=
  (∀ y, ¬ Dominates m w y x) ∧ (m = w → x = true)

theorem selected_iff (m w : ℝ) (x : Bool) : Selected m w x ↔ (x = true ↔ w ≤ m) := by
  have h (y : Bool) : ¬ Dominates m w y y := by simp [Dominates]
  cases x
  · simp [Selected, Bool.forall_bool, h, dominates_yes_iff]
    exact ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne, fun hlt => ⟨hlt.le, hlt.ne⟩⟩
  · simp [Selected, Bool.forall_bool, h, dominates_no_iff]

/-- The selected vote is a best response to either vote. -/
theorem selected_best_response {m w : ℝ} {x : Bool} (hx : Selected m w x)
    (other alternative : Bool) : payoff m w alternative other ≤ payoff m w x other := by
  rw [selected_iff] at hx
  cases x <;> cases other <;> cases alternative <;> simp_all [payoff]; linarith

theorem selected_unique (m w : ℝ) : ∃! x, Selected m w x := by
  classical
  by_cases h : w ≤ m
  · exact ⟨true, (selected_iff ..).2 (by simp [h]), fun y hy => ((selected_iff ..).1 hy).2 h⟩
  · refine ⟨false, (selected_iff ..).2 (by simp [h]), ?_⟩
    intro y hy
    cases y <;> simp_all [selected_iff]; linarith

/-- Mutual refusal is a Nash equilibrium when actions have not been refined. -/
theorem refusal_best_response (m w : ℝ) (alternative : Bool) :
    payoff m w alternative false ≤ payoff m w false false := by simp [payoff]

theorem linear_gain (v z q μ : ℝ) : v + z + q - (2 * v + μ) = q - μ - (v - z) := by ring

/-- Both selected actions are yes exactly when the spark reaches the absolute-gap
cutoff in Proposition 1. -/
theorem marriage_iff {v z q μ : ℝ} {x y : Bool}
    (hx : Selected (v + z + q) (2 * v + μ) x)
    (hy : Selected (v + z + q) (2 * z + μ) y) :
    x = true ∧ y = true ↔ μ + |v - z| ≤ q := by
  rw [(selected_iff ..).1 hx, (selected_iff ..).1 hy]
  have he : μ + |v-z| ≤ q ↔ |v-z| ≤ q-μ := by constructor <;> intro k <;> linarith
  rw [he, abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- The higher contributor's threshold implies acceptance by the lower contributor. -/
theorem higher_holds_veto {v z m μ : ℝ} (hz : z ≤ v) (h : 2 * v + μ ≤ m) :
    2 * z + μ ≤ m := by linarith

/-- The joint acceptance threshold for a nondecreasing continuation payoff
(Appendix B.2). -/
theorem outside_threshold {φ : ℝ → ℝ} (hφ : Monotone φ) (v z t : ℝ) :
    (φ v ≤ v + z + t ∧ φ z ≤ v + z + t) ↔ φ (max v z) - v - z ≤ t := by
  rcases le_total v z with h | h
  · rw [max_eq_right h]; have := hφ h
    constructor <;> intro k
    · linarith [k.2]
    · constructor <;> linarith
  · rw [max_eq_left h]; have := hφ h
    constructor <;> intro k
    · linarith [k.1]
    · constructor <;> linarith

theorem single_income_cutoff {a b : ℝ} (h : b ≤ a) (κ : ℝ) :
    (max a b + κ) - a - b = κ - b := by rw [max_eq_left h]; ring

/-- The two orientation-specific thresholds, with own-type continuation values fixed. -/
theorem gender_cutoff_gap (a bM bF : ℝ) :
    max (a - bF) (bM - a) = max (bF - a) (a - bM) + (bM - bF) := by
  rcases le_total (bF - a) (a - bM) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : bM - a ≤ a - bF)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : a - bF ≤ bM - a)]; ring

theorem gender_cutoff_neg {a bM bF : ℝ} (hl : bF < a) (hu : a < bM) :
    max (bF - a) (a - bM) < 0 := by exact max_lt (sub_neg.mpr hl) (sub_neg.mpr hu)

theorem gender_acceptance_order {S : ℝ → ℝ} (hS : StrictAnti S) {bM bF : ℝ}
    (hb : bF < bM) (a : ℝ) :
    S (max (a - bF) (bM - a)) < S (max (bF - a) (a - bM)) := by
  apply hS
  rw [gender_cutoff_gap]
  linarith

end MatchingDoors
