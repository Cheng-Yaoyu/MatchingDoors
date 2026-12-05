module

public import MatchingDoors.GenderPool
public import MatchingDoors.Model

/-! # Endogenous continuation in the gender extension (Appendix B.6) -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

/-- Expected contributions from the second-round partners of men and women, by type. -/
structure GenderExpectations where
  men : Kind → ℝ
  women : Kind → ℝ

/-- Both partners receive this payoff from a first-round marriage. -/
def genderMarryPayoff (vM vF : Kind → ℝ) (i j : Kind) (q : ℝ) : ℝ :=
  vM i + vF j + q

/-- Waiting keeps one's own contribution and adds the expected partner contribution and spark. -/
def genderWaitPayoff (v E : Kind → ℝ) (i : Kind) (μ : ℝ) : ℝ :=
  v i + E i + μ

theorem gender_wait_payoff_eq_expected (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun q : ℝ => q) P) (v E : Kind → ℝ) (i : Kind) :
    (∫ q : ℝ, v i + E i + q ∂P) = genderWaitPayoff v E i (∫ q : ℝ, q ∂P) :=
  expected_wait P _ hP

/-- Binding threshold on the centered spark for a man of type `i` and a woman of type `j`. -/
def genderEndogenousCutoff (vM vF : Kind → ℝ) (E : GenderExpectations) (i j : Kind) : ℝ :=
  max (E.men i - vF j) (E.women j - vM i)

/-- Each spouse's rule takes their own type as its first argument. -/
def GenderAdmissible (vM vF : Kind → ℝ) (E : GenderExpectations) (μ : ℝ)
    (rules : Strategy × Strategy) : Prop :=
  ∀ i j q,
    Selected (genderMarryPayoff vM vF i j q) (genderWaitPayoff vM E.men i μ)
      (rules.1 i j q) ∧
    Selected (genderMarryPayoff vM vF i j q) (genderWaitPayoff vF E.women j μ)
      (rules.2 j i q)

/-- Once continuation is given, the selected votes are best responses to either opposing vote. -/
theorem gender_selected_best_responses {vM vF : Kind → ℝ} {E : GenderExpectations} {μ : ℝ}
    {rules : Strategy × Strategy} (h : GenderAdmissible vM vF E μ rules)
    (i j : Kind) (q : ℝ) (alternative : Bool) :
    payoff (genderMarryPayoff vM vF i j q) (genderWaitPayoff vM E.men i μ)
        alternative (rules.2 j i q) ≤
      payoff (genderMarryPayoff vM vF i j q) (genderWaitPayoff vM E.men i μ)
        (rules.1 i j q) (rules.2 j i q) ∧
    payoff (genderMarryPayoff vM vF i j q) (genderWaitPayoff vF E.women j μ)
        alternative (rules.1 i j q) ≤
      payoff (genderMarryPayoff vM vF i j q) (genderWaitPayoff vF E.women j μ)
        (rules.2 j i q) (rules.1 i j q) :=
  ⟨selected_best_response (h i j q).1 _ _, selected_best_response (h i j q).2 _ _⟩

theorem existsUnique_genderAdmissible (vM vF : Kind → ℝ) (E : GenderExpectations) (μ : ℝ) :
    ∃! rules, GenderAdmissible vM vF E μ rules := by
  classical
  let men : Strategy := fun i j q =>
    decide (genderWaitPayoff vM E.men i μ ≤ genderMarryPayoff vM vF i j q)
  let women : Strategy := fun j i q =>
    decide (genderWaitPayoff vF E.women j μ ≤ genderMarryPayoff vM vF i j q)
  have h : GenderAdmissible vM vF E μ (men, women) := by
    intro i j q
    exact ⟨(selected_iff ..).2 (by simp [men]), (selected_iff ..).2 (by simp [women])⟩
  refine ⟨(men, women), h, fun rules hrules => Prod.ext ?_ ?_⟩
  · funext i j q
    exact (selected_unique _ _).unique (hrules i j q).1 (h i j q).1
  · funext j i q
    exact (selected_unique _ _).unique (hrules i j q).2 (h i j q).2

/-- Each spouse compares the known spark to the expected gain from the next partner. -/
theorem gender_marriage_iff {vM vF : Kind → ℝ} {E : GenderExpectations} {μ : ℝ}
    {rules : Strategy × Strategy} (h : GenderAdmissible vM vF E μ rules) (i j : Kind) (q : ℝ) :
    rules.1 i j q = true ∧ rules.2 j i q = true ↔ genderEndogenousCutoff vM vF E i j ≤ q - μ := by
  rw [(selected_iff ..).1 (h i j q).1, (selected_iff ..).1 (h i j q).2,
    genderEndogenousCutoff, max_le_iff]
  simp only [genderMarryPayoff, genderWaitPayoff]
  constructor <;> rintro ⟨hm, hf⟩ <;> constructor <;> linarith

/-- First-round marriage probability conditional on the ordered type pair. -/
def genderFirstRoundProbability (S : ℝ → ℝ) (vM vF : Kind → ℝ) (E : GenderExpectations)
    (i j : Kind) : ℝ :=
  S (genderEndogenousCutoff vM vF E i j)

theorem gender_first_round_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {vM vF : Kind → ℝ} {E : GenderExpectations} {rules : Strategy × Strategy}
    (h : GenderAdmissible vM vF E μ rules)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (i j : Kind) :
    P {q | rules.1 i j q = true ∧ rules.2 j i q = true} =
      ENNReal.ofReal (genderFirstRoundProbability (tail f) vM vF E i j) := by
  rw [show {q | rules.1 i j q = true ∧ rules.2 j i q = true} =
      Ici (μ + genderEndogenousCutoff vM vF E i j) by
    ext q
    rw [mem_ofPred_eq, gender_marriage_iff h, mem_Ici]
    constructor <;> intro hq <;> linarith,
    genderFirstRoundProbability, quality_tail_probability hd hf hn]

/-- Independent random meetings have mass `p i * p j` before either spouse votes. -/
def genderFirstRoundMass (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (i j : Kind) : ℝ :=
  p i * p j * genderFirstRoundProbability S vM vF E i j

theorem gender_first_round_mass_eq_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {p vM vF : Kind → ℝ} {E : GenderExpectations} {rules : Strategy × Strategy}
    (h : GenderAdmissible vM vF E μ rules)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (i j : Kind) :
    genderFirstRoundMass p (tail f) vM vF E i j =
      p i * p j * (P {q | rules.1 i j q = true ∧ rules.2 j i q = true}).toReal := by
  rw [gender_first_round_probability h hd hf hn, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg (fun _ => hn _)

def genderRemainingMen (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (i : Kind) : ℝ :=
  p i - ∑ j, genderFirstRoundMass p S vM vF E i j

def genderRemainingWomen (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (j : Kind) : ℝ :=
  p j - ∑ i, genderFirstRoundMass p S vM vF E i j

theorem gender_remaining_balance (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) :
    ∑ i, genderRemainingMen p S vM vF E i = ∑ j, genderRemainingWomen p S vM vF E j := by
  simp only [genderRemainingMen, genderRemainingWomen, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem gender_remaining_nonneg {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ≤ 1) :
    (∀ i, 0 ≤ genderRemainingMen p S vM vF E i) ∧
      (∀ j, 0 ≤ genderRemainingWomen p S vM vF E j) := by
  constructor
  · intro i
    apply sub_nonneg.mpr
    calc
      ∑ j, genderFirstRoundMass p S vM vF E i j ≤ ∑ j, p i * p j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right
          (mul_nonneg (hp i) (hp j)) (hS _)
      _ = p i := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro j
    apply sub_nonneg.mpr
    calc
      ∑ i, genderFirstRoundMass p S vM vF E i j ≤ ∑ i, p i * p j :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
          (mul_nonneg (hp i) (hp j)) (hS _)
      _ = p j := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Positive shares and positive rejection probabilities leave singles of each type on each side. -/
theorem gender_remaining_pos {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t < 1) :
    (∀ i, 0 < genderRemainingMen p S vM vF E i) ∧
      (∀ j, 0 < genderRemainingWomen p S vM vF E j) := by
  constructor
  · intro i
    apply sub_pos.mpr
    calc
      ∑ j, genderFirstRoundMass p S vM vF E i j < ∑ j, p i * p j := by
        have h j : genderFirstRoundMass p S vM vF E i j < p i * p j :=
          mul_lt_of_lt_one_right (mul_pos (hp i) (hp j)) (hS _)
        exact Finset.sum_lt_sum (fun j _ => (h j).le) ⟨i, Finset.mem_univ i, h i⟩
      _ = p i := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro j
    apply sub_pos.mpr
    calc
      ∑ i, genderFirstRoundMass p S vM vF E i j < ∑ i, p i * p j := by
        have h i : genderFirstRoundMass p S vM vF E i j < p i * p j :=
          mul_lt_of_lt_one_right (mul_pos (hp i) (hp j)) (hS _)
        exact Finset.sum_lt_sum (fun i _ => (h i).le) ⟨j, Finset.mem_univ j, h j⟩
      _ = p j := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The second round is the own-type and residual-pool match table for the induced singles. -/
noncomputable def genderSecondRoundMass (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (i j : Kind) : ℝ :=
  genderSecondMass (genderRemainingMen p S vM vF E) (genderRemainingWomen p S vM vF E) i j

/-- Recalculate partner expectations from the singles left by the first-round cutoffs. -/
noncomputable def genderExpectationUpdate (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) : GenderExpectations :=
  let m := genderRemainingMen p S vM vF E
  let f := genderRemainingWomen p S vM vF E
  ⟨genderExpectedMen m f vF, genderExpectedWomen m f vM⟩

/-- Equilibrium requires the expectations used in the first round to agree with the second round.
The selected votes for these expectations exist and are unique by `existsUnique_genderAdmissible`. -/
def GenderEquilibrium (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) : Prop :=
  genderExpectationUpdate p S vM vF E = E

theorem gender_equilibrium_iff {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations} :
    GenderEquilibrium p S vM vF E ↔
      (∀ i, E.men i = genderExpectedMen
        (genderRemainingMen p S vM vF E) (genderRemainingWomen p S vM vF E) vF i) ∧
      (∀ j, E.women j = genderExpectedWomen
        (genderRemainingMen p S vM vF E) (genderRemainingWomen p S vM vF E) vM j) := by
  constructor
  · intro h
    exact ⟨fun i => congrArg (fun e : GenderExpectations => e.men i) h.symm,
      fun j => congrArg (fun e : GenderExpectations => e.women j) h.symm⟩
  · rintro ⟨hm, hf⟩
    have hmen : (genderExpectationUpdate p S vM vF E).men = E.men :=
      funext fun i => (hm i).symm
    have hwomen : (genderExpectationUpdate p S vM vF E).women = E.women :=
      funext fun j => (hf j).symm
    cases E
    simpa only [GenderEquilibrium, genderExpectationUpdate, GenderExpectations.mk.injEq]
      using And.intro hmen hwomen

/-- Each equilibrium expectation has the partner-value moment of the actual second-round table. -/
theorem gender_equilibrium_weighted {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    (hE : GenderEquilibrium p S vM vF E)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ≤ 1) :
    (∀ i, genderRemainingMen p S vM vF E i * E.men i =
        ∑ j, genderSecondRoundMass p S vM vF E i j * vF j) ∧
      (∀ j, genderRemainingWomen p S vM vF E j * E.women j =
        ∑ i, genderSecondRoundMass p S vM vF E i j * vM i) := by
  have hr := gender_remaining_nonneg (vM := vM) (vF := vF) (E := E) hp hsum hS
  obtain ⟨hm, hf⟩ := gender_equilibrium_iff.mp hE
  exact ⟨fun i => (congrArg (_ * ·) (hm i)).trans (gender_expected_men_weighted hr.2 vF i),
    fun j => (congrArg (_ * ·) (hf j)).trans (gender_expected_women_weighted hr.1 vM j)⟩

/-- Equilibrium partner values and current partner values lie in the same contribution range. -/
theorem gender_equilibrium_cutoff_mem {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    {B : ℝ} (hE : GenderEquilibrium p S vM vF E) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hS : ∀ t, S t ≤ 1) (hvM : ∀ i, vM i ∈ Icc 0 B) (hvF : ∀ j, vF j ∈ Icc 0 B)
    (i j : Kind) :
    genderEndogenousCutoff vM vF E i j ∈ Icc (-B) B := by
  have hr := gender_remaining_nonneg (vM := vM) (vF := vF) (E := E) hp hsum hS
  have hb := gender_remaining_balance p S vM vF E
  obtain ⟨hm, hf⟩ := gender_equilibrium_iff.mp hE
  have hEm : E.men i ∈ Icc 0 B := (hm i).symm ▸ gender_expected_men_mem hr.1 hr.2 hb hvF i
  have hEf : E.women j ∈ Icc 0 B := (hf j).symm ▸ gender_expected_women_mem hr.1 hr.2 hb hvM j
  unfold genderEndogenousCutoff
  exact ⟨le_max_of_le_left (by linarith [hEm.1, (hvF j).2]),
    max_le (by linarith [hEm.2, (hvF j).1]) (by linarith [hEf.2, (hvM i).1])⟩

private theorem gender_value_mem {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : a + b ≤ B)
    (i : Kind) : value a b i ∈ Icc 0 B := by
  rcases i with ⟨(_|_), (_|_)⟩ <;> simp only [value, Bool.false_eq_true, ite_false, ite_true] <;>
    exact ⟨by linarith, by linarith⟩

/-- The upper endpoint of the report's support condition also bounds gender-specific thresholds. -/
theorem gender_equilibrium_cutoff_mem_prices {p : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    {a bM bF aMax : ℝ} (hE : GenderEquilibrium p S (value a bM) (value a bF) E)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ≤ 1)
    (ha : 0 ≤ a) (hbF : 0 ≤ bF) (hb : bF ≤ bM) (hmax : a ≤ aMax) (i j : Kind) :
    genderEndogenousCutoff (value a bM) (value a bF) E i j ∈
      Icc (-(aMax + bM)) (aMax + bM) :=
  gender_equilibrium_cutoff_mem hE hp hsum hS
    (gender_value_mem ha (hbF.trans hb) (by linarith))
    (gender_value_mem ha hbF (by linarith)) i j

/-- All equilibrium meetings have positive acceptance when the report's upper tail is positive. -/
theorem gender_equilibrium_tail_positive {p : Kind → ℝ} {f : ℝ → ℝ} {E : GenderExpectations}
    {a bM bF aMax : ℝ} (hE : GenderEquilibrium p (tail f) (value a bM) (value a bF) E)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (hm : ∫ t, f t = 1)
    (ha : 0 ≤ a) (hbF : 0 ≤ bF) (hb : bF ≤ bM) (hmax : a ≤ aMax)
    (hend : 0 < tail f (aMax + bM)) (i j : Kind) :
    0 < genderFirstRoundProbability (tail f) (value a bM) (value a bF) E i j := by
  have hS t := (tail_mem_unitInterval hf hn hm t).2
  have hd := (gender_equilibrium_cutoff_mem_prices hE hp hsum hS ha hbF hb hmax i j).2
  apply hend.trans_le
  unfold genderFirstRoundProbability
  apply sub_nonneg.mp
  rw [tail_sub hf]
  exact intervalIntegral.integral_nonneg_of_forall hd hn

/-- The table of all marriages combines the two rounds in the specified order. -/
noncomputable def genderFinalMass (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (i j : Kind) : ℝ :=
  genderFirstRoundMass p S vM vF E i j + genderSecondRoundMass p S vM vF E i j

theorem gender_final_row (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (i : Kind) :
    ∑ j, genderFinalMass p S vM vF E i j = p i := by
  simp only [genderFinalMass, Finset.sum_add_distrib, genderSecondRoundMass,
    gender_second_row (gender_remaining_balance p S vM vF E), genderRemainingMen, add_sub_cancel]

theorem gender_final_column (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) (j : Kind) :
    ∑ i, genderFinalMass p S vM vF E i j = p j := by
  simp only [genderFinalMass, Finset.sum_add_distrib, genderSecondRoundMass,
    gender_second_column (gender_remaining_balance p S vM vF E), genderRemainingWomen,
    add_sub_cancel]

/-- The final table clears the market and gives a probability distribution over couples. -/
theorem gender_final_distribution {p vM vF : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hS : ∀ t, S t ∈ Icc 0 1) :
    (∀ i j, 0 ≤ genderFinalMass p S vM vF E i j) ∧
      ∑ i, ∑ j, genderFinalMass p S vM vF E i j = 1 := by
  refine ⟨?_, by simpa only [gender_final_row] using hsum⟩
  intro i j
  have hr := gender_remaining_nonneg (vM := vM) (vF := vF) (E := E) hp hsum (fun t => (hS t).2)
  exact add_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hS _).1)
    (gender_second_nonneg hr.1 hr.2 i j)

/-- In opposite orientations the two random-meeting masses coincide before voting. -/
theorem gender_first_round_direction_iff_mass {p vM vF : Kind → ℝ} {S : ℝ → ℝ}
    {E : GenderExpectations} (hA : 0 < p ace) (hH : 0 < p heir) :
    genderFirstRoundProbability S vM vF E ace heir < genderFirstRoundProbability S vM vF E heir ace ↔
      genderFirstRoundMass p S vM vF E ace heir < genderFirstRoundMass p S vM vF E heir ace := by
  unfold genderFirstRoundMass
  rw [mul_comm (p heir) (p ace), mul_lt_mul_iff_of_pos_left (mul_pos hA hH)]

theorem gender_first_round_direction_iff_cutoff {vM vF : Kind → ℝ} {S : ℝ → ℝ}
    {D : Set ℝ} {E : GenderExpectations} (hS : StrictAntiOn S D)
    (hHA : genderEndogenousCutoff vM vF E heir ace ∈ D)
    (hAH : genderEndogenousCutoff vM vF E ace heir ∈ D) :
    genderFirstRoundProbability S vM vF E ace heir < genderFirstRoundProbability S vM vF E heir ace ↔
      genderEndogenousCutoff vM vF E heir ace < genderEndogenousCutoff vM vF E ace heir := by
  unfold genderFirstRoundProbability
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (hS.antitoneOn hAH hHA h')) h
  · exact hS hHA hAH

/-- For a density, the strict comparison tests the probability mass between the cutoffs. -/
theorem gender_first_round_direction_iff_integral_pos {vM vF : Kind → ℝ} {f : ℝ → ℝ}
    {E : GenderExpectations} (hf : Integrable f) :
    genderFirstRoundProbability (tail f) vM vF E ace heir <
        genderFirstRoundProbability (tail f) vM vF E heir ace ↔
      0 < ∫ t in genderEndogenousCutoff vM vF E heir ace..
        genderEndogenousCutoff vM vF E ace heir, f t := by
  rw [genderFirstRoundProbability, genderFirstRoundProbability, ← tail_sub hf, sub_pos]

/-- Local positivity above zero suffices when the higher cutoff is positive and within support. -/
theorem gender_first_round_direction_of_local_support {vM vF : Kind → ℝ} {f : ℝ → ℝ}
    {E : GenderExpectations} {B : ℝ} (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hpos : ∀ t ∈ Ioo 0 B, 0 < f t)
    (hcut : genderEndogenousCutoff vM vF E heir ace < genderEndogenousCutoff vM vF E ace heir)
    (hAH : 0 < genderEndogenousCutoff vM vF E ace heir)
    (hB : genderEndogenousCutoff vM vF E ace heir ≤ B) :
    genderFirstRoundProbability (tail f) vM vF E ace heir <
      genderFirstRoundProbability (tail f) vM vF E heir ace := by
  let t := max 0 (genderEndogenousCutoff vM vF E heir ace)
  have ht : t < genderEndogenousCutoff vM vF E ace heir := max_lt hAH hcut
  have hstrict := tail_strictAntiOn hf hpos (show t ∈ Icc 0 B from
    ⟨le_max_left _ _, ht.le.trans hB⟩) ⟨hAH.le, hB⟩ ht
  apply hstrict.trans_le
  unfold genderFirstRoundProbability
  apply sub_nonneg.mp
  rw [tail_sub hf]
  exact intervalIntegral.integral_nonneg_of_forall (le_max_right _ _) hn

/-- All cross-type second-round marriages are formed in the random pool. -/
theorem gender_final_off_diagonal (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) {i j : Kind} (h : i ≠ j) :
    genderFinalMass p S vM vF E i j =
      genderFirstRoundMass p S vM vF E i j +
        genderRandomMass (genderRemainingMen p S vM vF E) (genderRemainingWomen p S vM vF E) i j := by
  simp [genderFinalMass, genderSecondRoundMass, genderSecondMass, h]

/-- Ace husbands are more frequent in the final exchange marriages just when their
second-round advantage exceeds the first-round advantage of Heir husbands. -/
theorem gender_final_direction_iff_residual_gap (p : Kind → ℝ) (S : ℝ → ℝ) (vM vF : Kind → ℝ)
    (E : GenderExpectations) :
    let m := genderRemainingMen p S vM vF E
    let f := genderRemainingWomen p S vM vF E
    genderFinalMass p S vM vF E heir ace < genderFinalMass p S vM vF E ace heir ↔
      genderFirstRoundMass p S vM vF E heir ace - genderFirstRoundMass p S vM vF E ace heir <
        genderRandomMass m f ace heir - genderRandomMass m f heir ace := by
  dsimp only
  rw [gender_final_off_diagonal p S vM vF E (by decide : heir ≠ ace),
    gender_final_off_diagonal p S vM vF E (by decide : ace ≠ heir)]
  constructor <;> intro h <;> linarith

/-- The first-round claim for a fixed population and spark law, over all fixed points. -/
def GenderDirectionalClaim (p : Kind → ℝ) (S : ℝ → ℝ) (a bM bF : ℝ) : Prop :=
  ∀ E, GenderEquilibrium p S (value a bM) (value a bF) E →
    genderFirstRoundProbability S (value a bM) (value a bF) E ace heir <
      genderFirstRoundProbability S (value a bM) (value a bF) E heir ace

/-- Conjecture 1 compares first-round marriage probabilities at every equilibrium. -/
def GenderConjecture : Prop :=
  ∀ (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ) (p : Kind → ℝ) (a bM bF aMax : ℝ),
    Integrable (fun q : ℝ => q) P →
    HasQualityDensity P (∫ q : ℝ, q ∂P) f →
    Integrable f → (∀ t, 0 ≤ f t) →
    (∀ i, 0 < p i) → (∑ i, p i = 1) →
    0 ≤ bF → bF < a → a < bM → a ≤ aMax → bM < aMax →
    ContinuousOn f (Icc 0 (aMax + bM)) →
    (∀ t ∈ Icc 0 (aMax + bM), 0 < f t) →
    0 < tail f (aMax + bM) →
    GenderDirectionalClaim p (tail f) a bM bF

end MatchingDoors
