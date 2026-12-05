module

public import MatchingDoors.GenderParticipation

/-! # First-round exchange marriages with sex-specific prices -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

/-- The continuation values when each single expects a partner of their own type. -/
def genderOwnTypeExpectations (vM vF : Kind → ℝ) : GenderExpectations :=
  ⟨vF, vM⟩

/-- Under own-type expectations, each vote compares the centered spark with the
difference between the expected and current partner contributions. -/
theorem gender_own_type_votes_iff {vM vF : Kind → ℝ} {μ : ℝ} {rules : Strategy × Strategy}
    (h : GenderAdmissible vM vF (genderOwnTypeExpectations vM vF) μ rules)
    (i j : Kind) (q : ℝ) :
    (rules.1 i j q = true ↔ vF i - vF j ≤ q - μ) ∧
      (rules.2 j i q = true ↔ vM j - vM i ≤ q - μ) := by
  rw [(selected_iff ..).1 (h i j q).1, (selected_iff ..).1 (h i j q).2]
  simp only [genderMarryPayoff, genderWaitPayoff, genderOwnTypeExpectations]
  constructor <;> constructor <;> intro hq <;> linarith

/-- Both own-type consent thresholds for an Heir man and an Ace woman are negative,
and both thresholds for an Ace man and an Heir woman are positive. -/
theorem gender_own_type_exchange_threshold_signs {a bM bF : ℝ}
    (hFa : bF < a) (haM : a < bM) :
    (value a bF heir - value a bF ace < 0 ∧ value a bM ace - value a bM heir < 0) ∧
      (0 < value a bF ace - value a bF heir ∧ 0 < value a bM heir - value a bM ace) := by
  simpa [value] using
    (show (bF - a < 0 ∧ a - bM < 0) ∧ (0 < a - bF ∧ 0 < bM - a) from
      ⟨⟨sub_neg.mpr hFa, sub_neg.mpr haM⟩, sub_pos.mpr hFa, sub_pos.mpr haM⟩)

/-- Under own-type expectations, an Heir man and an Ace woman both vote yes on a
nonempty interval below the mean. An Ace man and an Heir woman both vote no there. -/
theorem gender_own_type_votes_below_mean {a bM bF μ : ℝ} {rules : Strategy × Strategy}
    (hFa : bF < a) (haM : a < bM)
    (h : GenderAdmissible (value a bM) (value a bF)
      (genderOwnTypeExpectations (value a bM) (value a bF)) μ rules) :
    ∃ l < μ, ∀ q ∈ Ioo l μ,
      (rules.1 heir ace q = true ∧ rules.2 ace heir q = true) ∧
        (rules.1 ace heir q = false ∧ rules.2 heir ace q = false) := by
  have ⟨⟨hm, hf⟩, hm', hf'⟩ := gender_own_type_exchange_threshold_signs hFa haM
  let cutoff := max (value a bF heir - value a bF ace) (value a bM ace - value a bM heir)
  have hcutoff : cutoff < 0 := max_lt hm hf
  refine ⟨μ + cutoff, by linarith, ?_⟩
  intro q hq
  have ⟨hsm, hsf⟩ := max_le_iff.mp (show cutoff ≤ q - μ by linarith [hq.1])
  have hbelow : q - μ < 0 := sub_neg.mpr hq.2
  have ⟨hmvote, hfvote⟩ := gender_own_type_votes_iff h heir ace q
  have ⟨hmvote', hfvote'⟩ := gender_own_type_votes_iff h ace heir q
  refine ⟨⟨hmvote.mpr hsm, hfvote.mpr hsf⟩, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr (fun hv => (not_le_of_gt (hbelow.trans hm')) (hmvote'.mp hv))
  · exact Bool.eq_false_iff.mpr (fun hv => (not_le_of_gt (hbelow.trans hf')) (hfvote'.mp hv))

/-- Heir men and Ace women all match within type in the second round. -/
def HeirMenAceWomenMatchOwnType (p : Kind → ℝ) (S : ℝ → ℝ) (a bM bF : ℝ)
    (E : GenderExpectations) : Prop :=
  let m := genderRemainingMen p S (value a bM) (value a bF) E
  let f := genderRemainingWomen p S (value a bM) (value a bF) E
  genderLeftMen m f heir = 0 ∧ genderLeftWomen m f ace = 0

private theorem min_price_le_value {a b : ℝ} (hb : 0 ≤ b)
    {i : Kind} (hi : i ≠ neither) : min a b ≤ value a b i := by
  rcases i with ⟨(_ | _), (_ | _)⟩
  · exact (hi rfl).elim
  · simp [value]
  · simp [value]
  · exact (min_le_left a b).trans (by simpa [value] using hb)

/-- At a fixed point with singles of every type, the Ace-man, Heir-woman cutoff is positive. -/
theorem gender_ace_heir_cutoff_pos {p : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    {a bM bF : ℝ} (hE : GenderEquilibrium p S (value a bM) (value a bF) E)
    (hbF : 0 ≤ bF) (hFa : bF < a) (haM : a < bM)
    (hm : ∀ i, 0 < genderRemainingMen p S (value a bM) (value a bF) E i)
    (hf : ∀ i, 0 < genderRemainingWomen p S (value a bM) (value a bF) E i) :
    0 < genderEndogenousCutoff (value a bM) (value a bF) E ace heir := by
  have hb := gender_remaining_balance p S (value a bM) (value a bF) E
  have ⟨hEm, hEf⟩ := gender_equilibrium_iff.mp hE
  have hM := fun i => (hm i).le
  have hF := fun i => (hf i).le
  have ha := hbF.trans hFa.le
  rcases gender_left_women_eq_zero_or_gender_left_men_eq_zero _ _ neither with h | h
  · have hv (i : Kind) (hi : i ≠ neither) : bF ≤ value a bF i := by
      simpa [min_eq_right hFa.le] using min_price_le_value (a := a) hbF hi
    have hgt := gender_expected_men_gt_of_left_women_eq_zero hM hF hb (hm ace) (hf ace)
      (by decide : ace ≠ neither) h hv (by simpa [value, ace] using hFa)
    apply lt_max_of_lt_left
    simpa [hEm ace, value, heir] using sub_pos.mpr hgt
  · have hv (i : Kind) (hi : i ≠ neither) : a ≤ value a bM i := by
      simpa [min_eq_left haM.le] using min_price_le_value (a := a) (ha.trans haM.le) hi
    have hgt := gender_expected_women_gt_of_left_men_eq_zero hM hF hb (hm heir) (hf heir)
      (by decide : heir ≠ neither) h hv (by simpa [value, heir] using haM)
    apply lt_max_of_lt_right
    simpa [hEf heir, value, ace] using sub_pos.mpr hgt

/-- The reverse cutoff equals its own-type value when Heir men and Ace women all match within type. -/
theorem gender_heir_ace_cutoff_of_no_left {p : Kind → ℝ} {S : ℝ → ℝ} {E : GenderExpectations}
    {a bM bF : ℝ} (hE : GenderEquilibrium p S (value a bM) (value a bF) E)
    (h : HeirMenAceWomenMatchOwnType p S a bM bF E) :
    genderEndogenousCutoff (value a bM) (value a bF) E heir ace = max (bF - a) (a - bM) := by
  have ⟨hEm, hEf⟩ := gender_equilibrium_iff.mp hE
  rw [genderEndogenousCutoff, hEm, hEf, gender_expected_men_of_no_left h.1,
    gender_expected_women_of_no_left h.2]
  simp [value]

/-- For a centered spark with a density, the Ace-man, Heir-woman cutoff is positive. -/
theorem gender_ace_heir_cutoff_pos_of_density {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {p : Kind → ℝ} {a bM bF : ℝ} {E : GenderExpectations}
    (hP : Integrable (fun q : ℝ => q) P) (hd : HasQualityDensity P (∫ q : ℝ, q ∂P) f)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hbF : 0 ≤ bF) (hFa : bF < a) (haM : a < bM)
    (hE : GenderEquilibrium p (tail f) (value a bM) (value a bF) E) :
    0 < genderEndogenousCutoff (value a bM) (value a bF) E ace heir := by
  have hS t := (tail_mem_unitInterval hf hn (quality_density_integral hd hf hn) t).2
  have hanti : Antitone (tail f) := by
    intro x y hxy
    apply sub_nonneg.mp
    rw [tail_sub hf]
    exact intervalIntegral.integral_nonneg_of_forall hxy hn
  obtain ⟨hm, hw⟩ := gender_equilibrium_remaining_pos hE hp hsum hS hanti
    (quality_tail_zero_lt_one hP hd hf hn)
  exact gender_ace_heir_cutoff_pos hE hbF hFa haM hm hw

/-- If all Heir men and Ace women match within type, their first-round meeting
has the higher marriage probability. Positivity of the density on the price interval suffices. -/
theorem gender_first_round_direction_of_no_left {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {p : Kind → ℝ} {a bM bF : ℝ} {E : GenderExpectations}
    (hP : Integrable (fun q : ℝ => q) P) (hd : HasQualityDensity P (∫ q : ℝ, q ∂P) f)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hbF : 0 ≤ bF) (hFa : bF < a) (haM : a < bM) (hpos : ∀ t ∈ Ioo 0 (a + bM), 0 < f t)
    (hE : GenderEquilibrium p (tail f) (value a bM) (value a bF) E)
    (h : HeirMenAceWomenMatchOwnType p (tail f) a bM bF E) :
    genderFirstRoundProbability (tail f) (value a bM) (value a bF) E ace heir <
      genderFirstRoundProbability (tail f) (value a bM) (value a bF) E heir ace := by
  have hAH := gender_ace_heir_cutoff_pos_of_density hP hd hf hn hp hsum hbF hFa haM hE
  have hHA : genderEndogenousCutoff (value a bM) (value a bF) E heir ace < 0 := by
    rw [gender_heir_ace_cutoff_of_no_left hE h]
    exact max_lt (sub_neg.mpr hFa) (sub_neg.mpr haM)
  have hS t := (tail_mem_unitInterval hf hn (quality_density_integral hd hf hn) t).2
  have hB := (gender_equilibrium_cutoff_mem_prices hE (fun i => (hp i).le) hsum hS
    (hbF.trans hFa.le) hbF (hFa.trans haM).le le_rfl ace heir).2
  exact gender_first_round_direction_of_local_support hf hn hpos (hHA.trans hAH) hAH hB

/-- For given prices, shares and spark law, own-type matching of Heir men and Ace women
at every fixed point implies the directional claim in Conjecture 1. -/
theorem genderDirectionalClaim_of_no_left {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {p : Kind → ℝ} {a bM bF : ℝ}
    (hP : Integrable (fun q : ℝ => q) P) (hd : HasQualityDensity P (∫ q : ℝ, q ∂P) f)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hbF : 0 ≤ bF) (hFa : bF < a) (haM : a < bM) (hpos : ∀ t ∈ Ioo 0 (a + bM), 0 < f t)
    (h : ∀ E, GenderEquilibrium p (tail f) (value a bM) (value a bF) E →
      HeirMenAceWomenMatchOwnType p (tail f) a bM bF E) :
    GenderDirectionalClaim p (tail f) a bM bF :=
  fun E hE => gender_first_round_direction_of_no_left hP hd hf hn hp hsum hbF hFa haM hpos hE
    (h E hE)

end MatchingDoors
