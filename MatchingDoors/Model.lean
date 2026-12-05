module

public import MatchingDoors.Identities
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The quality law and equilibrium matching probabilities -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

/-- The law of the quality draw after subtracting its mean. -/
noncomputable def centeredQuality (P : Measure ℝ) (μ : ℝ) : Measure ℝ :=
  P.map (fun q => q - μ)

theorem centeredQuality_mean (P : Measure ℝ) [IsProbabilityMeasure P]
    (h : Integrable (fun q : ℝ => q) P) :
    ∫ t : ℝ, t ∂centeredQuality P (∫ q : ℝ, q ∂P) = 0 := by
  have hmeas : Measurable (fun q : ℝ => q - ∫ t : ℝ, t ∂P) := by fun_prop
  rw [centeredQuality, integral_map (f := fun t : ℝ => t) hmeas.aemeasurable
    (by fun_prop), integral_sub h (integrable_const _)]
  simp

/-- The Lebesgue density of centered quality agrees with the given draw law. -/
def HasQualityDensity (P : Measure ℝ) (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  centeredQuality P μ = volume.withDensity (fun t => ENNReal.ofReal (f t))

theorem quality_tail_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) (d : ℝ) :
    P (Ici (μ + d)) = ENNReal.ofReal (tail f d) := by
  have hpre : (fun q => q - μ) ⁻¹' Ici d = Ici (μ + d) := by
    ext q
    simp [add_comm μ d]
  calc
    P (Ici (μ + d)) = centeredQuality P μ (Ici d) := by
      rw [centeredQuality, Measure.map_apply (by fun_prop : Measurable (fun q : ℝ => q - μ)) measurableSet_Ici, hpre]
    _ = ENNReal.ofReal (tail f d) := by
      rw [hd, withDensity_apply _ measurableSet_Ici, tail_eq_closed,
        ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Filter.Eventually.of_forall hn)]

theorem quality_density_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    {μ : ℝ} {f : ℝ → ℝ} (hd : HasQualityDensity P μ f)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) : ∫ t, f t = 1 := by
  have h : centeredQuality P μ univ = 1 := by
    rw [centeredQuality, Measure.map_apply (by fun_prop : Measurable (fun q : ℝ => q - μ))
      MeasurableSet.univ, preimage_univ, measure_univ]
  rw [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hn)] at h
  simpa [ENNReal.toReal_ofReal (integral_nonneg hn)] using congrArg ENNReal.toReal h

theorem quality_no_tie {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    (hd : HasQualityDensity P μ f) (d : ℝ) : P {μ + d} = 0 := by
  have hpre : (fun q => q - μ) ⁻¹' {d} = {μ + d} := by
    ext q
    simp [sub_eq_iff_eq_add, add_comm μ d]
  have hnull : centeredQuality P μ {d} = 0 := by
    rw [hd]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rwa [centeredQuality, Measure.map_apply (by fun_prop : Measurable (fun q : ℝ => q - μ))
    (measurableSet_singleton _), hpre] at hnull

/-- A quality draw with a density has positive probability of falling below its mean. -/
theorem quality_tail_zero_lt_one {P : Measure ℝ} [IsProbabilityMeasure P] {f : ℝ → ℝ}
    (hP : Integrable (fun q : ℝ => q) P)
    (hd : HasQualityDensity P (∫ q : ℝ, q ∂P) f)
    (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) : tail f 0 < 1 := by
  let μ := ∫ q : ℝ, q ∂P
  have htail : P (Ici μ) = ENNReal.ofReal (tail f 0) := by
    simpa only [add_zero] using quality_tail_probability hd hf hn 0
  by_contra! h
  have hfull : P (Ici μ) = 1 :=
    le_antisymm prob_le_one (by simpa [htail] using ENNReal.ofReal_le_ofReal h)
  have hnonneg : 0 ≤ᵐ[P] (fun q : ℝ ↦ q - μ) := by
    have hae : Ici μ ∈ ae P :=
      mem_ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr hfull)
    filter_upwards [hae] with q hq using sub_nonneg.mpr hq
  have hzero : (∫ q : ℝ, (q - μ) ∂P) = 0 := by
    rw [integral_sub hP (integrable_const μ)]
    simp [μ]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hP.sub (integrable_const μ))).mp hzero
  have hne : ∀ᵐ q ∂P, q ≠ μ := by
    simpa [ae_iff, μ] using quality_no_tie hd 0
  obtain ⟨q, hq, hqne⟩ := (hae.and hne).exists
  exact hqne (sub_eq_zero.mp hq)

theorem selected_marriage_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {v : Kind → ℝ} {s : Strategy} (hs : admissible v μ s)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (i j : Kind) :
    P {q | s i j q = true ∧ s j i q = true} = ENNReal.ofReal (tail f |v i - v j|) := by
  have he : {q | s i j q = true ∧ s j i q = true} = Ici (μ + |v i - v j|) := by
    ext q
    exact admissible_marriage_iff hs i j q
  rw [he, quality_tail_probability hd hf hn]

/-- Independent random meetings contribute their type-pair mass times the acceptance probability. -/
theorem firstMass_eq_marriage_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {v p : Kind → ℝ} {s : Strategy} (hs : admissible v μ s)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (i j : Kind) :
    firstMass p v (tail f) i j = p i * p j * (P {q | s i j q = true ∧ s j i q = true}).toReal := by
  rw [selected_marriage_probability hs hd hf hn, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg (fun _ => hn _)

theorem quality_no_payoff_ties {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    (hd : HasQualityDensity P μ f) (v : Kind → ℝ) (i j : Kind) :
    ∀ᵐ q ∂P, v i + v j + q ≠ 2 * v i + μ ∧ v i + v j + q ≠ 2 * v j + μ := by
  have h (z : ℝ) : ∀ᵐ q ∂P, q ≠ μ + z := by
    simpa [ae_iff] using quality_no_tie hd z
  filter_upwards [h (v i - v j), h (v j - v i)] with q hi hj
  exact ⟨fun he => hi (by linarith), fun he => hj (by linarith)⟩

/-- Each spouse chooses a vote rule with their own type as its first argument. -/
def twoSidedEquilibrium (v : Kind → ℝ) (μ : ℝ) (rules : Strategy × Strategy) : Prop :=
  ∀ i j q alternative,
    payoff (v i + v j + q) (2 * v i + μ) alternative (rules.2 j i q) ≤
      payoff (v i + v j + q) (2 * v i + μ) (rules.1 i j q) (rules.2 j i q) ∧
    payoff (v i + v j + q) (2 * v j + μ) alternative (rules.1 i j q) ≤
      payoff (v i + v j + q) (2 * v j + μ) (rules.2 j i q) (rules.1 i j q)

theorem admissible_rules_eq {v : Kind → ℝ} {μ : ℝ} {s r : Strategy}
    (hs : admissible v μ s) (hr : admissible v μ r) : s = r := by
  funext i j q
  exact (selected_unique _ _).unique (hs i j q) (hr i j q)

theorem twoSidedEquilibrium_of_admissible {v : Kind → ℝ} {μ : ℝ} {s r : Strategy}
    (hs : admissible v μ s) (hr : admissible v μ r) :
    twoSidedEquilibrium v μ (s, r) := by
  intro i j q alternative
  refine ⟨selected_best_response (hs i j q) _ _, selected_best_response ?_ _ _⟩
  simpa only [add_comm (v j) (v i)] using hr j i q

/-- Uniqueness with independent strategy choices for the two sides of the market. -/
theorem existsUnique_twoSidedEquilibrium (v : Kind → ℝ) (μ : ℝ) :
    ∃! rules : Strategy × Strategy, twoSidedEquilibrium v μ rules ∧
      admissible v μ rules.1 ∧ admissible v μ rules.2 := by
  obtain ⟨s, hs, _⟩ := existsUnique_equilibrium v μ
  refine ⟨(s, s), ⟨twoSidedEquilibrium_of_admissible hs.2 hs.2, hs.2, hs.2⟩, ?_⟩
  rintro ⟨r, t⟩ ⟨_, hr, ht⟩
  exact Prod.ext (admissible_rules_eq hr hs.2) (admissible_rules_eq ht hs.2)

/-- Proposition 1. Independently chosen admissible votes give the centered gap cutoff. -/
theorem twoSided_marriage_iff {v : Kind → ℝ} {μ : ℝ} {m w : Strategy}
    (hm : admissible v μ m) (hw : admissible v μ w) (i j : Kind) (q : ℝ) :
    m i j q = true ∧ w j i q = true ↔ |v i - v j| ≤ q - μ := by
  rw [admissible_rules_eq hw hm, admissible_marriage_iff hm]
  constructor <;> intro h <;> linarith

/-- Proposition 2(ii). In an Ace–Heir meeting the higher contributor's vote decides. -/
theorem ace_heir_binding_vote {a b μ : ℝ} {m w : Strategy}
    (hm : admissible (value a b) μ m) (hw : admissible (value a b) μ w) (q : ℝ) :
    (b < a → ((m ace heir q = true ∧ w heir ace q = true) ↔ m ace heir q = true)) ∧
    (a < b → ((m ace heir q = true ∧ w heir ace q = true) ↔ w heir ace q = true)) := by
  have hA : m ace heir q = true ↔ 2 * a + μ ≤ a + b + q := by
    simpa [value, ace, heir] using (selected_iff ..).mp (hm ace heir q)
  have hH : w heir ace q = true ↔ 2 * b + μ ≤ a + b + q := by
    simpa [value, ace, heir, add_comm a b] using (selected_iff ..).mp (hw heir ace q)
  constructor
  · intro hab
    exact ⟨And.left, fun h ↦ ⟨h, hH.mpr (higher_holds_veto hab.le (hA.mp h))⟩⟩
  · intro hab
    exact ⟨And.right, fun h ↦ ⟨hA.mpr (higher_holds_veto hab.le (hH.mp h)), h⟩⟩

theorem twoSided_marriage_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {v : Kind → ℝ} {rules : Strategy × Strategy}
    (h₁ : admissible v μ rules.1) (h₂ : admissible v μ rules.2)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (i j : Kind) :
    P {q | rules.1 i j q = true ∧ rules.2 j i q = true} =
      ENNReal.ofReal (tail f |v i - v j|) := by
  rw [admissible_rules_eq h₂ h₁]
  exact selected_marriage_probability h₁ hd hf hn i j

theorem twoSided_firstMass_eq_marriage_probability {P : Measure ℝ} {μ : ℝ} {f : ℝ → ℝ}
    {v p : Kind → ℝ} {rules : Strategy × Strategy}
    (h₁ : admissible v μ rules.1) (h₂ : admissible v μ rules.2)
    (hd : HasQualityDensity P μ f) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (i j : Kind) :
    firstMass p v (tail f) i j =
      p i * p j * (P {q | rules.1 i j q = true ∧ rules.2 j i q = true}).toReal := by
  rw [admissible_rules_eq h₂ h₁]
  exact firstMass_eq_marriage_probability h₁ hd hf hn i j

/-- Proposition 1 with the actual law of quality draws and the feasible final table. -/
theorem selected_equilibrium_distribution {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable (fun q : ℝ => q) P) {f : ℝ → ℝ} (hf : Integrable f)
    (hn : ∀ t, 0 ≤ f t)
    (hd : HasQualityDensity P (∫ q : ℝ, q ∂P) f) (v p : Kind → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    let μ := ∫ q : ℝ, q ∂P
    ∃! s : Strategy, equilibrium v μ s ∧ admissible v μ s ∧
      (∀ i j, P {q | s i j q = true ∧ s j i q = true} =
        ENNReal.ofReal (tail f |v i - v j|)) ∧
      (∀ i j, firstMass p v (tail f) i j =
        p i * p j * (P {q | s i j q = true ∧ s j i q = true}).toReal) ∧
      (∀ i j, ∀ᵐ q ∂P, v i + v j + q ≠ 2 * v i + μ ∧ v i + v j + q ≠ 2 * v j + μ) ∧
      (∀ i, 0 ≤ p i - ∑ j, firstMass p v (tail f) i j ∧
        p i - ∑ j, firstMass p v (tail f) i j = p i - ∑ j, firstMass p v (tail f) j i) ∧
      (∀ i, (∑ j, finalMass p v (tail f) i j) = p i ∧ (∑ j, finalMass p v (tail f) j i) = p i) ∧
      (∀ i j, 0 ≤ finalMass p v (tail f) i j) ∧
      (∑ i, ∑ j, finalMass p v (tail f) i j) = 1 ∧
      (∫ t : ℝ, t ∂centeredQuality P μ) = 0 := by
  dsimp only
  obtain ⟨s, hs, hu⟩ := existsUnique_equilibrium v (∫ q : ℝ, q ∂P)
  have htable := final_tail_distribution (v := v) hp hsum hf hn (quality_density_integral hd hf hn)
  refine ⟨s, ⟨hs.1, hs.2, selected_marriage_probability hs.2 hd hf hn,
    firstMass_eq_marriage_probability hs.2 hd hf hn, quality_no_payoff_ties hd v,
    ?_, fun i => ⟨final_row p v (tail f) i, final_column p v (tail f) i⟩,
    htable.1, htable.2, centeredQuality_mean P hP⟩, ?_⟩
  · intro i
    exact ⟨remaining_nonneg (v := v) hp hsum (fun t => (tail_mem_unitInterval hf hn (quality_density_integral hd hf hn) t).2) i,
      remaining_balance p v (tail f) i⟩
  · intro t ht
    exact hu t ⟨ht.1, ht.2.1⟩

theorem value_scale (a b c : ℝ) (i : Kind) :
    value (c * a) (c * b) i = c * value a b i := by
  rcases i with ⟨(_|_), (_|_)⟩ <;> simp [value, mul_add]

/-- Rescaling both contributions and centered quality by a positive constant preserves votes. -/
theorem selected_vote_scale {a b c μ ν : ℝ} (hc : 0 < c) {s r : Strategy}
    (hs : admissible (value a b) μ s) (hr : admissible (value (c * a) (c * b)) ν r)
    (i j : Kind) (q : ℝ) :
    r i j (ν + c * (q - μ)) = s i j q := by
  have h1 := (selected_iff ..).1 (hs i j q)
  have h2 := (selected_iff ..).1 (hr i j (ν + c * (q - μ)))
  simp only [value_scale] at h2
  have hscaled :
      2 * (c * value a b i) + ν ≤ c * value a b i + c * value a b j + (ν + c * (q - μ)) ↔
        2 * value a b i + μ ≤ value a b i + value a b j + q := by
    have hmul := mul_le_mul_iff_of_pos_left (b := 2 * value a b i + μ)
      (c := value a b i + value a b j + q) hc
    constructor
    · intro h
      apply hmul.mp
      linarith
    · intro h
      have hscaled := hmul.mpr h
      linarith
  rw [hscaled, ← h1] at h2
  cases h : r i j (ν + c * (q - μ)) <;> cases h' : s i j q <;> simp_all

end MatchingDoors
