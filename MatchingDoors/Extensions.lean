module

public import MatchingDoors.Examples
public import MatchingDoors.NormalHazard
public import MatchingDoors.UtilityModel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Nonlinear utility and gender-specific values (Appendix B.5–B.6) -/

@[expose] public section

namespace MatchingDoors

/-- A positive affine slope rescales the linear threshold; the intercept cancels. -/
theorem affine_utility_cutoff (slope c v z : ℝ) :
    utilityCutoff (fun I => slope * I + c) v z = slope * |v - z| := by
  rcases le_total v z with h | h
  · rw [utilityCutoff, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [utilityCutoff, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem affine_utility_ratio (S : ℝ → ℝ) (slope c w : ℝ) {a b : ℝ}
    (h : 0 ≤ a + b) :
    utilityRatio (fun I => slope * I + c) S w a b =
      ratio (fun t => S (slope * t)) a b := by
  unfold utilityRatio exchangeThreshold diagonalThreshold ratio
  rw [affine_utility_cutoff, affine_utility_cutoff,
    show (w + a) - (w + b) = a - b by ring, show w + a + b - w = a + b by ring,
    abs_of_nonneg h]

open MeasureTheory ProbabilityTheory in
/-- Doubling the Gaussian density at zero preserves its distribution but changes its
pointwise value at the exchange cutoff zero. -/
noncomputable def modifiedNormalDensity (x : ℝ) : ℝ :=
  if x = 0 then 2 * gaussianPDFReal 0 1 x else gaussianPDFReal 0 1 x

open MeasureTheory ProbabilityTheory in
theorem modified_normal_density_ae :
    modifiedNormalDensity =ᵐ[volume] gaussianPDFReal 0 1 := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  simp [modifiedNormalDensity, hx]

open MeasureTheory ProbabilityTheory in
/-- Changing the Gaussian density at zero preserves its survival function and changes
the density value there. -/
theorem density_version_counterexample :
    Measurable modifiedNormalDensity ∧ Integrable modifiedNormalDensity ∧
      (∫ x, modifiedNormalDensity x) = 1 ∧
      (∀ x, 0 < modifiedNormalDensity x) ∧ (∀ x, 0 < tail modifiedNormalDensity x) ∧
      ¬ HasDerivAt (tail modifiedNormalDensity) (-modifiedNormalDensity 0) 0 := by
  have sameTail : tail modifiedNormalDensity = normalTail := by
    funext x
    exact integral_congr_ae (ae_restrict_of_ae modified_normal_density_ae)
  refine ⟨?_, (integrable_gaussianPDFReal 0 1).congr modified_normal_density_ae.symm,
    ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_singleton (0 : ℝ))
      (measurable_const.mul (measurable_gaussianPDFReal 0 1)) (measurable_gaussianPDFReal 0 1)
  · rw [integral_congr_ae modified_normal_density_ae]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  · intro x
    have hp := gaussianPDFReal_pos 0 1 x one_ne_zero
    unfold modifiedNormalDensity
    split <;> positivity
  · simpa [sameTail] using normalTail_pos
  · rw [sameTail]
    intro h
    have h' := h.unique (hasDerivAt_normalTail 0)
    simp [modifiedNormalDensity] at h'
    linarith [gaussianPDFReal_pos 0 1 (0 : ℝ) one_ne_zero]

/-- Constant relative curvature utility, used on strictly positive household incomes. -/
noncomputable def crra (γ I : ℝ) : ℝ :=
  if γ = 1 then Real.log I else I ^ (1 - γ) / (1 - γ)

theorem crra_hasDerivAt (γ : ℝ) {I : ℝ} (hI : 0 < I) :
    HasDerivAt (crra γ) (I ^ (-γ)) I := by
  by_cases hγ : γ = 1
  · subst γ
    rw [show crra 1 = Real.log by funext x; simp [crra], Real.rpow_neg_one]
    exact Real.hasDerivAt_log hI.ne'
  · have hd := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hI.ne')).div_const (1 - γ)
    have hn : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    rw [show 1 - γ - 1 = -γ by ring, mul_div_cancel_left₀ _ hn] at hd
    rw [show crra γ = fun x => x ^ (1 - γ) / (1 - γ) by funext x; simp [crra, hγ]]
    exact hd

theorem crra_strictMonoOn (γ : ℝ) : StrictMonoOn (crra γ) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (crra_hasDerivAt γ hx).continuousAt.continuousWithinAt
  · intro x hx
    have h : 0 < x := interior_subset hx
    rw [(crra_hasDerivAt γ h).deriv]
    exact Real.rpow_pos_of_pos h _

theorem crra_strictConcaveOn {γ : ℝ} (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (crra γ) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (crra_hasDerivAt γ hx).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have h₁ : 0 < x := interior_subset hx
    have h₂ : 0 < y := interior_subset hy
    rw [(crra_hasDerivAt γ h₁).deriv, (crra_hasDerivAt γ h₂).deriv]
    exact Real.rpow_lt_rpow_of_neg h₁ hxy (neg_lt_zero.mpr hγ)

/-- For this utility family, A1 at any positive income is equivalent to curvature at most one. -/
theorem crra_a1_iff {γ I : ℝ} (hI : 0 < I) :
    deriv (crra γ) I ≤ 2 * deriv (crra γ) (2 * I) ↔ γ ≤ 1 := by
  rw [(crra_hasDerivAt γ hI).deriv, (crra_hasDerivAt γ (by positivity : 0 < 2 * I)).deriv,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hI.le, ← mul_assoc,
    le_mul_iff_one_le_left (Real.rpow_pos_of_pos hI _)]
  have h : (2 : ℝ) * 2 ^ (-γ) = 2 ^ (1 + -γ) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [h]
  nth_rw 1 [← Real.rpow_zero (2 : ℝ)]
  rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro hγ <;> linarith

/-- At curvature three the three exchange thresholds are ordered independently of the quality tail. -/
theorem crra_three_exchange_cutoffs :
    let T := fun a : ℝ => utilityCutoff (crra 3) (1/10 + a) (1/10 + 1/2)
    T (1/2) < T 6 ∧ T 6 < T 1 := by
  dsimp only
  simp [utilityCutoff, crra, show (3 : ℝ) ≠ 1 by norm_num,
    show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg_ofNat]
  norm_num

/-- Counterexample to an unconditional upper-branch monotonicity claim for exchange marriages. -/
theorem crra_three_exchange_reversal {S : ℝ → ℝ} (hS : StrictAnti S) :
    let X := fun a : ℝ => (1/8) * S (utilityCutoff (crra 3) (1/10 + a) (1/10 + 1/2))
    X 1 < X 6 ∧ X 6 < X (1/2) := by
  constructor
  · exact mul_lt_mul_of_pos_left (hS crra_three_exchange_cutoffs.2) (by norm_num)
  · exact mul_lt_mul_of_pos_left (hS crra_three_exchange_cutoffs.1) (by norm_num)

/-- Binding first-round cutoff when each second-round outside option uses an own-type partner. -/
def genderCutoff (a bM bF : ℝ) (i j : Kind) : ℝ :=
  max (value a bF i - value a bF j) (value a bM j - value a bM i)

theorem gender_acceptance_iff (a bM bF q : ℝ) (i j : Kind) :
    (value a bF i - value a bF j ≤ q ∧ value a bM j - value a bM i ≤ q) ↔
      genderCutoff a bM bF i j ≤ q := by
  rw [genderCutoff, max_le_iff]

theorem gender_exchange_cutoffs (a bM bF : ℝ) :
    genderCutoff a bM bF (false,true) (true,false) = max (bF - a) (a - bM) ∧
    genderCutoff a bM bF (true,false) (false,true) = max (a - bF) (bM - a) := by
  simp [genderCutoff, value]

/-- The cutoff difference depends only on the husband's and wife's origins. -/
theorem gender_cutoff_difference (a bM bF : ℝ) (i j : Kind) :
    genderCutoff a bM bF j i = genderCutoff a bM bF i j +
      (bM - bF) * ((if i.2 then 1 else 0) - (if j.2 then 1 else 0)) := by
  let d := (bM - bF) * ((if i.2 then 1 else 0) - (if j.2 then 1 else 0))
  have h : value a bM i - value a bF i - (value a bM j - value a bF j) = d := by
    rcases i with ⟨ei, oi⟩
    rcases j with ⟨ej, oj⟩
    cases oi <;> cases oj <;> simp [d, value]
  unfold genderCutoff
  change _ = _ + d
  rw [← max_add_add_right]
  rw [show value a bF j - value a bF i = value a bM j - value a bM i + d by linarith,
    show value a bM i - value a bM j = value a bF i - value a bF j + d by linarith]
  exact max_comm _ _

theorem gender_exchange_gap (a bM bF : ℝ) :
    genderCutoff a bM bF (true,false) (false,true) =
      genderCutoff a bM bF (false,true) (true,false) + (bM - bF) := by
  simpa using gender_cutoff_difference a bM bF (false,true) (true,false)

theorem gender_exchange_negative {a bM bF : ℝ} (hF : bF < a) (hM : a < bM) :
    genderCutoff a bM bF (false,true) (true,false) < 0 := by
  rw [(gender_exchange_cutoffs a bM bF).1, max_lt_iff]
  exact ⟨sub_neg.mpr hF, sub_neg.mpr hM⟩

/-- Joint first-round mass with the husband's type first and the wife's type second. -/
def genderFirstMass (p : Kind → ℝ) (S : ℝ → ℝ) (a bM bF : ℝ) (i j : Kind) : ℝ :=
  p i * p j * S (genderCutoff a bM bF i j)

theorem gender_first_round_order {p : Kind → ℝ} {S : ℝ → ℝ} {a bM bF : ℝ}
    (hS : StrictAnti S) (hb : bF < bM) {i j : Kind}
    (hi : i.2 = true) (hj : j.2 = false) (hpi : 0 < p i) (hpj : 0 < p j) :
    genderFirstMass p S a bM bF j i < genderFirstMass p S a bM bF i j := by
  have h := gender_cutoff_difference a bM bF i j
  simp [hi, hj] at h
  unfold genderFirstMass
  rw [mul_comm (p j) (p i)]
  exact mul_lt_mul_of_pos_left (hS (by linarith)) (mul_pos hpi hpj)

theorem gender_exchange_first_round {p : Kind → ℝ} {S : ℝ → ℝ} {a bM bF : ℝ}
    (hS : StrictAnti S) (hb : bF < bM) (hH : 0 < p (false,true)) (hA : 0 < p (true,false)) :
    genderFirstMass p S a bM bF (true,false) (false,true) <
      genderFirstMass p S a bM bF (false,true) (true,false) :=
  gender_first_round_order hS hb rfl rfl hH hA

/-- Exact directional odds under the fixed own-type continuation values in B.6. -/
theorem gender_exchange_directional_odds {p : Kind → ℝ} {S : ℝ → ℝ} {a bM bF : ℝ}
    (hH : p (false,true) ≠ 0) (hA : p (true,false) ≠ 0) :
    genderFirstMass p S a bM bF (false,true) (true,false) /
      genderFirstMass p S a bM bF (true,false) (false,true) =
    S (max (bF - a) (a - bM)) / S (max (a - bF) (bM - a)) := by
  rw [genderFirstMass, genderFirstMass, (gender_exchange_cutoffs a bM bF).1,
    (gender_exchange_cutoffs a bM bF).2, mul_comm (p (true,false)) (p (false,true)),
    mul_div_mul_left _ _ (mul_ne_zero hH hA)]

/-- In B.6 a high-origin type has more single women than single men after round one.
    The same-type second-round clearing rule of the symmetric model cannot apply. -/
theorem gender_remaining_imbalance {p : Kind → ℝ} {S : ℝ → ℝ} {a bM bF : ℝ}
    (hS : StrictAnti S) (hb : bF < bM) (hp : ∀ i, 0 < p i)
    {i : Kind} (hi : i.2 = true) :
    p i - ∑ j, genderFirstMass p S a bM bF i j <
      p i - ∑ j, genderFirstMass p S a bM bF j i := by
  apply sub_lt_sub_left
  apply Finset.sum_lt_sum
  · intro j _
    cases ho : j.2
    · exact (gender_first_round_order hS hb hi ho (hp _) (hp _)).le
    · have h := gender_cutoff_difference a bM bF i j
      simp [hi, ho] at h
      simp [genderFirstMass, h, mul_comm (p i) (p j)]
  · exact ⟨(true,false), Finset.mem_univ _,
      gender_first_round_order hS hb hi rfl (hp _) (hp _)⟩

/-- Even allowing some agents to remain single, any second-round matches restricted to
own type cannot alter the first-round directional comparison. -/
theorem gender_exchange_order_if_second_round_own_type {p : Kind → ℝ} {S : ℝ → ℝ}
    {a bM bF : ℝ} (hS : StrictAnti S) (hb : bF < bM) (hH : 0 < p (false,true))
    (hA : 0 < p (true,false)) (second : Kind → Kind → ℝ)
    (hsecond : ∀ i j, i ≠ j → second i j = 0) :
    genderFirstMass p S a bM bF (true,false) (false,true) + second (true,false) (false,true) <
      genderFirstMass p S a bM bF (false,true) (true,false) + second (false,true) (true,false) := by
  simpa [hsecond _ _ (by decide : (true,false) ≠ (false,true)),
    hsecond _ _ (by decide : (false,true) ≠ (true,false))] using
      gender_exchange_first_round hS hb hH hA (a := a)

/-- No common diagonal mass can absorb both sexes' remaining mass of every type. -/
theorem gender_no_own_type_completion {p : Kind → ℝ} {S : ℝ → ℝ} {a bM bF : ℝ}
    (hS : StrictAnti S) (hb : bF < bM) (hp : ∀ i, 0 < p i) :
    ¬ ∃ second : Kind → ℝ, ∀ i,
      second i = p i - (∑ j, genderFirstMass p S a bM bF i j) ∧
      second i = p i - (∑ j, genderFirstMass p S a bM bF j i) := by
  rintro ⟨second, hs⟩
  have h := gender_remaining_imbalance hS hb hp (a := a) (i := (false,true)) rfl
  exact h.ne ((hs (false,true)).1.symm.trans (hs (false,true)).2)

/-- After exhausting own-type matches, the total unmatched mass of a type is the
absolute difference of its two remaining masses. -/
theorem gender_unmatched_type (m f : ℝ) :
    (m - min m f) + (f - min m f) = |m - f| := by
  rcases le_total m f with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Lomax density above the lower bound of centered quality. -/
noncomputable def lomaxDensity (x : ℝ) : ℝ := 24 / (x + 3)^4

theorem lomax_tail_derivative {x : ℝ} (hx : -1 ≤ x) :
    HasDerivAt lomaxTail (-lomaxDensity x) x := by
  have h : x + 3 ≠ 0 := by linarith
  have hd := ((hasDerivAt_const x (2 : ℝ)).div ((hasDerivAt_id x).add_const 3) h).pow 3
  convert hd using 1
  · ext t
    simp [lomaxTail]
  · change -(24 / (x + 3)^4) = 3 * (2 / (x + 3))^2 * ((0 * (x + 3) - 2 * 1) / (x + 3)^2)
    field_simp
    ring

theorem lomax_hazard {x : ℝ} (hx : -1 ≤ x) :
    hazard lomaxTail lomaxDensity x = 3 / (x + 3) := by
  have h : x + 3 ≠ 0 := by linarith
  unfold hazard lomaxTail lomaxDensity
  field_simp
  ring

theorem lomax_decreasing_hazard : StrictAntiOn (hazard lomaxTail lomaxDensity) (Set.Ici (-1)) := by
  intro x hx y hy h
  rw [lomax_hazard hx, lomax_hazard hy]
  exact div_lt_div_of_pos_left (by norm_num) (by
    have hx' : -1 ≤ x := hx
    linarith) (by linarith)

/-- The centered survival function is one below the lower support point. -/
noncomputable def centeredLomaxTail (x : ℝ) : ℝ :=
  if -1 ≤ x then lomaxTail x else 1

theorem centered_lomax_tail_derivative {x : ℝ} (hx : -1 < x) :
    HasDerivAt centeredLomaxTail (-lomaxDensity x) x := by
  apply (lomax_tail_derivative hx.le).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ite_eq_left (show -1 < y from hy).le

theorem centered_lomax_hazard {x : ℝ} (hx : -1 ≤ x) :
    hazard centeredLomaxTail lomaxDensity x = 3 / (x + 3) := by
  simpa [hazard, centeredLomaxTail, hx] using lomax_hazard hx

theorem lomax_density_pos {x : ℝ} (hx : -1 ≤ x) : 0 < lomaxDensity x := by
  unfold lomaxDensity
  exact div_pos (by norm_num) (pow_pos (by linarith) _)

/-- The decreasing Lomax hazard reverses the upper-branch odds comparison. -/
theorem lomax_ratio_above {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a => ratio lomaxTail a b) (Set.Ici b) := by
  have formula (a : ℝ) (ha : b ≤ a) :
      ratio lomaxTail a b = (1 + (2 * b) / (a - b + 3))^3 := by
    unfold ratio lomaxTail
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    have h₁ : a - b + 3 ≠ 0 := by linarith
    have h₂ : a + b + 3 ≠ 0 := by linarith
    field_simp
    ring
  intro a ha c hc h
  change ratio lomaxTail c b < ratio lomaxTail a b
  rw [formula a ha, formula c hc]
  have ha' : b ≤ a := ha
  have hc' : b ≤ c := hc
  apply pow_lt_pow_left₀ _ _ (by decide : 3 ≠ 0)
  · apply add_lt_add_of_le_of_lt (le_refl (1 : ℝ))
    exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  · exact add_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))

open MeasureTheory in
/-- The mean of the nonnegative Lomax quality, computed by integrating its survival function. -/
theorem lomax_mean : (∫ y : ℝ in Set.Ioi 0, centeredLomaxTail (y - 1)) = 1 := by
  calc
    (∫ y : ℝ in Set.Ioi 0, centeredLomaxTail (y - 1)) =
        ∫ y : ℝ in Set.Ioi 0, lomaxTail (y - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have h : 0 < y := hy
      simp [centeredLomaxTail, show -1 ≤ y - 1 by linarith]
    _ = 1 := by
      let f : ℝ → ℝ := fun t => t ^ (-3 : ℝ)
      have hf : (fun y : ℝ => lomaxTail (y - 1)) = fun y => 8 * f (y + 2) := by
        ext y
        simp only [lomaxTail, f, Real.rpow_neg_ofNat, zpow_neg]
        rw [show y - 1 + 3 = y + 2 by ring, div_pow]
        norm_num [div_eq_mul_inv]
      have shift : Set.Ioi (0 : ℝ) = (fun y : ℝ => y + 2) ⁻¹' Set.Ioi (2 : ℝ) := by
        ext y
        simp
      have emb : MeasurableEmbedding (fun y : ℝ => y + 2) :=
        (Homeomorph.addRight (2 : ℝ)).isClosedEmbedding.measurableEmbedding
      rw [hf, integral_const_mul, shift, ← emb.setIntegral_map, map_add_right_eq_self]
      change 8 * (∫ t : ℝ in Set.Ioi 2, t ^ (-3 : ℝ)) = 1
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      norm_num [Real.rpow_neg_ofNat]

end MatchingDoors
