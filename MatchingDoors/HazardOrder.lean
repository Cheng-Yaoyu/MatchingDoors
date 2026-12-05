module

public import MatchingDoors.Probability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Hazard ordering without pointwise smoothness -/

open MeasureTheory Set

@[expose] public section

namespace MatchingDoors

private theorem tail_absolutelyContinuous {f : ℝ → ℝ} (hf : Integrable f) (a c : ℝ) :
    AbsolutelyContinuousOnInterval (tail f) a c := by
  have h := hf.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc (a := a) (b := c))
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => tail f a) a c :=
    (LipschitzWith.const (tail f a) : LipschitzWith 0 (fun _ : ℝ => tail f a))
      |>.lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hconst.sub h).congr
  intro t _
  change tail f a - (∫ v in a..t, f v) = tail f t
  linarith [tail_sub hf a t]

private theorem ae_hasDerivAt_tail {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ t, HasDerivAt (tail f) (-f t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with t ht
  have he : (fun x => tail f 0 - ∫ v in 0..x, f v) = tail f := by
    funext x
    linarith [tail_sub hf 0 x]
  simpa only [he] using (ht 0).const_sub (tail f 0)

/-- The cumulative hazard equals the decline in log survival. The density may be
discontinuous. Its integrability makes survival absolutely continuous. -/
theorem tail_log_integral {f : ℝ → ℝ} (hf : Integrable f) {a c : ℝ}
    (hp : ∀ t ∈ uIcc a c, 0 < tail f t) :
    IntervalIntegrable (hazard (tail f) f) volume a c ∧
      (∫ t in a..c, hazard (tail f) f t) = Real.log (tail f a) - Real.log (tail f c) := by
  have htail := tail_absolutelyContinuous hf a c
  obtain ⟨l, hl, hmin⟩ :=
    isCompact_uIcc.exists_isMinOn ⟨a, left_mem_uIcc⟩ htail.continuousOn
  obtain ⟨r, hr, hmax⟩ :=
    isCompact_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩ htail.continuousOn
  have hlog : ContDiffOn ℝ 1 Real.log (Icc (tail f l) (tail f r)) :=
    Real.contDiffOn_log.mono fun t ht => mem_compl_singleton_iff.mpr
      ((hp l hl).trans_le ht.1).ne'
  obtain ⟨K, hK⟩ := hlog.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hAC : AbsolutelyContinuousOnInterval (fun t => Real.log (tail f t)) a c :=
    hK.comp_absolutelyContinuousOnInterval (fun _ ht => ⟨hmin ht, hmax ht⟩) htail
  have hae : ∀ᵐ t, t ∈ uIcc a c →
      -deriv (fun x => Real.log (tail f x)) t = hazard (tail f) f t := by
    filter_upwards [ae_hasDerivAt_tail hf] with t ht hmem
    rw [(ht.log (hp t hmem).ne').deriv, hazard, neg_div, neg_neg]
  have hneg := hAC.intervalIntegrable_deriv.neg
  have heq : ∀ᵐ t, t ∈ uIoc a c →
      -deriv (fun x => Real.log (tail f x)) t = hazard (tail f) f t :=
    hae.mono fun _ h ht => h (uIoc_subset_uIcc ht)
  refine ⟨hneg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 heq), ?_⟩
  rw [← intervalIntegral.integral_congr_ae heq, intervalIntegral.integral_neg,
    hAC.integral_deriv_eq_sub, neg_sub]

/-- The log acceptance ratio changes by the integral of the hazard difference between
the two cutoffs. This formula includes the crossing itself as an interval endpoint. -/
theorem tail_log_ratio_change {f : ℝ → ℝ} (hf : Integrable f) {a c b L : ℝ}
    (ha : b ≤ a) (hac : a ≤ c) (hb : 0 ≤ b) (hL : c + b ≤ L)
    (hp : ∀ t ∈ Icc 0 L, 0 < tail f t) :
    IntervalIntegrable (fun t => hazard (tail f) f (t + b) - hazard (tail f) f (t - b))
      volume a c ∧
      (∫ t in a..c, (hazard (tail f) f (t + b) - hazard (tail f) f (t - b))) =
        Real.log (ratio (tail f) c b) - Real.log (ratio (tail f) a b) := by
  have hine₁ : Icc (a - b) (c - b) ⊆ Icc 0 L := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hine₂ : Icc (a + b) (c + b) ⊆ Icc 0 L := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₁ := tail_log_integral hf (fun t ht =>
    hp t (hine₁ (uIcc_of_le (sub_le_sub_right hac b) ▸ ht)))
  have h₂ := tail_log_integral hf (fun t ht =>
    hp t (hine₂ (uIcc_of_le (add_le_add_left hac b) ▸ ht)))
  have hi₁ : IntervalIntegrable (fun t => hazard (tail f) f (t - b)) volume a c := by
    rw [← sub_add_cancel a b, ← sub_add_cancel c b]
    exact h₁.1.comp_sub_right b
  have hi₂ : IntervalIntegrable (fun t => hazard (tail f) f (t + b)) volume a c := by
    simpa using h₂.1.comp_add_right b
  refine ⟨hi₂.sub hi₁, ?_⟩
  rw [intervalIntegral.integral_sub hi₂ hi₁, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_sub_right, h₁.2, h₂.2]
  simp only [ratio, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr (ha.trans hac))]
  rw [Real.log_div (hp _ (hine₁ ⟨sub_le_sub_right hac b, le_rfl⟩)).ne'
      (hp _ (hine₂ ⟨add_le_add_left hac b, le_rfl⟩)).ne',
    Real.log_div (hp _ (hine₁ ⟨le_rfl, sub_le_sub_right hac b⟩)).ne'
      (hp _ (hine₂ ⟨le_rfl, add_le_add_left hac b⟩)).ne']
  ring

/-- Above the crossing, a fixed-order comparison between the two hazards orders the
acceptance ratio, even for a density with jumps. Strict comparisons give strict ordering. -/
theorem tail_ratio_above_of_hazard_order {f : ℝ → ℝ} (hf : Integrable f) {b L : ℝ}
    (hb : 0 ≤ b) (hp : ∀ t ∈ Icc 0 L, 0 < tail f t) :
    let I := Icc b (L - b)
    let h := hazard (tail f) f
    let R := fun a => ratio (tail f) a b
    ((∀ t ∈ I, h (t - b) ≤ h (t + b)) → MonotoneOn R I) ∧
    ((∀ t ∈ I, h (t + b) ≤ h (t - b)) → AntitoneOn R I) ∧
    ((∀ t ∈ I, h (t - b) < h (t + b)) → StrictMonoOn R I) ∧
    ((∀ t ∈ I, h (t + b) < h (t - b)) → StrictAntiOn R I) := by
  dsimp only
  have hpos t (ht : t ∈ Icc b (L - b)) : 0 < ratio (tail f) t b := by
    rw [ratio, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact div_pos (hp _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hp _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsub {a c : ℝ} (ha : a ∈ Icc b (L - b)) (hc : c ∈ Icc b (L - b)) :
      Icc a c ⊆ Icc b (L - b) :=
    fun _ ht => ⟨ha.1.trans ht.1, ht.2.trans hc.2⟩
  have hchange {a c : ℝ} (ha : a ∈ Icc b (L - b)) (hc : c ∈ Icc b (L - b)) (hac : a ≤ c) :=
    tail_log_ratio_change hf ha.1 hac hb (by linarith [hc.2]) hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h a ha c hc hac
    apply (Real.log_le_log_iff (hpos a ha) (hpos c hc)).mp
    apply sub_nonneg.mp
    rw [← (hchange ha hc hac).2]
    exact intervalIntegral.integral_nonneg hac fun t ht => sub_nonneg.mpr (h t (hsub ha hc ht))
  · intro h a ha c hc hac
    apply (Real.log_le_log_iff (hpos c hc) (hpos a ha)).mp
    apply sub_nonpos.mp
    rw [← (hchange ha hc hac).2]
    apply neg_nonneg.mp
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hac fun t ht =>
      neg_nonneg.mpr (sub_nonpos.mpr (h t (hsub ha hc ht)))
  · intro h a ha c hc hac
    apply (Real.log_lt_log_iff (hpos a ha) (hpos c hc)).mp
    apply sub_pos.mp
    rw [← (hchange ha hc hac.le).2]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hchange ha hc hac.le).1
      (fun t ht => sub_pos.mpr (h t (hsub ha hc (Ioo_subset_Icc_self ht)))) hac
  · intro h a ha c hc hac
    apply (Real.log_lt_log_iff (hpos c hc) (hpos a ha)).mp
    apply sub_neg.mp
    rw [← (hchange ha hc hac.le).2]
    apply neg_pos.mp
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hchange ha hc hac.le).1.neg
      (fun t ht => neg_pos.mpr (sub_neg.mpr (h t (hsub ha hc (Ioo_subset_Icc_self ht))))) hac

/-- Increasing and decreasing hazard rates give the respective monotonicity of the
acceptance ratio. The overall density is integrable and positive on the interior of
the cutoff range, where the right endpoint still has positive survival. -/
theorem tail_ratio_of_monotone_hazard {f : ℝ → ℝ} (hf : Integrable f) {b L : ℝ}
    (hb : 0 ≤ b) (hfpos : ∀ t ∈ Ioo 0 L, 0 < f t) (hL : 0 < tail f L) :
    let I := Icc b (L - b)
    let h := hazard (tail f) f
    let R := fun a => ratio (tail f) a b
    (MonotoneOn h (Icc 0 L) → MonotoneOn R I) ∧
    (AntitoneOn h (Icc 0 L) → AntitoneOn R I) ∧
    (0 < b → StrictMonoOn h (Icc 0 L) → StrictMonoOn R I) ∧
    (0 < b → StrictAntiOn h (Icc 0 L) → StrictAntiOn R I) := by
  dsimp only
  have hp t (ht : t ∈ Icc 0 L) : 0 < tail f t :=
    hL.trans_le ((tail_strictAntiOn hf hfpos).antitoneOn ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2)
  have hleft t (ht : t ∈ Icc b (L - b)) : t - b ∈ Icc 0 L :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hright t (ht : t ∈ Icc b (L - b)) : t + b ∈ Icc 0 L :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hMono, hAnti, hStrictMono, hStrictAnti⟩ := tail_ratio_above_of_hazard_order hf hb hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun h => hMono (fun t ht => h (hleft t ht) (hright t ht) (by linarith))
  · exact fun h => hAnti (fun t ht => h (hleft t ht) (hright t ht) (by linarith))
  · exact fun hb' h => hStrictMono (fun t ht => h (hleft t ht) (hright t ht) (by linarith))
  · exact fun hb' h => hStrictAnti (fun t ht => h (hleft t ht) (hright t ht) (by linarith))

end MatchingDoors
