module

public import MatchingDoors.PriceRange
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The exchange peak with price-dependent type shares

At equal prices, the Ace–Heir share has different derivatives on the two sides.
The product of the two type shares determines whether the peak persists.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace MatchingDoors

private theorem exchange_derivatives_at_crossing {p S : ℝ → ℝ} {b dp d : ℝ}
    (hp : HasDerivAt p dp b) (hS : HasDerivWithinAt S (-d) (Ici 0) 0)
    (hp₀ : 0 < p b) (hS₀ : 0 < S 0) :
    let X := fun a ↦ exchange (p a) S a b
    HasDerivWithinAt X (X b * (dp / p b - d / S 0)) (Ici b) b ∧
      HasDerivWithinAt X (X b * (dp / p b + d / S 0)) (Iic b) b := by
  have hR : HasDerivWithinAt (fun a : ℝ ↦ |a - b|) 1 (Ici b) b :=
    ((hasDerivAt_id b).sub_const b).hasDerivWithinAt.congr_of_mem
      (fun a ha ↦ abs_of_nonneg (sub_nonneg.mpr ha)) self_mem_Ici
  have hL : HasDerivWithinAt (fun a : ℝ ↦ |a - b|) (-1) (Iic b) b := by
    apply ((hasDerivAt_id b).sub_const b).neg.hasDerivWithinAt.congr_of_mem _ self_mem_Iic
    exact fun a ha ↦ abs_of_nonpos (sub_nonpos.mpr ha)
  have hS' : HasDerivWithinAt S (-d) (Ici 0) |b - b| := by simpa using hS
  have hmass := hp.const_mul 2
  constructor
  · have h := hmass.hasDerivWithinAt.mul (hS'.comp b hR (fun a _ ↦ abs_nonneg (a - b)))
    convert h using 1
    · rfl
    · simp [exchange]
      field_simp
      ring
  · have h := hmass.hasDerivWithinAt.mul (hS'.comp b hL (fun a _ ↦ abs_nonneg (a - b)))
    convert h using 1
    · rfl
    · simp [exchange]
      field_simp

/-- Right and left derivatives of log exchange at equal prices under Assumption 1.
Here `p` is the product of the Ace and Heir shares. -/
theorem hasDerivWithinAt_log_exchange_crossing {p f : ℝ → ℝ} {b dp L : ℝ}
    (hp : HasDerivAt p dp b) (hp₀ : 0 < p b) (hf : Integrable f) (hL : 0 < L)
    (hc : ContinuousOn f (Icc 0 L)) (hS₀ : 0 < tail f 0) :
    let X := fun a ↦ Real.log (exchange (p a) (tail f) a b)
    HasDerivWithinAt X (dp / p b - hazard (tail f) f 0) (Ici b) b ∧
      HasDerivWithinAt X (dp / p b + hazard (tail f) f 0) (Iic b) b := by
  have hS := (hasDerivWithinAt_tail_Icc hf hc (left_mem_Icc.mpr hL.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE hL)
  obtain ⟨hr, hl⟩ := exchange_derivatives_at_crossing hp hS hp₀ hS₀
  have hx : exchange (p b) (tail f) b b ≠ 0 := by
    simp [exchange, hp₀.ne', hS₀.ne']
  exact ⟨by simpa [hazard, hx] using hr.log hx, by simpa [hazard, hx] using hl.log hx⟩

private theorem lt_at_punctured_nhds_of_derivatives {X : ℝ → ℝ} {b l r : ℝ}
    (hl : HasDerivWithinAt X l (Iic b) b) (hr : HasDerivWithinAt X r (Ici b) b)
    (hl₀ : 0 < l) (hr₀ : r < 0) : ∀ᶠ a in 𝓝[≠] b, X a < X b := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp hl.Iio_of_Iic
    filter_upwards [h.eventually (Ioi_mem_nhds hl₀), self_mem_nhdsWithin] with a hpos ha
    rw [slope_comm] at hpos
    exact (slope_pos_iff_of_le (le_of_lt ha)).mp hpos
  · have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp hr.Ioi_of_Ici
    filter_upwards [h.eventually (Iio_mem_nhds hr₀), self_mem_nhdsWithin] with a hneg ha
    exact (slope_neg_iff_of_le (le_of_lt ha)).mp hneg

/-- A smaller absolute share response than the hazard at zero gives a strict local maximum. -/
theorem exchange_strict_local_peak_of_abs_lt {p S : ℝ → ℝ} {b dp d : ℝ}
    (hp : HasDerivAt p dp b) (hS : HasDerivWithinAt S (-d) (Ici 0) 0)
    (hp₀ : 0 < p b) (hS₀ : 0 < S 0) (h : |dp / p b| < d / S 0) :
    ∀ᶠ a in 𝓝[≠] b, exchange (p a) S a b < exchange (p b) S b b := by
  obtain ⟨hr, hl⟩ := exchange_derivatives_at_crossing hp hS hp₀ hS₀
  have hx : 0 < exchange (p b) S b b := by
    simpa [exchange] using mul_pos (mul_pos zero_lt_two hp₀) hS₀
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  exact lt_at_punctured_nhds_of_derivatives hl hr (mul_pos hx (by linarith))
    (mul_neg_of_pos_of_neg hx (sub_neg.mpr h₂))

/-- A local maximum requires the proportional share response to lie between the two hazard bounds. -/
theorem abs_le_of_exchange_localMax {p S : ℝ → ℝ} {b dp d : ℝ}
    (hp : HasDerivAt p dp b) (hS : HasDerivWithinAt S (-d) (Ici 0) 0)
    (hp₀ : 0 < p b) (hS₀ : 0 < S 0)
    (h : IsLocalMax (fun a ↦ exchange (p a) S a b) b) : |dp / p b| ≤ d / S 0 := by
  let X := fun a ↦ exchange (p a) S a b
  have hx : 0 < X b := by
    simpa [X, exchange] using mul_pos (mul_pos zero_lt_two hp₀) hS₀
  obtain ⟨hr, hl⟩ := exchange_derivatives_at_crossing hp hS hp₀ hS₀
  have hmax : ∀ᶠ a in 𝓝 b, X a ≤ X b := h
  have hleft : 0 ≤ X b * (dp / p b + d / S 0) := by
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp hl.Iio_of_Iic)
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha hab
    rw [slope_comm]
    exact (slope_nonneg_iff_of_le (le_of_lt hab)).mpr ha
  have hright : X b * (dp / p b - d / S 0) ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b)).mp hr.Ioi_of_Ici)
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha hab
    exact (slope_nonpos_iff_of_le (le_of_lt hab)).mpr ha
  exact abs_le.mpr ⟨by linarith [nonneg_of_mul_nonneg_right hleft hx], by
    linarith [nonpos_of_mul_nonpos_right hright hx]⟩

/-- Away from equality, the proportional response and the hazard at zero determine
whether equal prices give a local maximum. -/
theorem isLocalMax_exchange_iff_of_abs_ne {p f : ℝ → ℝ} {b dp L : ℝ}
    (hp : HasDerivAt p dp b) (hp₀ : 0 < p b) (hf : Integrable f) (hL : 0 < L)
    (hc : ContinuousOn f (Icc 0 L)) (hS₀ : 0 < tail f 0)
    (hne : |dp / p b| ≠ hazard (tail f) f 0) :
    IsLocalMax (fun a ↦ exchange (p a) (tail f) a b) b ↔ |dp / p b| < hazard (tail f) f 0 := by
  have hS := (hasDerivWithinAt_tail_Icc hf hc (left_mem_Icc.mpr hL.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE hL)
  constructor
  · intro h
    exact lt_of_le_of_ne (abs_le_of_exchange_localMax hp hS hp₀ hS₀ h) hne
  · intro h
    have hstrict := exchange_strict_local_peak_of_abs_lt hp hS hp₀ hS₀ h
    change ∀ᶠ a in 𝓝 b, exchange (p a) (tail f) a b ≤ exchange (p b) (tail f) b b
    rw [← nhdsNE_sup_pure, eventually_sup]
    exact ⟨hstrict.mono (fun _ ha ↦ ha.le), by simp⟩

end MatchingDoors
