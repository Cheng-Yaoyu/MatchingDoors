module

public import MatchingDoors.Market
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Comparative statics at regular points of the survival function

The derivative hypotheses are local to the relevant cutoffs.
-/

@[expose] public section

namespace MatchingDoors

/-- Hazard of a quality distribution at a cutoff. -/
noncomputable def hazard (S f : ℝ → ℝ) (t : ℝ) : ℝ := f t / S t

theorem hasDerivAt_gap_above {a b : ℝ} (h : b < a) :
    HasDerivAt (fun t => |t-b|) 1 a := by
  convert! (hasDerivAt_abs_pos (sub_pos.mpr h)).comp a ((hasDerivAt_id a).sub_const b) using 1
  simp

theorem hasDerivAt_gap_below {a b : ℝ} (h : a < b) :
    HasDerivAt (fun t => |t-b|) (-1) a := by
  convert! (hasDerivAt_abs_neg (sub_neg.mpr h)).comp a ((hasDerivAt_id a).sub_const b) using 1
  simp

/-- Log of the relative acceptance rate for any two differentiable threshold schedules. -/
theorem hasDerivAt_log_ratio {S f X D : ℝ → ℝ} {a x d : ℝ}
    (hX : HasDerivAt X x a) (hD : HasDerivAt D d a)
    (hsX : HasDerivAt S (-f (X a)) (X a)) (hsD : HasDerivAt S (-f (D a)) (D a))
    (hpX : S (X a) ≠ 0) (hpD : S (D a) ≠ 0) :
    HasDerivAt (fun t => Real.log (S (X t) / S (D t)))
      (hazard S f (D a) * d - hazard S f (X a) * x) a := by
  convert! (((hsX.comp a hX).div (hsD.comp a hD) hpD).log (div_ne_zero hpX hpD)) using 1
  simp only [hazard, Function.comp_apply, Pi.div_apply]
  field_simp [hpX, hpD]
  ring

/-- The derivative of the log exchange ratio on either branch in Proposition 3. -/
theorem hasDerivAt_linear_log_ratio {S f : ℝ → ℝ} {a b g : ℝ}
    (hg : HasDerivAt (fun t => |t-b|) g a)
    (hx : HasDerivAt S (-f |a-b|) |a-b|) (hd : HasDerivAt S (-f (a+b)) (a+b))
    (px : S |a-b| ≠ 0) (pd : S (a+b) ≠ 0) :
    HasDerivAt (fun t => Real.log (ratio S t b))
      (hazard S f (a+b) - hazard S f |a-b| * g) a := by
  simpa [ratio] using hasDerivAt_log_ratio (f := f) hg ((hasDerivAt_id a).add_const b) hx hd px pd

theorem hazard_sign_above (hD hX : ℝ) : 0 < hD - hX * 1 ↔ hX < hD := by
  simp

theorem hazard_sign_below {hD hX : ℝ} (hd : 0 < hD) (hx : 0 < hX) :
    0 < hD - hX * (-1) := by linarith

/-- The derivative of the mixed share with a fixed background gap or a changing education
gap (Appendix B.4). -/
theorem hasDerivAt_mixed {S f r : ℝ → ℝ} {a b k d x dr g : ℝ}
    (hr : HasDerivAt r dr a) (hg : HasDerivAt (fun t => |t-b|) g a)
    (hsr : HasDerivAt S (-f (r a)) (r a))
    (hsd : HasDerivAt S (-f (a+b)) (a+b)) (hsx : HasDerivAt S (-f |a-b|) |a-b|) :
    HasDerivAt (fun t => mixed k d x S (r t) t b)
      (-2 * (k * f (r a) * dr + d * f (a+b) + x * f |a-b| * g)) a := by
  have h₁ := (hsr.comp a hr).const_mul k
  have h₂ := (hsd.comp a ((hasDerivAt_id a).add_const b)).const_mul d
  have h₃ := (hsx.comp a hg).const_mul x
  convert! (((h₁.add h₂).add h₃).const_mul 2) using 1
  ring

theorem origin_sign_above {d x fd fx : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hfd : 0 < fd) (hfx : 0 < fx) : -2 * (d * fd + x * fx) < 0 := by
  have := mul_pos hd hfd
  have := mul_pos hx hfx
  linarith

theorem origin_sign_below {x d fx fd : ℝ} (hx : 0 < x) (hf : 0 < fd) :
    2 * (x * fx - d * fd) < 0 ↔ fx / fd < d / x := by
  rw [div_lt_div_iff₀ hf hx]
  constructor <;> intro h <;> nlinarith

theorem education_sign_below (k d x fr fd fx : ℝ) :
    0 < -2 * (k * fr + d * fd - x * fx) ↔ k * fr + d * fd < x * fx := by
  constructor <;> intro h <;> linarith

/-- As the price falls above the crossing, both changing gaps shrink and the mixed-origin share rises. -/
theorem origin_mixed_above {S : ℝ → ℝ} {L : Set ℝ} (hS : StrictAntiOn S L)
    {a c b d x : ℝ} (k : ℝ) (hb : b ≤ a) (h : a < c) (hd : 0 < d) (hx : 0 < x)
    (ha₁ : a+b ∈ L) (hc₁ : c+b ∈ L) (ha₂ : a-b ∈ L) (hc₂ : c-b ∈ L) :
    mixed k d x S b c b < mixed k d x S b a b := by
  have h₁ := mul_lt_mul_of_pos_left (hS ha₁ hc₁ (by linarith)) hd
  have h₂ := mul_lt_mul_of_pos_left (hS ha₂ hc₂ (by linarith)) hx
  simp only [mixed, abs_of_nonneg (by linarith : 0 ≤ c-b), abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

end MatchingDoors
