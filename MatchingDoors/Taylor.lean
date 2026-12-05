module

public import MatchingDoors.NormalBounds

/-! # Verified Taylor envelopes for standard normal probabilities

Coefficients of degree 2k are (-1) ^ k / (2 ^ k k!). Truncation at 14 gives the
upper envelope and truncation at 15 gives the lower envelope. The polynomial
identities below are checked exactly in the ordered field of real numbers.
-/

@[expose] public section

namespace MatchingDoors.NormalBounds

/-- Taylor coefficients of the Gaussian kernel. -/
def upper : Terms :=
  [(0, 1 / 1), (2, -1 / 2), (4, 1 / 8),
   (6, -1 / 48), (8, 1 / 384), (10, -1 / 3840),
   (12, 1 / 46080), (14, -1 / 645120), (16, 1 / 10321920),
   (18, -1 / 185794560), (20, 1 / 3715891200), (22, -1 / 81749606400),
   (24, 1 / 1961990553600), (26, -1 / 51011754393600), (28, 1 / 1428329123020800)]

private theorem upper_residual (t : ℝ) :
    evalTerms t (diffTerms upper) + t * evalTerms t upper =
      t ^ 29 / 1428329123020800 := by
  norm_num [diffTerms, upper, evalTerms]
  ring

/-- Taylor coefficients of the Gaussian kernel. -/
def lower : Terms :=
  [(0, 1 / 1), (2, -1 / 2), (4, 1 / 8),
   (6, -1 / 48), (8, 1 / 384), (10, -1 / 3840),
   (12, 1 / 46080), (14, -1 / 645120), (16, 1 / 10321920),
   (18, -1 / 185794560), (20, 1 / 3715891200), (22, -1 / 81749606400),
   (24, 1 / 1961990553600), (26, -1 / 51011754393600), (28, 1 / 1428329123020800),
   (30, -1 / 42849873690624000)]

private theorem lower_residual (t : ℝ) :
    evalTerms t (diffTerms lower) + t * evalTerms t lower =
      -1 * t ^ 31 / 42849873690624000 := by
  norm_num [diffTerms, lower, evalTerms]
  ring

theorem taylor_sandwich (x : ℝ) (hx : 0 ≤ x) :
    evalTerms x lower ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) ∧
    Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ evalTerms x upper := by
  apply kernel_sandwich (lo := lower) (hi := upper) _ _ _ _ hx
  · norm_num [lower, evalTerms]
  · norm_num [upper, evalTerms]
  · intro t ht
    rw [lower_residual]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg ht _)) (by norm_num)
  · intro t ht
    rw [upper_residual]
    positivity

/-- A reusable tail certificate. Its numeric premises are computations over rationals. -/
theorem normalTail_enclose {q l u : ℚ} (hq : 0 ≤ q)
    (hl₀ : 0 ≤ evalTerms q (primTerms lower))
    (hl : l ≤ 1 / 2 - (3989422805 / 10000000000) * evalTerms q (primTerms upper))
    (hu : 1 / 2 - (3989422803 / 10000000000) * evalTerms q (primTerms lower) ≤ u) :
    (l : ℝ) ≤ normalTail q ∧ normalTail q ≤ (u : ℝ) := by
  have hs := integral_sandwich taylor_sandwich (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq)
  have h₀ : (0 : ℝ) ≤ evalTerms (q : ℝ) (primTerms lower) := by
    rw [← eval_cast]
    exact_mod_cast hl₀
  have h₁ : (l : ℝ) ≤ 1 / 2 - 0.3989422805 * evalTerms (q : ℝ) (primTerms upper) := by
    rw [← eval_cast]
    have h : (l : ℝ) ≤
        ((1 / 2 - (3989422805 / 10000000000) * evalTerms q (primTerms upper) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hl
    push_cast at h
    norm_num at h ⊢
    exact h
  have h₂ : 1 / 2 - 0.3989422803 * evalTerms (q : ℝ) (primTerms lower) ≤ (u : ℝ) := by
    rw [← eval_cast]
    have h :
        ((1 / 2 - (3989422803 / 10000000000) * evalTerms q (primTerms lower) : ℚ) : ℝ) ≤
          (u : ℝ) :=
      Rat.cast_le.mpr hu
    push_cast at h
    norm_num at h ⊢
    exact h
  have up := mul_le_mul normalFactor_bounds.2 hs.2 (h₀.trans hs.1) (by norm_num)
  have hf : (0 : ℝ) ≤ normalFactor :=
    (by norm_num : (0 : ℝ) ≤ 0.3989422803).trans normalFactor_bounds.1
  have low := mul_le_mul normalFactor_bounds.1 hs.1 h₀ hf
  rw [normalTail_integral]
  constructor <;> linarith

end MatchingDoors.NormalBounds
