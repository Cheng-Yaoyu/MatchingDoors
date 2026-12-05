module

public import MatchingDoors.CurvatureEndpoint
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Rational enclosures for the logarithmic utility threshold

For positive incomes `Y ≤ U`, set `t = (U - Y) / (U + Y)`. The finite series for
`log ((1+t)/(1-t))` has positive terms. Mathlib bounds its omitted terms by
a geometric series. The formulas below evaluate both bounds exactly over rationals.
-/

@[expose] public section

open scoped BigOperators

namespace MatchingDoors.NormalBounds

/-- Positivity and ordering of the income endpoints ensure the log series converges. -/
def validLogRatio (u y : ℚ) : Bool := decide (0 < y ∧ y ≤ u ∧ u < 2 * y)

def logSeries {K : Type*} [Field K] (t : K) : K :=
  2 * ∑ i ∈ Finset.range 12, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : K)

def logError {K : Type*} [Field K] (t : K) : K :=
  2 * t ^ 25 / (1 - t ^ 2)

def logRatioRaw (u y : ℚ) : Bounds :=
  let t := (u - y) / (u + y)
  let p := logSeries t
  ⟨p, p + logError t⟩

private theorem logSeries_cast (t : ℚ) : ((logSeries t : ℚ) : ℝ) = logSeries (t : ℝ) := by
  unfold logSeries
  push_cast
  rfl

private theorem logError_cast (t : ℚ) : ((logError t : ℚ) : ℝ) = logError (t : ℝ) := by
  unfold logError
  push_cast
  rfl

theorem logRatioRaw_sound {u y : ℚ} (h : validLogRatio u y = true) :
    (logRatioRaw u y).Holds (Real.log (u : ℝ) - Real.log (y : ℝ)) := by
  rw [validLogRatio, decide_eq_true_eq] at h
  have hy : 0 < (y : ℝ) := by exact_mod_cast h.1
  have hyu : (y : ℝ) ≤ u := Rat.cast_le.mpr h.2.1
  have hu : 0 < (u : ℝ) := hy.trans_le hyu
  let t := ((u : ℝ) - y) / ((u : ℝ) + y)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyu) (by positivity)
  have ht₁ : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have he : (1 + t) / (1 - t) = (u : ℝ) / y := by
    dsimp [t]
    have hd : (u : ℝ) + y ≠ 0 := by positivity
    have he : 1 - ((u : ℝ) - y) / ((u : ℝ) + y) ≠ 0 := by
      exact (sub_pos.mpr ht₁).ne'
    field_simp [hy.ne']
    ring
  have hl := Real.sum_range_le_log_div ht₀ ht₁ 12
  have hh := Real.log_div_le_sum_range_add ht₀ ht₁ 12
  rw [he, Real.log_div hu.ne' hy.ne'] at hl hh
  unfold Bounds.Holds logRatioRaw
  rw [Rat.cast_add, logSeries_cast, logError_cast]
  push_cast
  change logSeries t ≤ _ ∧ _ ≤ logSeries t + logError t
  constructor
  · unfold logSeries
    push_cast
    linarith only [hl]
  · unfold logSeries logError
    push_cast
    norm_num at hh
    -- `norm_num` leaves the finite sum intact.
    linarith only [hh, show 2 * t ^ 25 / (1 - t ^ 2) =
                             2 * (t ^ 25 / (1 - t ^ 2)) by ring]

/-- Bounds rounded outward to a fixed denominator for the endpoint arithmetic. -/
def logRatioBounds (u y : ℚ) : Bounds := (logRatioRaw u y).snap

theorem logRatioBounds_sound {u y : ℚ} (h : validLogRatio u y = true) :
    (logRatioBounds u y).Holds (Real.log (u : ℝ) - Real.log (y : ℝ)) :=
  Bounds.holds_snap (logRatioRaw_sound h)

end MatchingDoors.NormalBounds
