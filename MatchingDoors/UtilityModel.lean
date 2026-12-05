module

public import MatchingDoors.Utility

/-! # Thresholds and relative odds with general utility -/

@[expose] public section

namespace MatchingDoors

/-- The threshold for an Ace and an Heir when each has base income `w`. -/
def exchangeThreshold (u : ℝ → ℝ) (w b a : ℝ) : ℝ :=
  utilityCutoff u (w + a) (w + b)

/-- The threshold for Both and Neither. -/
def diagonalThreshold (u : ℝ → ℝ) (w b a : ℝ) : ℝ :=
  utilityCutoff u (w + a + b) w

/-- Relative acceptance after dividing by the corresponding random matching odds. -/
noncomputable def utilityRatio (u S : ℝ → ℝ) (w a b : ℝ) : ℝ :=
  S (exchangeThreshold u w b a) / S (diagonalThreshold u w b a)

end MatchingDoors
