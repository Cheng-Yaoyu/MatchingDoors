module

public import MatchingDoors.SmallCurvature

/-! # The capped curvature bound -/

@[expose] public section

open Set

namespace MatchingDoors

/-- A bound is admissible when the normal-spark exchange ratio increases strictly on
the closed price interval `[b, 3 * b]` at every curvature in `[0, c)`. The upper bound
`1` is the curvature limit in assumption A1. -/
def admissibleCRRABounds (w b σ : ℝ) : Set ℝ :=
  {c ∈ Icc 0 1 | ∀ γ ∈ Ico 0 c,
    StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
      (Icc b (3 * b))}

/-- The supremum of admissible initial curvature bounds. -/
noncomputable def cappedCRRACutoff (w b σ : ℝ) : ℝ :=
  sSup (admissibleCRRABounds w b σ)

/-- The supremum is itself an admissible bound. Each curvature strictly below it is
strictly below some admissible bound. -/
theorem capped_crra_cutoff_isGreatest (w b σ : ℝ) :
    IsGreatest (admissibleCRRABounds w b σ) (cappedCRRACutoff w b σ) := by
  have hzero : 0 ∈ admissibleCRRABounds w b σ :=
    ⟨⟨le_rfl, zero_le_one⟩, fun _ hγ ↦ (not_lt_of_ge hγ.1 hγ.2).elim⟩
  have hbounded : BddAbove (admissibleCRRABounds w b σ) := ⟨1, fun _ hc ↦ hc.1.2⟩
  have hnonempty : (admissibleCRRABounds w b σ).Nonempty := ⟨0, hzero⟩
  refine ⟨⟨⟨le_csSup hbounded hzero, csSup_le hnonempty (fun _ hc ↦ hc.1.2)⟩, ?_⟩,
    fun _ hc ↦ le_csSup hbounded hc⟩
  intro γ hγ
  obtain ⟨c, hc, hγc⟩ := exists_lt_of_lt_csSup hnonempty hγ.2
  exact hc.2 γ ⟨hγ.1, hγc⟩

theorem capped_crra_cutoff_le_one (w b σ : ℝ) : cappedCRRACutoff w b σ ≤ 1 :=
  (capped_crra_cutoff_isGreatest w b σ).1.1.2

/-- The capped bound is positive for each positive base income, background price and
normal standard deviation. -/
theorem capped_crra_cutoff_pos {w b σ : ℝ} (hw : 0 < w) (hb : 0 < b) (hσ : 0 < σ) :
    0 < cappedCRRACutoff w b σ := by
  obtain ⟨ε, hε, hmono⟩ := exists_small_curvature_normal (A := 3 * b) hw hb hσ (by linarith)
  have he : 0 < min ε 1 := lt_min hε zero_lt_one
  have hadm : min ε 1 ∈ admissibleCRRABounds w b σ :=
    ⟨⟨he.le, min_le_right _ _⟩, fun γ hγ ↦
      hmono γ hγ.1 (hγ.2.trans_le (min_le_left _ _))⟩
  exact he.trans_le ((capped_crra_cutoff_isGreatest w b σ).2 hadm)

theorem strictMonoOn_below_capped_crra_cutoff {w b σ γ : ℝ}
    (hγ : 0 ≤ γ) (hbound : γ < cappedCRRACutoff w b σ) :
    StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
      (Icc b (3 * b)) :=
  (capped_crra_cutoff_isGreatest w b σ).1.2 γ ⟨hγ, hbound⟩

/-- Failure of strict increase at one nonnegative curvature bounds the initial
curvature interval from above. -/
theorem capped_crra_cutoff_le_of_not_strictMonoOn {w b σ γ : ℝ} (hγ : 0 ≤ γ)
    (hfail : ¬ StrictMonoOn (fun a ↦ utilityRatio (crra γ) (fun x ↦ normalTail (x / σ)) w a b)
      (Icc b (3 * b))) : cappedCRRACutoff w b σ ≤ γ :=
  le_of_not_gt fun hbound ↦ hfail (strictMonoOn_below_capped_crra_cutoff hγ hbound)

end MatchingDoors
