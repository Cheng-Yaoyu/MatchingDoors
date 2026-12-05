module

public import MatchingDoors.LinearResults
public import MatchingDoors.NormalHazard
public import MatchingDoors.Numerics

/-! # Education sorting throughout the lower branch in the two numerical examples -/

@[expose] public section

open ProbabilityTheory

namespace MatchingDoors.Numerics

private theorem density_le_peak (t : ℝ) : gaussianPDFReal 0 1 t ≤ normalFactor := by
  rw [normal_density]
  conv_rhs => rw [← mul_one normalFactor]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
    (by linarith [normalFactor_bounds.1])

private theorem density_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (7 / 8 : ℝ) * normalFactor ≤ gaussianPDFReal 0 1 t := by
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ) * t ^ 2)
  rw [normal_density, mul_comm (7 / 8 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [normalFactor_bounds.1])

private theorem deriv_education (p : Shares) {a : ℝ} (ha : a < 1 / 2) :
    deriv (model .mixedEducationPct p) a = 100 *
      (2 * ((p.p10 : ℝ) * p.p01 * gaussianPDFReal 0 1 (1 / 2 - a) -
        ((p.p11 : ℝ) * p.p01 + (p.p10 : ℝ) * p.p00) * gaussianPDFReal 0 1 a -
        (p.p11 : ℝ) * p.p00 * gaussianPDFReal 0 1 (a + 1 / 2))) := by
  have h := (hasDerivAt_mixed_education_below
    (k := (p.p11 : ℝ) * p.p01 + (p.p10 : ℝ) * p.p00)
    (x := (p.p10 : ℝ) * p.p01) (d := (p.p11 : ℝ) * p.p00)
    ha (hasDerivAt_normalTail _) (hasDerivAt_normalTail _) (hasDerivAt_normalTail _)).const_mul 100
  change deriv (fun t ↦ 100 * mixed ((p.p11 : ℝ) * p.p01 + (p.p10 : ℝ) * p.p00)
    ((p.p11 : ℝ) * p.p00) ((p.p10 : ℝ) * p.p01) normalTail t t (b : ℝ)) a = _
  simpa [b] using h.deriv

/-- On the continuous lower price interval the sign is opposite in these two markets. -/
theorem education_deriv_lower {a : ℝ} (ha : 0 ≤ a) (hab : a < 1 / 2) :
    deriv (model .mixedEducationPct equalShares) a < 0 ∧
    0 < deriv (model .mixedEducationPct crossedShares) a := by
  rw [deriv_education _ hab, deriv_education _ hab]
  norm_num [equalShares, crossedShares]
  have ha₁ := density_lower (t := a) ⟨ha, hab.le⟩
  have hx₁ := density_lower (t := 1 / 2 - a) ⟨by linarith, by linarith⟩
  have hD := gaussianPDFReal_pos 0 1 (a + 1 / 2) one_ne_zero
  constructor <;> linarith [normalFactor_bounds.1, density_le_peak a,
    density_le_peak (1 / 2 - a), density_le_peak (a + 1 / 2)]

end MatchingDoors.Numerics
