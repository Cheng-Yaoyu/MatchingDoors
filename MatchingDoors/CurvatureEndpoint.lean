module

public import MatchingDoors.Intervals
public import MatchingDoors.NormalHazard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Rational certificates for CRRA endpoint quantities -/

@[expose] public section

open ProbabilityTheory

namespace MatchingDoors.NormalBounds

/-- Round outward to a grid with denominator \(10^{10}\). -/
def Bounds.snap (B : Bounds) : Bounds :=
  ⟨(⌊B.lo * 10000000000⌋ : ℚ) / 10000000000,
    (⌈B.hi * 10000000000⌉ : ℚ) / 10000000000⟩

theorem Bounds.holds_snap {B : Bounds} {x : ℝ} (h : B.Holds x) : B.snap.Holds x := by
  have hlo : B.snap.lo ≤ B.lo := by
    exact (div_le_iff₀ (by norm_num : (0 : ℚ) < 10000000000)).2 (Int.floor_le _)
  have hhi : B.hi ≤ B.snap.hi := by
    exact (le_div_iff₀ (by norm_num : (0 : ℚ) < 10000000000)).2 (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr hlo).trans h.1, h.2.trans (Rat.cast_le.mpr hhi)⟩

def densityBounds (q : ℚ) : Bounds :=
  ⟨(3989422803 / 10000000000) * evalTerms q lower,
    (3989422805 / 10000000000) * evalTerms q upper⟩

private theorem densityBounds_holds {q : ℚ} (hq : 0 ≤ q) (hlo : 0 ≤ evalTerms q lower) :
    (densityBounds q).Holds (gaussianPDFReal 0 1 q) := by
  have hq' : (0 : ℝ) ≤ q := Rat.cast_nonneg.mpr hq
  have hkernel := taylor_sandwich q hq'
  have hlo' : (0 : ℝ) ≤ evalTerms (q : ℝ) lower := by
    rw [← eval_cast]
    exact Rat.cast_nonneg.mpr hlo
  have hf : 0 ≤ normalFactor :=
    (by norm_num : (0 : ℝ) ≤ 0.3989422803).trans normalFactor_bounds.1
  have hleft := mul_le_mul normalFactor_bounds.1 hkernel.1 hlo' hf
  have hright := mul_le_mul normalFactor_bounds.2 hkernel.2 (Real.exp_pos _).le
    (by norm_num : (0 : ℝ) ≤ 0.3989422805)
  rw [Bounds.Holds, densityBounds, normal_density]
  constructor
  · push_cast
    rw [eval_cast]
    convert hleft using 1
    norm_num
  · push_cast
    rw [eval_cast]
    convert hright using 1
    norm_num

def validHazardPoint (q : ℚ) : Bool :=
  decide (0 ≤ q ∧ 0 ≤ evalTerms q (primTerms lower) ∧ 0 ≤ evalTerms q lower ∧
    0 < (tailBounds q).lo)

def hazardPoint (q : ℚ) : Bounds :=
  ((densityBounds q).div (tailBounds q)).snap

private theorem hazardPoint_sound {q : ℚ} (h : validHazardPoint q = true) :
    (hazardPoint q).Holds (hazard normalTail (gaussianPDFReal 0 1) q) := by
  simp only [validHazardPoint, decide_eq_true_eq] at h
  exact Bounds.holds_snap (Bounds.holds_div (densityBounds_holds h.1 h.2.2.1)
    (tailBounds_holds h.1 h.2.1) (mul_nonneg (by norm_num) h.2.2.1) h.2.2.2)

/-- A rational enclosure of the normal hazard over a cutoff interval. -/
def hazardRange (T : Bounds) : Bounds :=
  ⟨(hazardPoint T.lo).lo, (hazardPoint T.hi).hi⟩

def validHazardRange (T : Bounds) : Bool :=
  validHazardPoint T.lo && validHazardPoint T.hi

theorem hazardRange_sound {T : Bounds} {t : ℝ} (hT : T.Holds t)
    (h : validHazardRange T = true) :
    (hazardRange T).Holds (hazard normalTail (gaussianPDFReal 0 1) t) := by
  simp only [validHazardRange, Bool.and_eq_true] at h
  exact ⟨(hazardPoint_sound h.1).1.trans (strictMono_normalHazard.monotone hT.1),
    (strictMono_normalHazard.monotone hT.2).trans (hazardPoint_sound h.2).2⟩

def bisectPow (q target : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo, hi)
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then (lo, hi)
    else
      let mid := (lo + hi) / 2
      if mid ^ q ≤ target then bisectPow q target fuel mid hi
      else bisectPow q target fuel lo mid

/-- Enclose a rational power using a binary search over candidate numerators. -/
def powRange (x : ℚ) (p q : ℕ) : Bounds :=
  if p = 0 then Bounds.point 1
  else
    let scale : ℕ := 10000000000
    let target := x.num.toNat ^ p * scale ^ q / x.den ^ p
    let hi := max scale (⌈x * scale⌉ : ℤ).toNat + 1
    let (a, b) := bisectPow q target (hi.log2 + 1) 0 hi
    ⟨(a : ℚ) / scale, (b : ℚ) / scale⟩

def validPowRange (x : ℚ) (p q : ℕ) : Bool :=
  let B := powRange x p q
  decide (0 < x ∧ 0 < q ∧ 0 ≤ B.lo ∧ B.lo ^ q ≤ x ^ p ∧ x ^ p ≤ B.hi ^ q ∧ 0 ≤ B.hi)

theorem powRange_sound {x : ℚ} {p q : ℕ} (h : validPowRange x p q = true) :
    (powRange x p q).Holds ((x : ℝ) ^ ((p : ℝ) / q)) := by
  simp only [validPowRange, decide_eq_true_eq] at h
  have hx : (0 : ℝ) < x := Rat.cast_pos.mpr h.1
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne'
  have hpow : (((x : ℝ) ^ ((p : ℝ) / q)) ^ q) = (x : ℝ) ^ p := by
    rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ hq, Real.rpow_natCast]
  have hB₁ : (0 : ℝ) ≤ (powRange x p q).lo := Rat.cast_nonneg.mpr h.2.2.1
  have hB₂ : (0 : ℝ) ≤ (powRange x p q).hi := Rat.cast_nonneg.mpr h.2.2.2.2.2
  have hr := (Real.rpow_pos_of_pos hx ((p : ℝ) / q)).le
  constructor
  · apply (pow_le_pow_iff_left₀ hB₁ hr h.2.1.ne').mp
    rw [hpow]
    exact_mod_cast h.2.2.2.1
  · apply (pow_le_pow_iff_left₀ hr hB₂ h.2.1.ne').mp
    rw [hpow]
    exact_mod_cast h.2.2.2.2.1

end MatchingDoors.NormalBounds
