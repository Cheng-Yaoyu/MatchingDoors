module

public import MatchingDoors.Accounting
public import MatchingDoors.Probability

/-! # Same-background recovery below the crossing (Appendix B.4) -/

@[expose] public section

open MeasureTheory Set

namespace MatchingDoors

private theorem mixed_origin_below_integral {f : ℝ → ℝ} {k d x a c b : ℝ}
    (hf : Integrable f) (ha : a ≤ b) (hc : c ≤ b) :
    IntervalIntegrable (fun t ↦ x * f (b - t) - d * f (t + b)) volume a c ∧
      mixed k d x (tail f) b c b - mixed k d x (tail f) b a b =
        2 * ∫ t in a..c, (x * f (b - t) - d * f (t + b)) := by
  have hleft : IntervalIntegrable (fun t ↦ f (b - t)) volume a c := by
    simpa using (hf.intervalIntegrable (a := b - a) (b := b - c)).comp_sub_left b
  have hright : IntervalIntegrable (fun t ↦ f (t + b)) volume a c := by
    simpa using (hf.intervalIntegrable (a := a + b) (b := c + b)).comp_add_right b
  refine ⟨(hleft.const_mul x).sub (hright.const_mul d), ?_⟩
  rw [intervalIntegral.integral_sub (hleft.const_mul x) (hright.const_mul d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_add_right,
    ← tail_sub hf, ← tail_sub hf]
  simp only [mixed, abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hc), neg_sub]
  ring

/-- When `θ ≤ 1`, a density nonincreasing on the nonnegative half-line makes the
same-background share rise weakly as the education price falls on `[0, b]`. A
strictly decreasing density gives strict recovery. -/
theorem same_origin_market_below_of_antitone_density {p : Kind → ℝ} {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : Integrable f) (hfpos : ∀ t ∈ Ici 0, 0 ≤ f t)
    (hanti : AntitoneOn f (Ici 0)) (hx : 0 < p ace * p heir)
    (hθ : (p both * p neither) / (p ace * p heir) ≤ 1) :
    AntitoneOn (fun a ↦ 1 - mixedShare Prod.snd p (value a b) (tail f)) (Icc 0 b) ∧
      (StrictAntiOn f (Ici 0) →
        StrictAntiOn (fun a ↦ 1 - mixedShare Prod.snd p (value a b) (tail f)) (Icc 0 b)) := by
  have hw : p both * p neither ≤ p ace * p heir := by
    simpa using (div_le_iff₀ hx).mp hθ
  have hchange {a c : ℝ} (ha : a ∈ Icc 0 b) (hc : c ∈ Icc 0 b) :=
    mixed_origin_below_integral (k := p both * p ace + p heir * p neither)
      (d := p both * p neither) (x := p ace * p heir) hf ha.2 hc.2
  constructor
  · intro a ha c hc hac
    have hi : 0 ≤ ∫ t in a..c,
        (p ace * p heir) * f (b - t) - (p both * p neither) * f (t + b) := by
      apply intervalIntegral.integral_nonneg hac
      intro t ht
      have ht₁ : b - t ∈ Ici 0 := sub_nonneg.mpr (ht.2.trans hc.2)
      have ht₂ : t + b ∈ Ici 0 := add_nonneg (ha.1.trans ht.1) hb
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hw (hfpos _ ht₂)).trans
        (mul_le_mul_of_nonneg_left (hanti ht₁ ht₂ (by linarith [ha.1, ht.1])) hx.le))
    dsimp only
    rw [mixed_origin p (tail f) ha.1 hb, mixed_origin p (tail f) hc.1 hb]
    linarith only [(hchange ha hc).2, hi]
  · intro hstrict a ha c hc hac
    have hi : 0 < ∫ t in a..c,
        (p ace * p heir) * f (b - t) - (p both * p neither) * f (t + b) := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (hchange ha hc).1 _ hac
      intro t ht
      have ht₁ : b - t ∈ Ici 0 := sub_nonneg.mpr (ht.2.le.trans hc.2)
      have ht₂ : t + b ∈ Ici 0 := add_nonneg (ha.1.trans ht.1.le) hb
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hw (hfpos _ ht₂)).trans_lt
        (mul_lt_mul_of_pos_left (hstrict ht₁ ht₂ (by linarith [ha.1, ht.1])) hx))
    dsimp only
    rw [mixed_origin p (tail f) ha.1 hb, mixed_origin p (tail f) hc.1 hb]
    linarith only [(hchange ha hc).2, hi]

end MatchingDoors
