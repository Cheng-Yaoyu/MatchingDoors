module

public import MatchingDoors.FeasiblePrices
public import MatchingDoors.Probability

/-! # Survival and feasible prices under Assumption 1 -/

@[expose] public section

open MeasureTheory Set

namespace MatchingDoors

/-- On a closed interval with continuous density, survival has one-sided derivatives
at the endpoints. -/
theorem hasDerivWithinAt_tail_Icc {f : ℝ → ℝ} {l r t : ℝ} (hf : Integrable f)
    (hc : ContinuousOn f (Icc l r)) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (tail f) (-f t) (Icc l r) t := by
  let : Fact (t ∈ Icc l r) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (hf.intervalIntegrable : IntervalIntegrable f volume l t)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht) (s := Icc l r)
  apply (h.const_sub (tail f l)).congr
  · intro x _
    change tail f x = tail f l - ∫ v in l..x, f v
    linarith [tail_sub hf l x]
  · change tail f t = tail f l - ∫ v in l..t, f v
    linarith [tail_sub hf l t]

/-- At interior cutoffs the same assumptions give an ordinary two-sided derivative. -/
theorem hasDerivAt_tail_of_mem_Ioo {f : ℝ → ℝ} {l r t : ℝ} (hf : Integrable f)
    (hc : ContinuousOn f (Icc l r)) (ht : t ∈ Ioo l r) :
    HasDerivAt (tail f) (-f t) t :=
  (hasDerivWithinAt_tail_Icc hf hc (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- If the upper price bound exceeds `b`, the exchange share has its unique feasible
maximum at `b`. -/
theorem exchange_peak_of_density {f : ℝ → ℝ} {b A x : ℝ}
    (hf : Integrable f) (hp : ∀ t ∈ Icc 0 (A + b), 0 < f t)
    (hb : 0 < b) (hA : b < A) (hx : 0 < x) :
    b ∈ Icc 0 A ∧ ∀ a ∈ Icc 0 A, a ≠ b → exchange x (tail f) a b < exchange x (tail f) b b := by
  simpa only [min_eq_left hA.le] using exchange_unique_feasible_max hx hb (hb.trans hA).le
    (tail_strictAntiOn hf fun t ht ↦ hp t (Ioo_subset_Icc_self ht))

/-- Proposition 2(i). The exchange share rises with price up to the crossing
and falls with price above it on the feasible interval. -/
theorem exchange_monotonicity_of_density {p : Kind → ℝ} {f : ℝ → ℝ} {b A : ℝ}
    (hf : Integrable f) (hpos : ∀ t ∈ Ioo 0 (A + b), 0 < f t)
    (hb : 0 < b) (hA : b ≤ A) (hp : ∀ i, 0 < p i) :
    let X := fun a ↦ exchange (p ace * p heir) (tail f) a b
    StrictMonoOn X (Icc 0 b) ∧ StrictAntiOn X (Icc b A) := by
  have hS := tail_strictAntiOn hf hpos
  have hx := mul_pos (hp ace) (hp heir)
  have hgap {a : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) : |a - b| ∈ Icc 0 (A + b) :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  constructor
  · intro a ha c hc hac
    exact exchange_below hS hx hc.2 hac (hgap ha.1 (ha.2.trans hA)) (hgap hc.1 (hc.2.trans hA))
  · intro a ha c hc hac
    exact exchange_above hS hx ha.1 hac (hgap (hb.le.trans ha.1) ha.2) (hgap (hb.le.trans hc.1) hc.2)

/-- Proposition 4(i). The same-origin share increases strictly with the education
price on the upper branch, for every positive vector of type shares. -/
theorem strictMonoOn_sameOriginShare_of_density {p : Kind → ℝ} {f : ℝ → ℝ} {b A : ℝ}
    (hp : ∀ i, 0 < p i) (hb : 0 < b) (hf : Integrable f)
    (hpos : ∀ t ∈ Ioo 0 (A + b), 0 < f t) :
    StrictMonoOn (fun a ↦ 1 - mixedShare Prod.snd p (value a b) (tail f)) (Icc b A) := by
  intro a ha c hc hac
  dsimp only
  rw [mixed_origin p _ (hb.le.trans ha.1) hb.le, mixed_origin p _ (hb.le.trans hc.1) hb.le]
  apply sub_lt_sub_left
  apply origin_mixed_above (tail_strictAntiOn hf hpos) _ ha.1 hac
    (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _)) <;>
    constructor <;> linarith [ha.1, ha.2, hc.1, hc.2]

/-- The reflected prices in Proposition 2(iii) are both feasible exactly when their
distance from `b` is at most `min b (A - b)`. -/
theorem feasible_reflected_prices {b A d : ℝ} (hd : 0 ≤ d) :
    (b - d ∈ Icc 0 A ∧ b + d ∈ Icc 0 A) ↔ d ≤ min b (A - b) := by
  simp only [mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end MatchingDoors
