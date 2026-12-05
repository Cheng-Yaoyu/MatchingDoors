module

public import MatchingDoors.UtilityModel

/-! # The exchange share and ratio under general utility

The threshold derivatives give the exchange-share comparison in Proposition 5(iii).
Under assumption A1, Proposition 6(i) follows by comparing the two acceptance
probabilities for any positive, strictly decreasing survival function.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MatchingDoors

theorem exchangeThreshold_of_le (u : ℝ → ℝ) (w : ℝ) {a b : ℝ} (h : a ≤ b) :
    exchangeThreshold u w b a = u (2 * w + 2 * b) - u (2 * w + a + b) := by
  rw [exchangeThreshold, utilityCutoff, max_eq_right (add_le_add_right h w)]
  congr 2 <;> ring

theorem exchangeThreshold_of_ge (u : ℝ → ℝ) (w : ℝ) {a b : ℝ} (h : b ≤ a) :
    exchangeThreshold u w b a = u (2 * w + 2 * a) - u (2 * w + a + b) := by
  rw [exchangeThreshold, utilityCutoff, max_eq_left (add_le_add_right h w)]
  congr 2 <;> ring

theorem diagonalThreshold_of_nonneg (u : ℝ → ℝ) (w : ℝ) {a b : ℝ} (h : 0 ≤ a + b) :
    diagonalThreshold u w b a = u (2 * (w + a + b)) - u (2 * w + a + b) := by
  rw [diagonalThreshold, utilityCutoff, max_eq_left (by linarith)]
  congr 2
  ring

theorem hasDerivAt_exchangeThreshold_above {u : ℝ → ℝ} {w b a : ℝ} (hab : b < a)
    (h₁ : DifferentiableAt ℝ u (2 * w + 2 * a)) (h₂ : DifferentiableAt ℝ u (2 * w + a + b)) :
    HasDerivAt (exchangeThreshold u w b)
      (2 * deriv u (2 * w + 2 * a) - deriv u (2 * w + a + b)) a := by
  apply (hasDerivAt_utility_upper h₁.hasDerivAt h₂.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hab] with t ht
  exact exchangeThreshold_of_ge u w ht.le

theorem hasDerivAt_exchangeThreshold_below {u : ℝ → ℝ} {w b a : ℝ} (hab : a < b)
    (h : DifferentiableAt ℝ u (2 * w + a + b)) :
    HasDerivAt (exchangeThreshold u w b) (-deriv u (2 * w + a + b)) a := by
  apply (hasDerivAt_utility_lower h.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hab] with t ht
  exact exchangeThreshold_of_le u w ht.le

theorem hasDerivAt_diagonalThreshold {u : ℝ → ℝ} {w b a : ℝ} (hab : 0 < a + b)
    (h₁ : DifferentiableAt ℝ u (2 * (w + a + b))) (h₂ : DifferentiableAt ℝ u (2 * w + a + b)) :
    HasDerivAt (diagonalThreshold u w b)
      (2 * deriv u (2 * (w + a + b)) - deriv u (2 * w + a + b)) a := by
  have hA : HasDerivAt (fun t : ℝ ↦ 2 * (w + t + b)) 2 a := by
    simpa using ((((hasDerivAt_id a).const_add w).add_const b).const_mul 2)
  have hB : HasDerivAt (fun t : ℝ ↦ 2 * w + t + b) 1 a := by
    simpa using (((hasDerivAt_id a).const_add (2 * w)).add_const b)
  have hC : HasDerivAt (fun t ↦ u (2 * (w + t + b)) - u (2 * w + t + b))
      (2 * deriv u (2 * (w + a + b)) - deriv u (2 * w + a + b)) a := by
    simpa [Function.comp_def, Pi.sub_def, mul_comm] using
      (h₁.hasDerivAt.comp a hA).sub (h₂.hasDerivAt.comp a hB)
  apply hC.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -b < a by linarith)] with t ht
  exact diagonalThreshold_of_nonneg u w (by linarith)

theorem utility_exchange_deriv_neg_iff {u S f : ℝ → ℝ} {a b w k : ℝ} (hab : b < a)
    (hk : 0 < k) (h₁ : DifferentiableAt ℝ u (2 * w + 2 * a))
    (h₂ : DifferentiableAt ℝ u (2 * w + a + b))
    (hS : HasDerivAt S (-f (exchangeThreshold u w b a)) (exchangeThreshold u w b a))
    (hf : 0 < f (exchangeThreshold u w b a)) :
    deriv (fun t ↦ k * S (exchangeThreshold u w b t)) a < 0 ↔
      deriv u (2 * w + a + b) < 2 * deriv u (2 * w + 2 * a) := by
  have h := ((hS.comp a (hasDerivAt_exchangeThreshold_above hab h₁ h₂)).const_mul k).deriv
  change deriv (fun t ↦ k * (S ∘ exchangeThreshold u w b) t) a < 0 ↔ _
  rw [h]
  exact utility_upper_sign hk hf

/-- Proposition 5(iii). Reversing the strict marginal-utility comparison gives
a strictly positive derivative of the exchange share. -/
theorem utility_exchange_deriv_pos_of_lt {u S f : ℝ → ℝ} {a b w k : ℝ} (hab : b < a)
    (hk : 0 < k) (h₁ : DifferentiableAt ℝ u (2 * w + 2 * a))
    (h₂ : DifferentiableAt ℝ u (2 * w + a + b))
    (hS : HasDerivAt S (-f (exchangeThreshold u w b a)) (exchangeThreshold u w b a))
    (hf : 0 < f (exchangeThreshold u w b a))
    (h : 2 * deriv u (2 * w + 2 * a) < deriv u (2 * w + a + b)) :
    0 < deriv (fun t ↦ k * S (exchangeThreshold u w b t)) a := by
  change 0 < deriv (fun t ↦ k * (S ∘ exchangeThreshold u w b) t) a
  rw [((hS.comp a (hasDerivAt_exchangeThreshold_above hab h₁ h₂)).const_mul k).deriv]
  exact mul_pos hk (mul_pos_of_neg_of_neg (neg_neg_of_pos hf) (sub_neg.mpr h))

theorem monotoneOn_diagonalThreshold {u : ℝ → ℝ} {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hc : ConcaveOn ℝ (Ioi 0) u) (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2 * x)) :
    MonotoneOn (diagonalThreshold u w b) (Ici 0) := by
  have hh (a : ℝ) (ha : 0 ≤ a) := hasDerivAt_diagonalThreshold (w := w) (by linarith : 0 < a + b)
    (hd _ (show 0 < 2 * (w + a + b) by linarith)) (hd _ (show 0 < 2 * w + a + b by linarith))
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hh t (interior_subset ht)).hasDerivWithinAt)
  exact fun t ht ↦ concave_double_sign hc hd hA hw (interior_subset ht) hb.le

/-- The exchange ratio increases strictly on `[0, b]` under assumption A1
(Proposition 6(i)). -/
theorem strictMonoOn_utilityRatio_below {u S : ℝ → ℝ} {w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hu : StrictMonoOn u (Ioi 0)) (hc : ConcaveOn ℝ (Ioi 0) u)
    (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2 * x))
    (hS : StrictAnti S) (hpos : ∀ t, 0 < S t) : StrictMonoOn (fun a ↦ utilityRatio u S w a b) (Icc 0 b) := by
  intro x hx y hy hxy
  have hE := utility_below hu hS (show 0 < w + x by linarith [hx.1])
    (add_lt_add_right hxy w) (add_le_add_right hy.2 w)
  have hD := hS.antitone (monotoneOn_diagonalThreshold hw hb hc hd hA hx.1 hy.1 hxy.le)
  exact (div_lt_div_of_pos_right hE (hpos _)).trans_le
    (div_le_div_of_nonneg_left (hpos _).le (hpos _) hD)

/-- Under assumption A1 and strict concavity, the exchange share decreases strictly
with the degree price on the upper branch (Proposition 5(iii)). -/
theorem strictAntiOn_utility_exchange_above {u S : ℝ → ℝ} {w b k : ℝ}
    (hw : 0 < w) (hb : 0 < b) (hk : 0 < k) (hS : StrictAnti S)
    (hc : StrictConcaveOn ℝ (Ioi 0) u) (hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ u x)
    (hA : ∀ x : ℝ, 0 < x → deriv u x ≤ 2 * deriv u (2 * x)) :
    StrictAntiOn (fun a ↦ k * S (exchangeThreshold u w b a)) (Ici b) := by
  let T := fun t ↦ u (2 * w + 2 * t) - u (2 * w + t + b)
  have hh (t : ℝ) (ht : b ≤ t) : HasDerivAt T
      (2 * deriv u (2 * w + 2 * t) - deriv u (2 * w + t + b)) t :=
    hasDerivAt_utility_upper (hd _ (show 0 < 2 * w + 2 * t by linarith)).hasDerivAt
      (hd _ (show 0 < 2 * w + t + b by linarith)).hasDerivAt
  have hm : StrictMonoOn T (Ici b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici b)
      (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact sub_pos.mpr (strictConcave_upper_sign hc hd hA hw (hb.le.trans (interior_subset ht)) hb.le)
  intro x hx y hy hxy
  dsimp only
  rw [exchangeThreshold_of_ge u w hx, exchangeThreshold_of_ge u w hy]
  exact mul_lt_mul_of_pos_left (hS (hm hx hy hxy)) hk

end MatchingDoors
