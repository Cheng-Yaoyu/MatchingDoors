module

public import MatchingDoors.Extensions
public import MatchingDoors.GeneralResults
public import MatchingDoors.NormalHazard
public import Mathlib.Order.Monotone.Union

/-! # Continuum bounds for upper-branch CRRA comparative statics -/

@[expose] public section

open Set ProbabilityTheory

namespace MatchingDoors.CurvaturePanels

/-- The upper-branch cutoff, with `k = 0` for the Ace–Heir pair and `k = b` for
the Both–Neither pair. -/
noncomputable def cutoff (w b k γ a : ℝ) : ℝ :=
  crra γ (2 * (w + a + k)) - crra γ (2 * w + a + b)

noncomputable def slope (w b k γ a : ℝ) : ℝ :=
  2 * (2 * (w + a + k)) ^ (-γ) - (2 * w + a + b) ^ (-γ)

noncomputable def normalHazard : ℝ → ℝ := hazard normalTail (gaussianPDFReal 0 1)

noncomputable def curvatureRatio (w b γ a : ℝ) : ℝ :=
  utilityRatio (crra γ) normalTail w a b

private theorem hasDerivAt_vetoIncome (w k a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * (w + t + k)) 2 a := by
  simpa using ((((hasDerivAt_id a).const_add w).add_const k).const_mul 2)

private theorem hasDerivAt_jointIncome (w b a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * w + t + b) 1 a := by
  simpa using (((hasDerivAt_id a).const_add (2 * w)).add_const b)

theorem hasDerivAt_cutoff {w b k γ a : ℝ}
    (h₁ : 0 < 2 * (w + a + k)) (h₂ : 0 < 2 * w + a + b) :
    HasDerivAt (cutoff w b k γ) (slope w b k γ a) a := by
  change HasDerivAt (fun t => crra γ (2 * (w+t+k)) - crra γ (2*w+t+b)) _ a
  simpa [slope, Function.comp_def, Pi.sub_def, mul_comm] using
    (((crra_hasDerivAt γ h₁).comp a (hasDerivAt_vetoIncome w k a)).sub
      ((crra_hasDerivAt γ h₂).comp a (hasDerivAt_jointIncome w b a)))

private theorem hasDerivAt_slope {w b k γ a : ℝ}
    (h₁ : 0 < 2 * (w + a + k)) (h₂ : 0 < 2 * w + a + b) :
    HasDerivAt (slope w b k γ)
      (-γ * (4 * (2 * (w + a + k)) ^ (-γ - 1) - (2 * w + a + b) ^ (-γ - 1))) a := by
  have hA := ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl h₁.ne')).comp a
    (hasDerivAt_vetoIncome w k a)).const_mul 2
  have hB := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl h₂.ne')).comp a
    (hasDerivAt_jointIncome w b a)
  convert hA.sub hB using 1 <;> first | rfl | ring

private theorem inverse_power_bound {A B q m : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : A < 2 * B)
    (hq : 0 < q) (hqm : q ≤ m) :
    B ^ (-q) < (2 : ℝ) ^ m * A ^ (-q) := by
  have ht : (2 * B) ^ (-q) < A ^ (-q) :=
    Real.rpow_lt_rpow_of_neg hA hAB (neg_lt_zero.mpr hq)
  have hc : (2 : ℝ) ^ q * (2 * B) ^ (-q) = B ^ (-q) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
  calc
    B ^ (-q) = (2 : ℝ) ^ q * (2 * B) ^ (-q) := hc.symm
    _ < (2 : ℝ) ^ q * A ^ (-q) := mul_lt_mul_of_pos_left ht (by positivity)
    _ ≤ (2 : ℝ) ^ m * A ^ (-q) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hqm) (by positivity)

theorem slope_pos {w b k γ a : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k) (hkb : k ≤ b)
    (hg : 0 < γ) (hg1 : γ ≤ 1) (ha : b ≤ a) : 0 < slope w b k γ a := by
  unfold slope
  apply sub_pos.mpr
  simpa only [Real.rpow_one] using
    inverse_power_bound (m := 1) (by linarith : 0 < 2*(w+a+k))
      (by linarith : 0 < 2*w+a+b) (by linarith : 2*(w+a+k) < 2*(2*w+a+b)) hg hg1

theorem cutoff_strictMono {w b k γ : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k) (hkb : k ≤ b)
    (hg : 0 < γ) (hg1 : γ ≤ 1) : StrictMonoOn (cutoff w b k γ) (Ici b) := by
  have hd (a : ℝ) (ha : a ∈ Ici b) := hasDerivAt_cutoff (γ := γ)
    (by linarith [mem_Ici.mp ha] : 0 < 2*(w+a+k))
    (by linarith [mem_Ici.mp ha] : 0 < 2*w+a+b)
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici b)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    (fun a ha => slope_pos hw hb hk hkb hg hg1 (interior_subset ha))

theorem slope_strictAnti {w b k γ : ℝ} (hw : 0 < w) (hb : 0 < b) (hk : 0 ≤ k) (hkb : k ≤ b)
    (hg : 0 < γ) (hg1 : γ ≤ 1) : StrictAntiOn (slope w b k γ) (Ici b) := by
  have hd (a : ℝ) (ha : a ∈ Ici b) := hasDerivAt_slope (γ := γ)
    (by linarith [mem_Ici.mp ha] : 0 < 2*(w+a+k))
    (by linarith [mem_Ici.mp ha] : 0 < 2*w+a+b)
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici b)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
  intro a ha
  have hba : b ≤ a := interior_subset ha
  have h := inverse_power_bound (m := 2) (by linarith : 0 < 2*(w+a+k))
    (by linarith : 0 < 2*w+a+b) (by linarith : 2*(w+a+k) < 2*(2*w+a+b))
    (by linarith : 0 < γ+1) (by linarith : γ+1 ≤ 2)
  rw [show -(γ+1) = -γ-1 by ring, show (2:ℝ) ^ (2:ℝ) = 4 by norm_num] at h
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hg) (sub_pos.mpr h)

theorem cutoff_nonneg {w b k γ a : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hk : 0 ≤ k) (ha : b ≤ a) : 0 ≤ cutoff w b k γ a := by
  apply sub_nonneg.mpr
  exact (crra_strictMonoOn γ).monotoneOn (by change 0 < 2*w+a+b; linarith)
    (by change 0 < 2*(w+a+k); linarith) (by linarith)

theorem normalHazard_pos (a : ℝ) : 0 < normalHazard a :=
  div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (normalTail_pos _)

theorem ratio_eq {w b γ a : ℝ} (hb : 0 < b) (ha : b ≤ a) :
    curvatureRatio w b γ a =
      normalTail (cutoff w b 0 γ a) / normalTail (cutoff w b b γ a) := by
  rw [curvatureRatio, utilityRatio, exchangeThreshold_of_ge _ _ ha,
    diagonalThreshold_of_nonneg _ _ (by linarith)]
  simp only [cutoff, add_zero, mul_add]

private noncomputable def logRatio (w b γ a : ℝ) : ℝ :=
  Real.log (normalTail (cutoff w b 0 γ a) / normalTail (cutoff w b b γ a))

private theorem hasDerivAt_logRatio {w b γ a : ℝ} (hw : 0 < w) (hb : 0 < b) (ha : b ≤ a) :
    HasDerivAt (logRatio w b γ)
      (normalHazard (cutoff w b b γ a) * slope w b b γ a -
       normalHazard (cutoff w b 0 γ a) * slope w b 0 γ a) a :=
  hasDerivAt_log_ratio
    (hasDerivAt_cutoff (by linarith) (by linarith))
    (hasDerivAt_cutoff (by linarith) (by linarith))
    (hasDerivAt_normalTail _) (hasDerivAt_normalTail _) (normalTail_pos _).ne' (normalTail_pos _).ne'

private theorem product_bounds {w b k γ l r a : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hk : 0 ≤ k) (hkb : k ≤ b) (hg : 0 < γ) (hg1 : γ ≤ 1) (hl : b ≤ l)
    (ha : a ∈ Icc l r) :
    normalHazard (cutoff w b k γ l) * slope w b k γ r ≤
        normalHazard (cutoff w b k γ a) * slope w b k γ a ∧
    normalHazard (cutoff w b k γ a) * slope w b k γ a ≤
        normalHazard (cutoff w b k γ r) * slope w b k γ l := by
  have hla := hl.trans ha.1
  have hlr := hla.trans ha.2
  have hc : MonotoneOn (fun t => normalHazard (cutoff w b k γ t)) (Ici b) :=
    fun _ hx _ hy hxy => strictMono_normalHazard.monotone
      ((cutoff_strictMono hw hb hk hkb hg hg1).monotoneOn hx hy hxy)
  have hs := (slope_strictAnti hw hb hk hkb hg hg1).antitoneOn
  exact ⟨mul_le_mul (hc hl hla ha.1) (hs hla hlr ha.2)
      (slope_pos hw hb hk hkb hg hg1 hlr).le (normalHazard_pos _).le,
    mul_le_mul (hc hla hlr ha.2) (hs hl hla ha.1)
      (slope_pos hw hb hk hkb hg hg1 hla).le (normalHazard_pos _).le⟩

/-- A strict endpoint separation certifies the positive sign on the entire panel. -/
theorem panel_mono {w b γ l r : ℝ} (hw : 0 < w) (hb : 0 < b) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (hl : b ≤ l) (_hlr : l ≤ r)
    (h : normalHazard (cutoff w b 0 γ r) * slope w b 0 γ l <
      normalHazard (cutoff w b b γ l) * slope w b b γ r) :
    StrictMonoOn (curvatureRatio w b γ) (Icc l r) := by
  have hd (a : ℝ) (ha : a ∈ Icc l r) := hasDerivAt_logRatio (γ := γ) hw hb (hl.trans ha.1)
  have hm : StrictMonoOn (logRatio w b γ) (Icc l r) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have hx := product_bounds hw hb le_rfl hb.le hg hg1 hl (interior_subset ha)
    have hD := product_bounds hw hb hb.le le_rfl hg hg1 hl (interior_subset ha)
    exact sub_pos.mpr (hx.2.trans_lt (h.trans_le hD.1))
  intro x hx y hy hxy
  rw [ratio_eq hb (hl.trans hx.1), ratio_eq hb (hl.trans hy.1)]
  exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
    (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hy hxy)

/-- A strict endpoint separation certifies the negative sign on the entire panel. -/
theorem panel_anti {w b γ l r : ℝ} (hw : 0 < w) (hb : 0 < b) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (hl : b ≤ l) (_hlr : l ≤ r)
    (h : normalHazard (cutoff w b b γ r) * slope w b b γ l <
      normalHazard (cutoff w b 0 γ l) * slope w b 0 γ r) :
    StrictAntiOn (curvatureRatio w b γ) (Icc l r) := by
  have hd (a : ℝ) (ha : a ∈ Icc l r) := hasDerivAt_logRatio (γ := γ) hw hb (hl.trans ha.1)
  have hm : StrictAntiOn (logRatio w b γ) (Icc l r) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt)
    intro a ha
    have hx := product_bounds hw hb le_rfl hb.le hg hg1 hl (interior_subset ha)
    have hD := product_bounds hw hb hb.le le_rfl hg hg1 hl (interior_subset ha)
    exact sub_neg.mpr (hD.2.trans_lt (h.trans_le hx.1))
  intro x hx y hy hxy
  rw [ratio_eq hb (hl.trans hx.1), ratio_eq hb (hl.trans hy.1)]
  exact (Real.log_lt_log_iff (div_pos (normalTail_pos _) (normalTail_pos _))
    (div_pos (normalTail_pos _) (normalTail_pos _))).mp (hm hx hy hxy)

theorem glue_mono {β : Type*} [Preorder β] {f : ℝ → β} {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    (hleft : StrictMonoOn f (Icc l m)) (hright : StrictMonoOn f (Icc m r)) :
    StrictMonoOn f (Icc l r) := by
  rw [← Icc_union_Icc_eq_Icc hlm hmr]
  exact hleft.union hright (isGreatest_Icc hlm) (isLeast_Icc hmr)

theorem glue_anti {f : ℝ → ℝ} {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    (hleft : StrictAntiOn f (Icc l m)) (hright : StrictAntiOn f (Icc m r)) :
    StrictAntiOn f (Icc l r) :=
  glue_mono (f := fun x => (OrderDual.toDual (f x) : ℝᵒᵈ)) hlm hmr hleft hright

end MatchingDoors.CurvaturePanels
