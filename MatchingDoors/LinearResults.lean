module

public import MatchingDoors.ComparativeStatics
public import MatchingDoors.Accounting

/-! # Linear comparative statics on price intervals -/

@[expose] public section

namespace MatchingDoors

/-- Below the crossing the numerator rises and the positive denominator falls. -/
theorem ratio_below_strictMono {S : ℝ → ℝ} {b : ℝ} {I D : Set ℝ}
    (hS : StrictAntiOn S D) (hp : ∀ t ∈ D, 0 < S t)
    (hb : I ⊆ Set.Iic b) (hg : ∀ a ∈ I, b-a ∈ D ∧ a+b ∈ D) :
    StrictMonoOn (fun a => ratio S a b) I := by
  intro a ha c hc hac
  simp only [ratio, abs_of_nonpos (sub_nonpos.mpr (hb ha)),
    abs_of_nonpos (sub_nonpos.mpr (hb hc)), neg_sub]
  have h₁ : S (b-a) < S (b-c) := hS (hg c hc).1 (hg a ha).1 (by linarith)
  have h₂ : S (c+b) < S (a+b) := hS (hg a ha).2 (hg c hc).2 (by linarith)
  rw [div_lt_div_iff₀ (hp _ (hg a ha).2) (hp _ (hg c hc).2)]
  exact (mul_lt_mul_of_pos_right h₁ (hp _ (hg c hc).2)).trans_le
    (mul_le_mul_of_nonneg_left h₂.le (hp _ (hg c hc).1).le)

/-- The ratio is strictly increasing below the crossing under the report's bounded
support assumptions. -/
theorem ratio_below_on_report_support {S : ℝ → ℝ} {b aMax : ℝ} (hb : 0 ≤ b)
    (hMax : 0 ≤ aMax)
    (hS : StrictAntiOn S (Set.Icc 0 (aMax+b))) (hp : 0 < S (aMax+b)) :
    StrictMonoOn (fun a => ratio S a b) (Set.Icc 0 (min b aMax)) := by
  refine ratio_below_strictMono (I := Set.Icc 0 (min b aMax)) hS
    (fun t ht => hp.trans_le (hS.antitoneOn ht ⟨by linarith, le_rfl⟩ ht.2))
    (fun _ ht => ht.2.trans (min_le_left _ _)) ?_
  intro a ha
  have hab := ha.2.trans (min_le_left b aMax)
  have ham := ha.2.trans (min_le_right b aMax)
  exact ⟨⟨by linarith, by linarith [ha.1]⟩, ⟨by linarith [ha.1], by linarith⟩⟩

theorem hasDerivAt_linear_log_ratio_above {S f : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hx : HasDerivAt S (-f (a-b)) (a-b)) (hd : HasDerivAt S (-f (a+b)) (a+b))
    (px : S (a-b) ≠ 0) (pd : S (a+b) ≠ 0) :
    HasDerivAt (fun t => Real.log (ratio S t b))
      (hazard S f (a+b) - hazard S f (a-b)) a := by
  simpa [abs_of_pos (sub_pos.mpr hab)] using
    hasDerivAt_linear_log_ratio (hasDerivAt_gap_above hab)
      (by simpa [abs_of_pos (sub_pos.mpr hab)] using hx) hd
      (by simpa [abs_of_pos (sub_pos.mpr hab)] using px) pd

theorem hasDerivAt_linear_log_ratio_below {S f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : HasDerivAt S (-f (b-a)) (b-a)) (hd : HasDerivAt S (-f (a+b)) (a+b))
    (px : S (b-a) ≠ 0) (pd : S (a+b) ≠ 0) :
    HasDerivAt (fun t => Real.log (ratio S t b))
      (hazard S f (a+b) + hazard S f (b-a)) a := by
  simpa [abs_of_neg (sub_neg.mpr hab), neg_sub] using
    hasDerivAt_linear_log_ratio (hasDerivAt_gap_below hab)
      (by simpa [abs_of_neg (sub_neg.mpr hab), neg_sub] using hx) hd
      (by simpa [abs_of_neg (sub_neg.mpr hab), neg_sub] using px) pd

/-- The sign comparison is pointwise and concerns the proportional rate. -/
theorem linear_log_ratio_rate_pos_iff {S f : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hx : HasDerivAt S (-f (a-b)) (a-b)) (hd : HasDerivAt S (-f (a+b)) (a+b))
    (px : S (a-b) ≠ 0) (pd : S (a+b) ≠ 0) :
    0 < deriv (fun t => Real.log (ratio S t b)) a ↔
      hazard S f (a-b) < hazard S f (a+b) := by
  rw [(hasDerivAt_linear_log_ratio_above hab hx hd px pd).deriv, sub_pos]

/-- Above the crossing, ordering the hazards at the two cutoffs orders the ratio
over any convex interval. Equality of the hazards throughout gives a constant ratio. -/
theorem ratio_above_of_hazard_order {S f : ℝ → ℝ} {b : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hAbove : I ⊆ Set.Ioi b)
    (hp : ∀ a ∈ I, 0 < S (a-b) ∧ 0 < S (a+b))
    (hs : ∀ a ∈ I, HasDerivAt S (-f (a-b)) (a-b) ∧ HasDerivAt S (-f (a+b)) (a+b)) :
    ((∀ a ∈ I, hazard S f (a-b) ≤ hazard S f (a+b)) →
      MonotoneOn (fun a => ratio S a b) I) ∧
    ((∀ a ∈ I, hazard S f (a-b) < hazard S f (a+b)) →
      StrictMonoOn (fun a => ratio S a b) I) ∧
    ((∀ a ∈ I, hazard S f (a+b) ≤ hazard S f (a-b)) →
      AntitoneOn (fun a => ratio S a b) I) ∧
    ((∀ a ∈ I, hazard S f (a+b) < hazard S f (a-b)) →
      StrictAntiOn (fun a => ratio S a b) I) ∧
    ((∀ a ∈ I, hazard S f (a+b) = hazard S f (a-b)) →
      ∀ a ∈ I, ∀ c ∈ I, ratio S a b = ratio S c b) := by
  have hpos a (ha : a ∈ I) : 0 < ratio S a b := by
    rw [ratio, abs_of_pos (sub_pos.mpr (hAbove ha))]
    exact div_pos (hp a ha).1 (hp a ha).2
  have hD a (ha : a ∈ I) :=
    hasDerivAt_linear_log_ratio_above (hAbove ha) (hs a ha).1 (hs a ha).2
      (hp a ha).1.ne' (hp a ha).2.ne'
  have hC : ContinuousOn (fun a => Real.log (ratio S a b)) I :=
    fun a ha => (hD a ha).continuousAt.continuousWithinAt
  have hW a (ha : a ∈ interior I) := (hD a (interior_subset ha)).hasDerivWithinAt
      (s := interior I)
  have hM (h : ∀ a ∈ I, hazard S f (a-b) ≤ hazard S f (a+b)) :
      MonotoneOn (fun a => ratio S a b) I := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg hI hC hW
      (fun a ha => sub_nonneg.mpr (h a (interior_subset ha)))
    exact fun a ha c hc hac => (Real.log_le_log_iff (hpos a ha) (hpos c hc)).mp (hm ha hc hac)
  have hA (h : ∀ a ∈ I, hazard S f (a+b) ≤ hazard S f (a-b)) :
      AntitoneOn (fun a => ratio S a b) I := by
    have hm := antitoneOn_of_hasDerivWithinAt_nonpos hI hC hW
      (fun a ha => sub_nonpos.mpr (h a (interior_subset ha)))
    exact fun a ha c hc hac => (Real.log_le_log_iff (hpos c hc) (hpos a ha)).mp (hm ha hc hac)
  refine ⟨hM, ?_, hA, ?_, ?_⟩
  · intro h a ha c hc hac
    have hm := strictMonoOn_of_hasDerivWithinAt_pos hI hC hW
      (fun a ha => sub_pos.mpr (h a (interior_subset ha)))
    exact (Real.log_lt_log_iff (hpos a ha) (hpos c hc)).mp (hm ha hc hac)
  · intro h a ha c hc hac
    have hm := strictAntiOn_of_hasDerivWithinAt_neg hI hC hW
      (fun a ha => sub_neg.mpr (h a (interior_subset ha)))
    exact (Real.log_lt_log_iff (hpos c hc) (hpos a ha)).mp (hm ha hc hac)
  · intro h a ha c hc
    have hm := hM fun t ht => (h t ht).ge
    have hanti := hA fun t ht => (h t ht).le
    rcases le_total a c with hac | hca
    · exact le_antisymm (hm ha hc hac) (hanti ha hc hac)
    · exact le_antisymm (hanti hc ha hca) (hm hc ha hca)

theorem ratio_exponential_above {S : ℝ → ℝ} {c l a b : ℝ} (hc : c ≠ 0)
    (hS : ∀ t ≥ 0, S t = c * Real.exp (-l * t)) (hb : 0 ≤ b) (ha : b ≤ a) :
    ratio S a b = Real.exp (2 * l * b) := by
  rw [ratio, abs_of_nonneg (sub_nonneg.mpr ha), hS _ (sub_nonneg.mpr ha),
    hS _ (by linarith), mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  ring

/-- The two mixed shares are antitone above the crossing even when some cells are empty.
The reference gap can be constant (origin) or equal to the price (education). -/
theorem mixed_above_antitone {S r : ℝ → ℝ} {b k d x : ℝ}
    (hb : 0 ≤ b) (hS : AntitoneOn S (Set.Ici 0))
    (hr : MonotoneOn r (Set.Ici b)) (hr₀ : ∀ a ≥ b, 0 ≤ r a)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    AntitoneOn (fun a => mixed k d x S (r a) a b) (Set.Ici b) := by
  intro a ha c hc hac
  have h₁ := mul_le_mul_of_nonneg_left (hS (hr₀ a ha) (hr₀ c hc) (hr ha hc hac)) hk
  have h₂ := mul_le_mul_of_nonneg_left
    (hS (show 0 ≤ a+b by linarith [Set.mem_Ici.mp ha])
      (show 0 ≤ c+b by linarith [Set.mem_Ici.mp hc]) (by linarith)) hd
  have h₃ := mul_le_mul_of_nonneg_left
    (hS (sub_nonneg.mpr ha) (sub_nonneg.mpr hc) (by linarith)) hx
  simp only [mixed, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hc)]
  linarith

/-- Strict decline in the mixed share requires at least one positive weight on a moving gap. -/
theorem mixed_above_strictAnti {S r : ℝ → ℝ} {b k d x : ℝ}
    (hb : 0 ≤ b) (hS : StrictAntiOn S (Set.Ici 0))
    (hr : MonotoneOn r (Set.Ici b)) (hr₀ : ∀ a ≥ b, 0 ≤ r a)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hmove : (0 < k ∧ StrictMonoOn r (Set.Ici b)) ∨ 0 < d ∨ 0 < x) :
    StrictAntiOn (fun a => mixed k d x S (r a) a b) (Set.Ici b) := by
  intro a ha c hc hac
  have h₁ := hS.antitoneOn (hr₀ a ha) (hr₀ c hc) (hr ha hc hac.le)
  have h₂ := hS (show 0 ≤ a+b by linarith [Set.mem_Ici.mp ha])
    (show 0 ≤ c+b by linarith [Set.mem_Ici.mp hc]) (show a+b < c+b by linarith)
  have h₃ := hS (sub_nonneg.mpr ha) (sub_nonneg.mpr hc) (show a-b < c-b by linarith)
  have w₁ := mul_le_mul_of_nonneg_left h₁ hk
  have w₂ := mul_le_mul_of_nonneg_left h₂.le hd
  have w₃ := mul_le_mul_of_nonneg_left h₃.le hx
  simp only [mixed, abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hc)]
  rcases hmove with ⟨hkp, hmono⟩ | hdp | hxp
  · have := mul_lt_mul_of_pos_left (hS (hr₀ a ha) (hr₀ c hc) (hmono ha hc hac)) hkp
    linarith
  · have := mul_lt_mul_of_pos_left h₂ hdp
    linarith
  · have := mul_lt_mul_of_pos_left h₃ hxp
    linarith

/-- Above the crossing, lowering the education price weakly lowers same-background sorting. -/
theorem same_origin_market_above_monotone {p : Kind → ℝ} {S : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hS : AntitoneOn S (Set.Ici 0)) (hp : ∀ i, 0 ≤ p i) :
    MonotoneOn (fun a => 1 - mixedShare Prod.snd p (value a b) S) (Set.Ici b) := by
  intro a ha c hc hac
  dsimp only
  rw [mixed_origin p S (hb.trans ha) hb, mixed_origin p S (hb.trans hc) hb]
  apply sub_le_sub_left
  exact mixed_above_antitone (r := fun _ => b) hb hS (fun _ _ _ _ _ => le_rfl)
    (fun _ _ => hb) (add_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)))
    (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)) ha hc hac

/-- Above the crossing, lowering the education price weakly raises mixed-education matching. -/
theorem mixed_education_market_above_antitone {p : Kind → ℝ} {S : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hS : AntitoneOn S (Set.Ici 0)) (hp : ∀ i, 0 ≤ p i) :
    AntitoneOn (fun a => mixedShare Prod.fst p (value a b) S) (Set.Ici b) := by
  intro a ha c hc hac
  dsimp only
  rw [mixed_education p S (hb.trans ha) hb, mixed_education p S (hb.trans hc) hb]
  exact mixed_above_antitone (r := id) hb hS (fun _ _ _ _ h => h)
    (fun _ h => hb.trans h) (add_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)))
    (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _)) ha hc hac

/-- Both mixed-share conclusions above the crossing follow using only the survival
values on the report's bounded support. -/
theorem market_mixed_above_on_report_support {p : Kind → ℝ} {S : ℝ → ℝ} {b aMax : ℝ}
    (hb : 0 ≤ b) (hS : AntitoneOn S (Set.Icc 0 (aMax+b))) (hp : ∀ i, 0 ≤ p i) :
    MonotoneOn (fun a => 1 - mixedShare Prod.snd p (value a b) S) (Set.Icc b aMax) ∧
    AntitoneOn (fun a => mixedShare Prod.fst p (value a b) S) (Set.Icc b aMax) := by
  have h (a c : ℝ) (ha : a ∈ Set.Icc b aMax) (hc : c ∈ Set.Icc b aMax) (hac : a ≤ c) :
      S c ≤ S a ∧ S (c+b) ≤ S (a+b) ∧ S (c-b) ≤ S (a-b) := by
    refine ⟨hS ?_ ?_ hac, hS ?_ ?_ (by linarith), hS ?_ ?_ (by linarith)⟩ <;>
      exact ⟨by linarith [ha.1, hc.1], by linarith [ha.2, hc.2]⟩
  have hd : 0 ≤ p both * p neither := mul_nonneg (hp _) (hp _)
  have hx : 0 ≤ p ace * p heir := mul_nonneg (hp _) (hp _)
  constructor
  · intro a ha c hc hac
    have hh := h a c ha hc hac
    dsimp only
    rw [mixed_origin p S (hb.trans ha.1) hb, mixed_origin p S (hb.trans hc.1) hb]
    simp only [mixed, abs_of_nonneg (sub_nonneg.mpr ha.1), abs_of_nonneg (sub_nonneg.mpr hc.1)]
    linarith [mul_le_mul_of_nonneg_left hh.2.1 hd, mul_le_mul_of_nonneg_left hh.2.2 hx]
  · intro a ha c hc hac
    have hh := h a c ha hc hac
    have hk : 0 ≤ p both * p heir + p ace * p neither :=
      add_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _))
    dsimp only
    rw [mixed_education p S (hb.trans ha.1) hb, mixed_education p S (hb.trans hc.1) hb]
    simp only [mixed, abs_of_nonneg (sub_nonneg.mpr ha.1), abs_of_nonneg (sub_nonneg.mpr hc.1)]
    linarith [mul_le_mul_of_nonneg_left hh.1 hk, mul_le_mul_of_nonneg_left hh.2.1 hd,
      mul_le_mul_of_nonneg_left hh.2.2 hx]

/-- Below the crossing, the derivative of the same-background share has the sign of
the diagonal weight times its density minus the exchange weight times its density. -/
theorem hasDerivAt_same_origin_below {S f : ℝ → ℝ} {a b k d x : ℝ}
    (hab : a < b) (hsd : HasDerivAt S (-f (a+b)) (a+b))
    (hsx : HasDerivAt S (-f (b-a)) (b-a)) :
    HasDerivAt (fun t => 1 - mixed k d x S b t b)
      (2 * (d * f (a+b) - x * f (b-a))) a := by
  have h₁ := (hsd.comp a ((hasDerivAt_id a).add_const b)).const_mul d
  have h₂ := ((show HasDerivAt S (-f |a-b|) |a-b| by
    simpa [abs_of_neg (sub_neg.mpr hab), neg_sub] using hsx).comp
    a (hasDerivAt_gap_below hab)).const_mul x
  have h₀ := hasDerivAt_const a (k * S b)
  convert ((h₀.add h₁).add h₂).const_mul 2 |>.const_sub 1 using 1
  · rfl
  · simp only [abs_of_neg (sub_neg.mpr hab), neg_sub]
    ring

theorem same_origin_below_rate_iff {S f : ℝ → ℝ} {a b k d x : ℝ}
    (hab : a < b) (hx : 0 < x) (hf : 0 < f (a+b))
    (hsd : HasDerivAt S (-f (a+b)) (a+b))
    (hsx : HasDerivAt S (-f (b-a)) (b-a)) :
    (0 < deriv (fun t => 1 - mixed k d x S b t b) a ↔ f (b-a) / f (a+b) < d / x) ∧
    (deriv (fun t => 1 - mixed k d x S b t b) a < 0 ↔ d / x < f (b-a) / f (a+b)) ∧
    (deriv (fun t => 1 - mixed k d x S b t b) a = 0 ↔ f (b-a) / f (a+b) = d / x) := by
  rw [(hasDerivAt_same_origin_below (k := k) (d := d) (x := x) hab hsd hsx).deriv,
    div_lt_div_iff₀ hf hx, div_lt_div_iff₀ hx hf, div_eq_div_iff hf.ne' hx.ne']
  constructor
  · constructor <;> intro h <;> nlinarith
  constructor <;> constructor <;> intro h <;> nlinarith

theorem hasDerivAt_mixed_education_below {S f : ℝ → ℝ} {a b k d x : ℝ}
    (hab : a < b) (hsr : HasDerivAt S (-f a) a)
    (hsd : HasDerivAt S (-f (a+b)) (a+b)) (hsx : HasDerivAt S (-f (b-a)) (b-a)) :
    HasDerivAt (fun t => mixed k d x S t t b)
      (2 * (x * f (b-a) - k * f a - d * f (a+b))) a := by
  convert hasDerivAt_mixed (k := k) (d := d) (x := x) (hasDerivAt_id a)
    (hasDerivAt_gap_below hab) hsr hsd
    (by simpa [abs_of_neg (sub_neg.mpr hab), neg_sub] using hsx) using 1
  all_goals first | rfl | (simp [abs_of_neg (sub_neg.mpr hab), neg_sub]; ring)

theorem mixed_education_below_rate_pos_iff {S f : ℝ → ℝ} {a b k d x : ℝ}
    (hab : a < b) (hsr : HasDerivAt S (-f a) a)
    (hsd : HasDerivAt S (-f (a+b)) (a+b)) (hsx : HasDerivAt S (-f (b-a)) (b-a)) :
    0 < deriv (fun t => mixed k d x S t t b) a ↔
      k * f a + d * f (a+b) < x * f (b-a) := by
  rw [(hasDerivAt_mixed_education_below (k := k) (d := d) (x := x) hab hsr hsd hsx).deriv]
  constructor <;> intro h <;> linarith

/-- A common outside option schedule gives each partner a separate acceptance cutoff. -/
def outsideGap (phi : ℝ → ℝ) (a b : ℝ) : ℝ := phi (max a b) - a - b

theorem outside_gap_acceptance {phi : ℝ → ℝ} (hphi : Monotone phi) (a b z : ℝ) :
    (phi a - a - b ≤ z ∧ phi b - a - b ≤ z) ↔ outsideGap phi a b ≤ z := by
  unfold outsideGap
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨And.right, fun hz => ⟨(by linarith [hphi h]), hz⟩⟩
  · rw [max_eq_left h]
    exact ⟨And.left, fun hz => ⟨hz, (by linarith [hphi h])⟩⟩

theorem outside_gap_veto {phi : ℝ → ℝ} (hphi : StrictMono phi) {a b : ℝ} :
    phi b - a - b < phi a - a - b ↔ b < a := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro hc
    linarith [hphi.monotone hc]
  · intro h
    linarith [hphi h]

theorem hasDerivAt_outside_gap_above {phi : ℝ → ℝ} {a b m : ℝ} (hab : b < a)
    (hp : HasDerivAt phi m a) :
    HasDerivAt (fun t => outsideGap phi t b) (m - 1) a := by
  apply ((hp.sub (hasDerivAt_id a)).sub_const b).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hab] with t ht
  simp [outsideGap, max_eq_left (le_of_lt ht)]

theorem hasDerivAt_outside_gap_below {phi : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    HasDerivAt (fun t => outsideGap phi t b) (-1) a := by
  have h := (((hasDerivAt_id a).const_sub (phi b)).sub_const b)
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hab] with t ht
  simp [outsideGap, max_eq_right (le_of_lt ht)]

theorem outside_gap_own_type (a b : ℝ) : outsideGap (fun t => 2*t) a b = |a-b| := by
  rcases le_total a b with h | h
  · rw [outsideGap, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [outsideGap, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem outside_gap_one_for_one {a b k : ℝ} (hab : b ≤ a) :
    outsideGap (fun t => t+k) a b = k-b := by
  rw [outsideGap, max_eq_left hab]
  ring

/-- With a positive density and positive exchange weight, the outside option must rise
faster than own income for lowering the price above the crossing to increase exchange locally. -/
theorem outside_exchange_above_rate_neg_iff {phi S f : ℝ → ℝ} {a b m x : ℝ}
    (hab : b < a) (hp : HasDerivAt phi m a) (hx : 0 < x)
    (hs : HasDerivAt S (-f (outsideGap phi a b)) (outsideGap phi a b))
    (hf : 0 < f (outsideGap phi a b)) :
    deriv (fun t => 2*x*S (outsideGap phi t b)) a < 0 ↔ 1 < m := by
  have hd := (hs.comp a (hasDerivAt_outside_gap_above hab hp)).const_mul (2*x)
  rw [show deriv (fun t => 2*x*S (outsideGap phi t b)) a = _ from hd.deriv]
  rw [show 2 * x * (-f (outsideGap phi a b) * (m - 1)) =
      (1-m) * (2*x*f (outsideGap phi a b)) by ring]
  rw [← zero_mul (2*x*f (outsideGap phi a b)),
    mul_lt_mul_iff_left₀ (by positivity), sub_neg]

theorem outside_exchange_below_rate_pos {phi S f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : 0 < x)
    (hs : HasDerivAt S (-f (outsideGap phi a b)) (outsideGap phi a b))
    (hf : 0 < f (outsideGap phi a b)) :
    0 < deriv (fun t => 2*x*S (outsideGap phi t b)) a := by
  have hd := (hs.comp a (hasDerivAt_outside_gap_below (phi := phi) hab)).const_mul (2*x)
  rw [show deriv (fun t => 2*x*S (outsideGap phi t b)) a = _ from hd.deriv]
  simpa using mul_pos (show 0 < 2*x by positivity) hf

/-- A one-for-one outside option makes the exchange mass constant above the crossing. -/
theorem outside_exchange_one_for_one {S : ℝ → ℝ} {k x a b : ℝ} (hab : b ≤ a) :
    2*x*S (outsideGap (fun t => t+k) a b) = 2*x*S (k-b) := by
  rw [outside_gap_one_for_one hab]

/-- In the Gaussian case the same-background derivative can change sign only once below
the crossing. Its threshold is solved on the log scale. -/
theorem gaussian_origin_switch {σ a b θ : ℝ} (hσ : σ ≠ 0) (hb : 0 < b) (hθ : 0 < θ) :
    (Real.exp (2*a*b / σ^2) < θ ↔ a < σ^2 * Real.log θ / (2*b)) ∧
    (θ < Real.exp (2*a*b / σ^2) ↔ σ^2 * Real.log θ / (2*b) < a) := by
  have hden : 0 < σ^2 := sq_pos_of_ne_zero hσ
  have hb' : 0 < 2*b := by positivity
  constructor
  · calc
      Real.exp (2*a*b / σ^2) < θ ↔ Real.exp (2*a*b / σ^2) < Real.exp (Real.log θ) := by
        rw [Real.exp_log hθ]
      _ ↔ _ := by
        rw [Real.exp_lt_exp, div_lt_iff₀ hden, lt_div_iff₀ hb']
        ring_nf
  · calc
      θ < Real.exp (2*a*b / σ^2) ↔ Real.exp (Real.log θ) < Real.exp (2*a*b / σ^2) := by
        rw [Real.exp_log hθ]
      _ ↔ _ := by
        rw [Real.exp_lt_exp, lt_div_iff₀ hden, div_lt_iff₀ hb']
        ring_nf

/-- With a strictly increasing hazard, a price drop above the crossing increases the
exchange mass and decreases the exchange ratio. -/
theorem exchange_rises_ratio_falls {S f : ℝ → ℝ} {b a c x : ℝ} {D : Set ℝ}
    (hb : 0 < b) (hba : b < a) (hac : a < c) (hx : 0 < x)
    (hS : StrictAntiOn S D) (hh : StrictMonoOn (hazard S f) D)
    (hg : ∀ t ∈ Set.Icc a c, t-b ∈ D ∧ t+b ∈ D)
    (hp : ∀ t ∈ D, 0 < S t) (hs : ∀ t ∈ D, HasDerivAt S (-f t) t) :
    exchange x S c b < exchange x S a b ∧ ratio S a b < ratio S c b := by
  have ha : a ∈ Set.Icc a c := ⟨le_rfl, hac.le⟩
  have hc : c ∈ Set.Icc a c := ⟨hac.le, le_rfl⟩
  constructor
  · apply exchange_above hS hx hba.le hac
    · simpa [abs_of_pos (sub_pos.mpr hba)] using (hg a ha).1
    · simpa [abs_of_pos (sub_pos.mpr (hba.trans hac))] using (hg c hc).1
  · have h := ratio_above_of_hazard_order (S := S) (f := f) (b := b)
      (convex_Icc a c) (fun _ ht => hba.trans_le ht.1)
      (fun t ht => ⟨hp _ (hg t ht).1, hp _ (hg t ht).2⟩)
      (fun t ht => ⟨hs _ (hg t ht).1, hs _ (hg t ht).2⟩)
    exact h.2.1 (fun t ht => hh (hg t ht).1 (hg t ht).2 (by linarith)) ha hc hac

/-- The density-ratio regimes below the crossing for Gaussian match quality. -/
theorem gaussian_origin_endpoint_regimes {σ a b θ : ℝ} (hσ : σ ≠ 0)
    (ha : 0 < a) (hab : a < b) :
    (θ ≤ 1 → θ < Real.exp (2*a*b / σ^2)) ∧
    (Real.exp (2*b^2 / σ^2) ≤ θ → Real.exp (2*a*b / σ^2) < θ) := by
  have hb : 0 < b := ha.trans hab
  have hden : 0 < σ^2 := sq_pos_of_ne_zero hσ
  constructor
  · intro h
    apply h.trans_lt
    rw [← Real.exp_zero, Real.exp_lt_exp]
    positivity
  · intro h
    apply lt_of_lt_of_le _ h
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hden]
    nlinarith [mul_pos hb (sub_pos.mpr hab)]

end MatchingDoors
