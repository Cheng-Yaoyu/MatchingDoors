module

public import MatchingDoors.Taylor

/-! # Exact interval arithmetic for the reported probabilities and percentages

The evaluator performs rational arithmetic. The soundness theorem relates each accepted
rational comparison to the expression's real value. All division nodes check positivity
of the denominator and nonnegativity of the numerator.
-/

@[expose] public section

namespace MatchingDoors.NormalBounds

structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def Bounds.Holds (B : Bounds) (x : ℝ) : Prop :=
  (B.lo : ℝ) ≤ x ∧ x ≤ (B.hi : ℝ)

def Bounds.point (q : ℚ) : Bounds := ⟨q, q⟩
def Bounds.add (x y : Bounds) : Bounds := ⟨x.lo + y.lo, x.hi + y.hi⟩
def Bounds.sub (x y : Bounds) : Bounds := ⟨x.lo - y.hi, x.hi - y.lo⟩
def Bounds.scale (q : ℚ) (x : Bounds) : Bounds := ⟨q * x.lo, q * x.hi⟩
def Bounds.div (x y : Bounds) : Bounds := ⟨x.lo / y.hi, x.hi / y.lo⟩

theorem Bounds.holds_add {A B : Bounds} {x y : ℝ} (h : A.Holds x) (k : B.Holds y) :
    (A.add B).Holds (x + y) := by
  simpa [Holds, add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem Bounds.holds_sub {A B : Bounds} {x y : ℝ} (h : A.Holds x) (k : B.Holds y) :
    (A.sub B).Holds (x - y) := by
  simpa [Holds, sub] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)

theorem Bounds.holds_scale {A : Bounds} {x : ℝ} (h : A.Holds x) {q : ℚ} (hq : 0 ≤ q) :
    (A.scale q).Holds (q * x) := by
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  simpa [Holds, scale] using And.intro (mul_le_mul_of_nonneg_left h.1 hq')
    (mul_le_mul_of_nonneg_left h.2 hq')

theorem Bounds.holds_div {A B : Bounds} {x y : ℝ} (h : A.Holds x) (k : B.Holds y)
    (ha : 0 ≤ A.lo) (hb : 0 < B.lo) : (A.div B).Holds (x / y) := by
  have hz : 0 ≤ (A.lo : ℝ) := by exact_mod_cast ha
  have hw : 0 < (B.lo : ℝ) := by exact_mod_cast hb
  have hx := hz.trans h.1
  have hy := hw.trans_le k.1
  simpa [Holds, div] using And.intro
    (div_le_div₀ hx h.1 hy k.2) (div_le_div₀ (hx.trans h.2) h.2 hw k.1)

def tailBounds (q : ℚ) : Bounds :=
  ⟨1 / 2 - (3989422805 / 10000000000) * evalTerms q (primTerms upper),
   1 / 2 - (3989422803 / 10000000000) * evalTerms q (primTerms lower)⟩

theorem tailBounds_holds {q : ℚ} (hq : 0 ≤ q) (h : 0 ≤ evalTerms q (primTerms lower)) :
    (tailBounds q).Holds (normalTail q) := normalTail_enclose hq h le_rfl le_rfl

/-- The expression language for Figure 2 and Tables 1 and 2. -/
inductive Quantity where
  | number (q : ℚ)
  | survival (q : ℚ)
  | add (a b : Quantity)
  | sub (a b : Quantity)
  | scale (q : ℚ) (a : Quantity)
  | div (a b : Quantity)
  deriving Repr

noncomputable def Quantity.real : Quantity → ℝ
  | .number q => q
  | .survival q => normalTail q
  | .add a b => a.real + b.real
  | .sub a b => a.real - b.real
  | .scale q a => q * a.real
  | .div a b => a.real / b.real

def Quantity.bounds : Quantity → Bounds
  | .number q => .point q
  | .survival q => tailBounds q
  | .add a b => a.bounds.add b.bounds
  | .sub a b => a.bounds.sub b.bounds
  | .scale q a => a.bounds.scale q
  | .div a b => a.bounds.div b.bounds

def Quantity.valid : Quantity → Bool
  | .number _ => true
  | .survival q => decide (0 ≤ q ∧ 0 ≤ evalTerms q (primTerms lower))
  | .add a b | .sub a b => a.valid && b.valid
  | .scale q a => decide (0 ≤ q) && a.valid
  | .div a b => a.valid && b.valid && decide (0 ≤ a.bounds.lo ∧ 0 < b.bounds.lo)

theorem Quantity.sound (e : Quantity) (h : e.valid = true) : e.bounds.Holds e.real := by
  induction e with
  | number q => exact ⟨le_rfl, le_rfl⟩
  | survival q =>
    simp [valid] at h
    exact tailBounds_holds h.1 h.2
  | add a b ia ib =>
    simp [valid] at h
    exact Bounds.holds_add (ia h.1) (ib h.2)
  | sub a b ia ib =>
    simp [valid] at h
    exact Bounds.holds_sub (ia h.1) (ib h.2)
  | scale q a ia =>
    simp [valid] at h
    exact Bounds.holds_scale (ia h.2) h.1
  | div a b ia ib =>
    simp [valid] at h
    exact Bounds.holds_div (ia h.1.1) (ib h.1.2) h.2.1 h.2.2

end MatchingDoors.NormalBounds
