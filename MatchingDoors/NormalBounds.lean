module

public import MatchingDoors.Gaussian

/-! # Rational enclosures of the normal survival function

Each pair in a coefficient list is an exponent and a rational coefficient. The
integrating-factor test certifies a lower or upper polynomial on the whole positive
half-line. Integration then gives a rational certificate at a chosen argument.
-/

@[expose] public section

open MeasureTheory Set

namespace MatchingDoors.NormalBounds

abbrev Terms := List (ℕ × ℚ)

/-- Evaluate the polynomial in a characteristic-zero field. -/
def evalTerms {K : Type*} [Field K] [CharZero K] (x : K) : Terms → K
  | [] => 0
  | (n,c) :: ps => (c : K) * x^n + evalTerms x ps

def diffTerms : Terms → Terms := List.map fun (n,c) => (n-1,c*n)

def primTerms : Terms → Terms := List.map fun (n,c) => (n+1,c/(n+1))

theorem eval_cast (x : ℚ) (p : Terms) :
    ((evalTerms x p : ℚ) : ℝ) = evalTerms (x : ℝ) p := by
  induction p with
  | nil => simp [evalTerms]
  | cons a p ih => rcases a with ⟨n,c⟩; simp [evalTerms, ih]

theorem eval_hasDerivAt (p : Terms) (x : ℝ) :
    HasDerivAt (fun t => evalTerms t p) (evalTerms x (diffTerms p)) x := by
  induction p with
  | nil => simpa [diffTerms, evalTerms] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    rcases a with ⟨n,c⟩
    convert! (((hasDerivAt_pow n x).const_mul (c : ℝ)).add ih) using 1
    simp [diffTerms, evalTerms]
    ring

theorem prim_hasDerivAt (p : Terms) (x : ℝ) :
    HasDerivAt (fun t => evalTerms t (primTerms p)) (evalTerms x p) x := by
  convert! eval_hasDerivAt (primTerms p) x using 1
  induction p with
  | nil => simp [primTerms, diffTerms, evalTerms]
  | cons a p ih =>
    rcases a with ⟨n,c⟩
    simp only [primTerms, diffTerms, List.map_cons, Nat.add_sub_cancel, evalTerms] at *
    push_cast
    field_simp
    linear_combination ih

theorem prim_zero (p : Terms) : evalTerms (0 : ℝ) (primTerms p) = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨n,c⟩
    simpa [primTerms, evalTerms] using ih

theorem integral_terms (p : Terms) (x : ℝ) :
    (∫ t in (0:ℝ)..x, evalTerms t p) = evalTerms x (primTerms p) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => evalTerms t (primTerms p))
    (fun t _ => prim_hasDerivAt p t)
    ((continuous_iff_continuousAt.mpr fun t => (eval_hasDerivAt p t).continuousAt).intervalIntegrable ..),
    prim_zero, sub_zero]

/-- Signed integrating-factor residuals give whole-half-line density bounds. -/
theorem kernel_sandwich {lo hi : Terms}
    (l₀ : evalTerms (0:ℝ) lo = 1) (h₀ : evalTerms (0:ℝ) hi = 1)
    (hl : ∀ t : ℝ, 0 ≤ t → evalTerms t (diffTerms lo) + t * evalTerms t lo ≤ 0)
    (hh : ∀ t : ℝ, 0 ≤ t → 0 ≤ evalTerms t (diffTerms hi) + t * evalTerms t hi)
    {x : ℝ} (hx : 0 ≤ x) :
    evalTerms x lo ≤ Real.exp (-(1/2:ℝ)*x^2) ∧
    Real.exp (-(1/2:ℝ)*x^2) ≤ evalTerms x hi := by
  have h₁ := integrating_factor (fun t => (eval_hasDerivAt lo t).neg)
    (fun t ht => by dsimp; linarith [hl t ht]) hx
  have h₂ := integrating_factor (eval_hasDerivAt hi) hh hx
  simp only [Pi.neg_apply, l₀, neg_one_mul] at h₁
  rw [h₀, one_mul] at h₂
  constructor <;> linarith

theorem integral_sandwich {lo hi : Terms}
    (bounds : ∀ t : ℝ, 0 ≤ t → evalTerms t lo ≤ Real.exp (-(1/2:ℝ)*t^2) ∧
      Real.exp (-(1/2:ℝ)*t^2) ≤ evalTerms t hi) {x : ℝ} (hx : 0 ≤ x) :
    evalTerms x (primTerms lo) ≤ (∫ t in (0:ℝ)..x, Real.exp (-(1/2:ℝ)*t^2)) ∧
    (∫ t in (0:ℝ)..x, Real.exp (-(1/2:ℝ)*t^2)) ≤ evalTerms x (primTerms hi) := by
  have hc (p : Terms) : Continuous (fun t : ℝ => evalTerms t p) :=
    continuous_iff_continuousAt.mpr fun t => (eval_hasDerivAt p t).continuousAt
  have he : Continuous (fun t : ℝ => Real.exp (-(1/2:ℝ)*t^2)) := by fun_prop
  simp only [← integral_terms]
  exact ⟨intervalIntegral.integral_mono_on hx ((hc lo).intervalIntegrable ..)
    (he.intervalIntegrable ..) (fun t ht => (bounds t ht.1).1),
    intervalIntegral.integral_mono_on hx (he.intervalIntegrable ..)
    ((hc hi).intervalIntegrable ..) (fun t ht => (bounds t ht.1).2)⟩

end MatchingDoors.NormalBounds
