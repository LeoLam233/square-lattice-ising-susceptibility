import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Lines 2825–2831. Write the polynomial in the transverse variable
`h = Ky - λ Kx` with coefficients in ℂ[t,Y₀,…,Yᵣ], where t = 2Kx.
Removal of the full common transverse factor gives a nonzero constant
coefficient, also when every coefficient initially vanishes on the
one prescribed line. -/

noncomputable section
namespace LinIsing.UISDC.Euler
open MvPolynomial

abbrev JetRing (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

def normalVariables (ratio : ℂ) (n : ℕ) :
    Fin (n+2) → Polynomial (JetRing n) :=
  Fin.cons (Polynomial.C (C (2 : ℂ)⁻¹ * X 0))
    (Fin.cons (Polynomial.X + Polynomial.C (C (ratio/2) * X 0))
      (fun i : Fin n => Polynomial.C (X i.succ)))

def normalPolynomial (ratio : ℂ) {n : ℕ} :
    MvPolynomial (Fin (n+2)) ℂ →+* Polynomial (JetRing n) :=
  eval₂Hom (Polynomial.C.comp C) (normalVariables ratio n)

theorem evaluate_normal_variable (ratio h t : ℂ) {n : ℕ} (v : Fin n → ℂ)
    (i : Fin (n+2)) :
    Polynomial.eval₂ (eval (Fin.cons t v)) h (normalVariables ratio n i) =
      (Fin.cons (t/2) (Fin.cons (h+ratio*t/2) v) : Fin (n+2) → ℂ) i := by
  induction i using Fin.cases with
  | zero =>
    simp [normalVariables, div_eq_mul_inv, mul_comm]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp [normalVariables]
      ring
    | succ i => simp [normalVariables]

theorem evaluate_normal_polynomial (ratio h t : ℂ) {n : ℕ} (v : Fin n → ℂ)
    (P : MvPolynomial (Fin (n+2)) ℂ) :
    Polynomial.eval₂ (eval (Fin.cons t v)) h (normalPolynomial ratio P) =
      eval (Fin.cons (t/2) (Fin.cons (h+ratio*t/2) v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [normalPolynomial]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp, eval_X]
    rw [show normalPolynomial ratio (X i) = normalVariables ratio n i by
      simp [normalPolynomial], evaluate_normal_variable]

theorem normal_polynomial_ne_zero (ratio : ℂ) {n : ℕ}
    {P : MvPolynomial (Fin (n+2)) ℂ} (hp : P ≠ 0) :
    normalPolynomial ratio P ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro w
  let x := w 0
  let y := w (0 : Fin (n+1)).succ
  let v : Fin n → ℂ := fun i => w i.succ.succ
  have he := evaluate_normal_polynomial ratio (y-ratio*x) (2*x) v P
  have hx : 2*x/2=x := by ring
  have hy : y-ratio*x+ratio*(2*x)/2=y := by ring
  rw [h, Polynomial.eval₂_zero, hx, hy] at he
  have hw : Fin.cons x (Fin.cons y v) = w := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => induction i using Fin.cases <;> rfl
  rw [hw] at he
  simpa using he.symm

/-- The exponent removed is the root multiplicity in the polynomial ring
over the remaining independent coordinates. -/
theorem primitive_normal_polynomial (ratio : ℂ) {n : ℕ}
    {P : MvPolynomial (Fin (n+2)) ℂ} (hp : P ≠ 0) :
    ∃ Q : Polynomial (JetRing n),
      normalPolynomial ratio P =
        Polynomial.X ^ (normalPolynomial ratio P).rootMultiplicity 0 * Q ∧
      Q.coeff 0 ≠ 0 := by
  obtain ⟨Q, he, hn⟩ := (normalPolynomial ratio P).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (normal_polynomial_ne_zero ratio hp) 0
  refine ⟨Q, by simpa using he, ?_⟩
  simpa [Polynomial.X_dvd_iff] using hn

theorem evaluate_normal_zero {n : ℕ} (Q : Polynomial (JetRing n)) (t : ℂ)
    (v : Fin n → ℂ) :
    Polynomial.eval₂ (eval (Fin.cons t v)) 0 Q = eval (Fin.cons t v) (Q.coeff 0) := by
  exact Polynomial.eval₂_at_zero (eval (Fin.cons t v))

end LinIsing.UISDC.Euler
