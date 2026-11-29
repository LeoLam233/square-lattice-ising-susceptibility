import IsingCommon.UISDCEulerNormalPolynomial
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Line 2832. The change on order-r jets has entries S(j,i)t^i.
At every nonzero t it is invertible, in particular at the indeterminate of
the actual rational function field. Substitution into the polynomial with
nonzero restricted coefficient consequently remains nonzero. -/

noncomputable section
namespace LinIsing.UISDC.Euler
open MvPolynomial Set
open scoped BigOperators

def stirlingMatrix {K : Type*} [Semiring K] (n : ℕ) (t : K) : Matrix (Fin n) (Fin n) K :=
  fun j i => (Nat.stirlingSecond j.val i.val : K) * t ^ i.val

theorem stirling_matrix_diag {K : Type*} [Semiring K] {n : ℕ} (t : K) (j : Fin n) :
    stirlingMatrix n t j j = t ^ j.val := by
  simp [stirlingMatrix, Nat.stirlingSecond_self]

theorem stirling_matrix_lower {K : Type*} [Semiring K] (n : ℕ) (t : K) :
    (stirlingMatrix n t).IsLowerTriangular := by
  intro i j hij
  have h : i.val < j.val := hij
  simp [stirlingMatrix, Nat.stirlingSecond_eq_zero_of_lt h]

theorem stirling_matrix_det {K : Type*} [CommRing K] (n : ℕ) (t : K) :
    (stirlingMatrix n t).det = ∏ j : Fin n, t^j.val := by
  rw [Matrix.det_of_isLowerTriangular _ (stirling_matrix_lower n t)]
  simp only [stirling_matrix_diag]

theorem stirling_matrix_unit {K : Type*} [Field K] (n : ℕ) {t : K} (ht : t ≠ 0) :
    IsUnit (stirlingMatrix n t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, stirling_matrix_det]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero j.val ht

theorem ordinary_to_euler_over_rational_field (n : ℕ) :
    IsUnit (stirlingMatrix n (RatFunc.X : RatFunc ℂ)) :=
  stirling_matrix_unit n RatFunc.X_ne_zero

def eulerVariables (n : ℕ) : Fin (n+1) → JetRing n :=
  Fin.cons (X 0) (fun j : Fin n => ∑ i : Fin n,
    C (Nat.stirlingSecond j.val i.val : ℂ) * X 0 ^ i.val * X i.succ)

def ordinaryPolynomial (n : ℕ) : JetRing n →+* JetRing n := eval₂Hom C (eulerVariables n)

theorem evaluate_euler_variable {n : ℕ} (t : ℂ) (v : Fin n → ℂ) (i : Fin (n+1)) :
    eval (Fin.cons t v) (eulerVariables n i) =
    (Fin.cons t ((stirlingMatrix n t).mulVec v) : Fin (n+1) → ℂ) i := by
  induction i using Fin.cases with
  | zero => simp [eulerVariables]
  | succ i => simp [eulerVariables, Matrix.mulVec, dotProduct, stirlingMatrix]

theorem evaluate_ordinary_polynomial {n : ℕ} (t : ℂ) (v : Fin n → ℂ) (P : JetRing n) :
    eval (Fin.cons t v) (ordinaryPolynomial n P) =
      eval (Fin.cons t ((stirlingMatrix n t).mulVec v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ordinaryPolynomial]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, eval_X]
    rw [show ordinaryPolynomial n (X i) = eulerVariables n i by
      simp [ordinaryPolynomial], evaluate_euler_variable]

theorem ordinary_polynomial_ne_zero {n : ℕ} {P : JetRing n} (hp : P ≠ 0) :
    ordinaryPolynomial n P ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext_set (fun _ : Fin (n+1) => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro w hw
  have ht : w 0 ≠ 0 := hw 0 (mem_univ _)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (stirling_matrix_unit n ht)
  obtain ⟨v, hv⟩ := hs (fun i : Fin n => w i.succ)
  have he := evaluate_ordinary_polynomial (w 0) v P
  rw [h, map_zero, hv] at he
  have heq : (Fin.cons (w 0) (fun i : Fin n => w i.succ) : Fin (n+1) → ℂ) = w := by
    funext i
    induction i using Fin.cases <;> rfl
  simpa [heq] using he.symm

end LinIsing.UISDC.Euler
