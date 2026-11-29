import IsingCommon.UISDCLocalPeriodPolynomials
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The differential Vandermonde calculation at 2963–2975. Rows index
derivative orders and columns index the independent variables; this
orders both alternating products consistently. -/

namespace LinIsing.UISDC.Gaussian
noncomputable section
open IsingBulk.AnisoF002.NegativeHT.Angular
open Polynomial Matrix
open scoped BigOperators

def gaussian (x : ℝ) : ℝ := Real.exp (-x^2)

/-- The j-th Gaussian derivative divided by the Gaussian has the monic
Hermite polynomial as its shape and coefficient (−2)^j. -/
theorem gaussian_derivative (m : Nat) :
    iteratedDeriv m gaussian =
      fun x : ℝ => (-2:ℝ)^m*(monicGaussianPoly m).eval x*gaussian x := by
  induction m with
  | zero => ext x; simp [monicGaussianPoly]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have hp := (monicGaussianPoly m).hasDerivAt x
    have hg : HasDerivAt gaussian (-2*x*gaussian x) x := hasDerivAt_gaussian_weight x
    have hmul := ((hp.const_mul ((-2:ℝ)^m)).mul hg).deriv
    change deriv (fun x : ℝ => (-2:ℝ)^m*(monicGaussianPoly m).eval x*gaussian x) x = _
    rw [show deriv (fun x : ℝ => (-2:ℝ)^m*(monicGaussianPoly m).eval x*gaussian x) x =
      (-2:ℝ)^m*(monicGaussianPoly m).derivative.eval x*gaussian x +
        (-2:ℝ)^m*(monicGaussianPoly m).eval x*(-2*x*gaussian x) from hmul]
    rw [monicGaussianPoly, pow_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_smul, smul_eq_mul]
    ring

def gaussianDerivativeMatrix (n : Nat) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => iteratedDeriv i.val gaussian (x j)

/-- The determinant of the actual univariate derivatives applied to the
separable Gaussian, i.e. the differential Vandermonde on exp(−Σx²). -/
theorem gaussian_derivative_determinant (n : Nat) (x : Fin n → ℝ) :
    (gaussianDerivativeMatrix n x).det =
      (-2:ℝ)^(∑ i : Fin n, i.val) * (Matrix.vandermonde x).det *
        Real.exp (-(∑ i, (x i)^2)) := by
  have hm : gaussianDerivativeMatrix n x =
      Matrix.diagonal (fun i : Fin n => (-2:ℝ)^i.val) *
        gaussianPolynomialMatrix n x * Matrix.diagonal (fun j : Fin n => gaussian (x j)) := by
    ext i j
    simp [gaussianDerivativeMatrix, gaussian_derivative, gaussianPolynomialMatrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    gaussianPolynomialMatrix_det, Finset.prod_pow_eq_pow_sum]
  congr 1
  unfold gaussian
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- The differentiated monomial in a single coordinate.  This is the entry
of the Leibniz expansion of the second differential Vandermonde in (2969). -/
def derivativeMonomial (i j : Nat) (x : ℝ) : ℝ :=
  ((Polynomial.derivative^[i]) (Polynomial.X^j : ℝ[X])).eval x

theorem derivativeMonomial_above {i j : Nat} (h : j < i) (x : ℝ) :
    derivativeMonomial i j x = 0 := by
  unfold derivativeMonomial
  rw [Polynomial.iterate_derivative_eq_zero, Polynomial.eval_zero]
  simpa using h

theorem derivativeMonomial_diagonal (i : Nat) (x : ℝ) :
    derivativeMonomial i i x = (i.factorial : ℝ) := by
  unfold derivativeMonomial
  have hm : IsMonicOfDegree (X^i : ℝ[X]) i := ⟨by simp, Polynomial.monic_X_pow i⟩
  rw [monic_iterated_derivative hm, Polynomial.eval_C]

theorem perm_has_above {n : Nat} {s t : Equiv.Perm (Fin n)} (h : s ≠ t) :
    ∃ i, (t i).val < (s i).val := by
  by_contra! hle
  have hsame : ∑ i : Fin n, (s i).val = ∑ i : Fin n, (t i).val := by
    rw [Equiv.sum_comp s Fin.val, Equiv.sum_comp t Fin.val]
  apply h
  ext i
  by_contra! hi
  have hj : (s i).val < (t i).val := lt_of_le_of_ne (hle i) hi
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (f := fun k => (s k).val)
    (g := fun k => (t k).val) (fun k _ => hle k) ⟨i,Finset.mem_univ _,hj⟩
  omega

theorem differential_permutation_term {n : Nat} (s t : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    (∏ i, derivativeMonomial (s i).val (t i).val (x i)) =
      if s=t then ∏ i : Fin n, (i.val.factorial : ℝ) else 0 := by
  classical
  by_cases he : s=t
  · subst t
    simp only [ite_true, derivativeMonomial_diagonal]
    exact Equiv.prod_comp s (fun i : Fin n => (i.val.factorial : ℝ))
  · simp only [he, ite_false]
    obtain ⟨i,hi⟩ := perm_has_above he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (derivativeMonomial_above hi (x i))

/-- Expanded action of det[∂ᵢʲ] on det[xᵢʲ]. Each term differentiates
the monomial in each coordinate independently. Off-diagonal permutation
pairs vanish identically in the actual coordinates. -/
theorem differential_vandermonde_self (n : Nat) (x : Fin n → ℝ) :
    (∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign s : ℤ):ℝ)*((Equiv.Perm.sign t : ℤ):ℝ)*
        ∏ i, derivativeMonomial (s i).val (t i).val (x i)) =
      (n.factorial : ℝ)*∏ i : Fin n, (i.val.factorial : ℝ) := by
  classical
  have hrow (s : Equiv.Perm (Fin n)) :
      (∑ t : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign s : ℤ):ℝ)*((Equiv.Perm.sign t : ℤ):ℝ)*
          ∏ i, derivativeMonomial (s i).val (t i).val (x i)) =
        ∏ i : Fin n, (i.val.factorial : ℝ) := by
    simp_rw [differential_permutation_term]
    rw [Finset.sum_eq_single s]
    · have hs : ((Equiv.Perm.sign s : ℤ) : ℝ)*((Equiv.Perm.sign s : ℤ):ℝ)=1 := by
        exact_mod_cast Int.units_coe_mul_self (Equiv.Perm.sign s)
      simp only [ite_true, hs, one_mul]
    · intro t _ hts
      simp [Ne.symm hts]
    · simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

end
end LinIsing.UISDC.Gaussian
