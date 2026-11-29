import IsingCommon.UISDCLocalPeriodGeometry
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi

/-! Selected source declarations for the fixed-momentum Gaussian and beta periods.
The checked dependencies, original byte hashes and source ranges are recorded
in the derivation inventory shipped with this project. -/

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators

theorem polynomial_gaussian_integrable (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul] using hp.fun_add hq
  | monomial n a =>
    have hn : -1 < (n : ℝ) := by have h := Nat.cast_nonneg (α := ℝ) n; linarith
    have h : Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
      simpa only [Real.rpow_natCast, neg_mul, one_mul] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one hn)
    simpa only [Polynomial.eval_monomial, mul_assoc] using h.const_mul a

def gaussianFunctional : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2)
  map_add' p q := by
    simp only [Polynomial.eval_add, add_mul]
    exact integral_add (polynomial_gaussian_integrable p) (polynomial_gaussian_integrable q)
  map_smul' a p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul a _

theorem hasDerivAt_gaussian_weight (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
  convert (((hasDerivAt_id x).pow 2).neg.exp) using 1
  · rfl
  · simp only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one, Nat.cast_ofNat]
    ring

theorem gaussianFunctional_stein (p : ℝ[X]) :
    gaussianFunctional p.derivative = 2 * gaussianFunctional (X * p) := by
  have hleft : Integrable (fun x : ℝ => p.eval x * (-2 * x * Real.exp (-x ^ 2))) := by
    convert (polynomial_gaussian_integrable (X * p)).const_mul (-2) using 1
    ext x
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hright : Integrable (fun x : ℝ => p.derivative.eval x * Real.exp (-x ^ 2)) :=
    polynomial_gaussian_integrable p.derivative
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => p.eval x) (v := fun x : ℝ => Real.exp (-x ^ 2))
    (u' := fun x : ℝ => p.derivative.eval x)
    (v' := fun x : ℝ => -2 * x * Real.exp (-x ^ 2))
    (fun x _ => p.hasDerivAt x) (fun x _ => hasDerivAt_gaussian_weight x)
    hleft hright (polynomial_gaussian_integrable p)
  have he : (fun x : ℝ => p.eval x * (-2 * x * Real.exp (-x ^ 2))) =
      fun x : ℝ => -2 * ((X * p).eval x * Real.exp (-x ^ 2)) := by
    funext x
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring
  rw [he, integral_const_mul] at h
  change -2 * gaussianFunctional (X * p) = -gaussianFunctional p.derivative at h
  linarith

theorem gaussianFunctional_raising (p q : ℝ[X]) :
    gaussianFunctional ((X * p - (1 / 2 : ℝ) • p.derivative) * q) =
      (1 / 2 : ℝ) * gaussianFunctional (p * q.derivative) := by
  have h := gaussianFunctional_stein (p * q)
  rw [Polynomial.derivative_mul, map_add] at h
  have he : (X * p - (1 / 2 : ℝ) • p.derivative) * q =
      X * (p * q) - (1 / 2 : ℝ) • (p.derivative * q) := by
    simp only [smul_eq_C_mul]
    ring
  rw [he, map_sub, map_smul]
  change gaussianFunctional (X * (p * q)) -
    (1 / 2 : ℝ) * gaussianFunctional (p.derivative * q) = _
  linarith

end
end IsingBulk.AnisoF002.NegativeHT.Angular

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators

noncomputable def monicGaussianPoly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * monicGaussianPoly n - (1 / 2 : ℝ) • (monicGaussianPoly n).derivative

theorem monicGaussianPoly_isMonicOfDegree (n : ℕ) :
    IsMonicOfDegree (monicGaussianPoly n) n := by
  induction n with
  | zero => simp [monicGaussianPoly]
  | succ n ih =>
    have hX : IsMonicOfDegree (X * monicGaussianPoly n) (n + 1) := by
      simpa only [add_comm] using (isMonicOfDegree_X ℝ).mul ih
    exact hX.sub (calc
      ((1 / 2 : ℝ) • (monicGaussianPoly n).derivative).natDegree ≤
          (monicGaussianPoly n).derivative.natDegree := natDegree_smul_le _ _
      _ ≤ (monicGaussianPoly n).natDegree :=
        (natDegree_derivative_le _).trans (Nat.sub_le _ _)
      _ = n := ih.natDegree_eq
      _ < n + 1 := Nat.lt_succ_self n)

theorem gaussianFunctional_monic_mul (n : ℕ) (p : ℝ[X]) :
    gaussianFunctional (monicGaussianPoly n * p) =
      (1 / 2 : ℝ) ^ n * gaussianFunctional (Polynomial.derivative^[n] p) := by
  induction n generalizing p with
  | zero => simp [monicGaussianPoly]
  | succ n ih =>
    rw [monicGaussianPoly, gaussianFunctional_raising, ih, Function.iterate_succ_apply,
      pow_succ]
    ring

theorem monic_iterated_derivative {p : ℝ[X]} {n : ℕ} (hp : IsMonicOfDegree p n) :
    Polynomial.derivative^[n] p = C (n.factorial : ℝ) := by
  ext k
  rw [coeff_iterate_derivative, coeff_C]
  by_cases hk : k = 0
  · subst k
    have hc : p.coeff n = 1 := by
      rw [← hp.natDegree_eq]
      exact hp.monic.coeff_natDegree
    simp [hc, Nat.descFactorial_self]
  · have hc : p.coeff (k + n) = 0 := coeff_eq_zero_of_natDegree_lt (by
      rw [hp.natDegree_eq]
      omega)
    simp [hc, hk]

theorem gaussianFunctional_C (c : ℝ) :
    gaussianFunctional (C c) = c * Real.sqrt Real.pi := by
  change (∫ x : ℝ, (C c).eval x * Real.exp (-x ^ 2)) = _
  simp only [Polynomial.eval_C, integral_const_mul]
  congr 1
  simpa only [neg_mul, one_mul, div_one] using integral_gaussian 1

end
end IsingBulk.AnisoF002.NegativeHT.Angular

namespace IsingBulk.AnisoF002.NegativeHT.Angular
noncomputable section
open MeasureTheory Polynomial Matrix
open scoped BigOperators

def gaussianPolynomialMatrix (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (monicGaussianPoly i.val).eval (x j)

def gaussianNorm (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi

theorem gaussianPolynomialMatrix_det {n : ℕ} (x : Fin n → ℝ) :
    (gaussianPolynomialMatrix n x).det = (Matrix.vandermonde x).det := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun i : Fin n => monicGaussianPoly i.val)
    (fun i => (monicGaussianPoly_isMonicOfDegree i.val).natDegree_eq)
    (fun i => (monicGaussianPoly_isMonicOfDegree i.val).monic)
  calc
    (gaussianPolynomialMatrix n x).det = (gaussianPolynomialMatrix n x)ᵀ.det :=
      (Matrix.det_transpose _).symm
    _ = (Matrix.vandermonde x).det := h.symm

theorem vandermonde_det_sq {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.vandermonde x).det ^ 2 = RegularTail.vandermondeSquared x := by
  classical
  rw [Matrix.det_vandermonde]
  simp only [← Finset.prod_pow]
  unfold RegularTail.vandermondeSquared Isotropic.indexPairs
  rw [Finset.prod_filter, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs
  · ring
  · rfl

end
end IsingBulk.AnisoF002.NegativeHT.Angular
