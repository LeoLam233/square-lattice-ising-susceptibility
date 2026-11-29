import IsingCommon.UISDCLocalGaussianDerivatives

/-! Applying the two differential Vandermonde identities to the actual integral.
Each permutation term is integrated by parts in its own coordinate. -/
namespace LinIsing.UISDC.Gaussian
noncomputable section
open MeasureTheory Polynomial Matrix
open IsingBulk.AnisoF002.NegativeHT.Angular
open scoped BigOperators

/-- Repeated one-dimensional Gaussian integration by parts for a literal
Gaussian derivative and an arbitrary polynomial test function. -/
theorem integral_gaussian_derivative_polynomial (i : ℕ) (p : ℝ[X]) :
    (∫ x : ℝ, iteratedDeriv i gaussian x * p.eval x) =
      (-1 : ℝ)^i * gaussianFunctional (Polynomial.derivative^[i] p) := by
  have he (x : ℝ) : iteratedDeriv i gaussian x * p.eval x =
      (-2:ℝ)^i * ((monicGaussianPoly i*p).eval x * Real.exp (-x^2)) := by
    rw [gaussian_derivative, Polynomial.eval_mul]
    unfold gaussian
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change (-2:ℝ)^i * gaussianFunctional (monicGaussianPoly i*p) = _
  rw [gaussianFunctional_monic_mul, ← mul_assoc, ← mul_pow]
  norm_num

def ibpTerm {n : ℕ} (s t : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∏ i, iteratedDeriv (s i).val gaussian (x i) * (x i)^(t i).val

theorem ibpTerm_integrable {n : ℕ} (s t : Equiv.Perm (Fin n)) : Integrable (ibpTerm s t) := by
  apply Integrable.fintype_prod (μ := fun _ : Fin n => volume)
    (f := fun i x => iteratedDeriv (s i).val gaussian x * x^(t i).val)
  intro i
  have hh := (polynomial_gaussian_integrable (monicGaussianPoly (s i).val * X^(t i).val)).const_mul
    ((-2 : ℝ)^(s i).val)
  convert hh using 1
  ext x
  rw [gaussian_derivative]
  simp only [gaussian, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The product of all differentiated monomials is either constant or identically
zero, because the two permutations have the same sum of orders. -/
theorem ibpTerm_integral {n : ℕ} (s t : Equiv.Perm (Fin n)) :
    (∫ x : Fin n → ℝ, ibpTerm s t x) =
      (-1 : ℝ)^(∑ i : Fin n, i.val) * (Real.sqrt Real.pi)^n *
      ∏ i, derivativeMonomial (s i).val (t i).val (0 : ℝ) := by
  classical
  unfold ibpTerm
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (x : ℝ) => iteratedDeriv (s i).val gaussian x * x^(t i).val)]
  have oneD (i : Fin n) : (∫ x : ℝ, iteratedDeriv (s i).val gaussian x * x^(t i).val) =
      (-1 : ℝ)^(s i).val * gaussianFunctional (Polynomial.derivative^[(s i).val] (X^(t i).val)) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      integral_gaussian_derivative_polynomial (s i).val (X^(t i).val)
  simp_rw [oneD]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp s Fin.val,
    mul_assoc]
  congr 1
  by_cases h : s=t
  · subst t
    have hfun (i : Fin n) : gaussianFunctional (Polynomial.derivative^[(s i).val] (X^(s i).val)) =
        Real.sqrt Real.pi * derivativeMonomial (s i).val (s i).val 0 := by
      have hm : IsMonicOfDegree (X^(s i).val : ℝ[X]) (s i).val :=
        ⟨by simp, Polynomial.monic_X_pow _⟩
      rw [monic_iterated_derivative hm, gaussianFunctional_C, derivativeMonomial_diagonal, mul_comm]
    simp_rw [hfun]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ := perm_has_above h
    have hpoly : Polynomial.derivative^[(s i).val] (X^(t i).val : ℝ[X])=0 := by
      apply Polynomial.iterate_derivative_eq_zero
      simpa using hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show gaussianFunctional
        (Polynomial.derivative^[(s i).val] (X^(t i).val)) = 0 by rw [hpoly, map_zero]),
      Finset.prod_eq_zero (Finset.mem_univ i) (derivativeMonomial_above hi 0), mul_zero]

def signedTerm {n : ℕ} (s t : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign s : ℤ):ℝ) * ((Equiv.Perm.sign t : ℤ):ℝ)

theorem gaussian_mixed_determinant_expansion {n : ℕ} (x : Fin n → ℝ) :
    (gaussianDerivativeMatrix n x).det * (Matrix.vandermonde x).det =
      ∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n), signedTerm s t * ibpTerm s t x := by
  classical
  nth_rw 1 [← Matrix.det_transpose (Matrix.vandermonde x)]
  simp only [Matrix.det_apply', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [ibpTerm, Finset.prod_mul_distrib, gaussianDerivativeMatrix, signedTerm,
    Matrix.transpose_apply, Matrix.vandermonde_apply]
  ring

/-- The actual integration-by-parts identity uses both differential
Vandermondes. A mismatch of permutations contributes zero after Fubini. -/
theorem integral_mixed_derivative_determinant (n : ℕ) :
    (∫ x : Fin n → ℝ, (gaussianDerivativeMatrix n x).det * (Matrix.vandermonde x).det) =
      (-1 : ℝ)^(∑ i : Fin n, i.val) * (Real.sqrt Real.pi)^n *
      ((n.factorial : ℝ) * ∏ i : Fin n, (i.val.factorial : ℝ)) := by
  classical
  simp_rw [gaussian_mixed_determinant_expansion]
  rw [integral_finsetSum]
  · have row (s : Equiv.Perm (Fin n)) :
        (∫ x : Fin n → ℝ, ∑ t : Equiv.Perm (Fin n), signedTerm s t * ibpTerm s t x) =
        (-1 : ℝ)^(∑ i : Fin n, i.val) * (Real.sqrt Real.pi)^n *
        ∑ t : Equiv.Perm (Fin n), signedTerm s t *
          ∏ i, derivativeMonomial (s i).val (t i).val (0:ℝ) := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, ibpTerm_integral]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      · exact fun t _ => (ibpTerm_integrable s t).const_mul _
    simp_rw [row]
    rw [←Finset.mul_sum, ←differential_vandermonde_self n (fun _ => 0)]
    rfl
  · intro s _
    apply integrable_finsetSum
    exact fun t _ => (ibpTerm_integrable s t).const_mul _

/-- The unrestricted ∆² Gaussian integral, evaluated by the two
actual differential identities and integration by parts, as at 2964–2976. -/
theorem vandermonde_gaussian_original (n : ℕ) :
    (∫ x : Fin n → ℝ, Real.exp (-(∑ i, (x i)^2)) *
      IsingBulk.AnisoF002.RegularTail.vandermondeSquared x) =
      (n.factorial : ℝ)*∏ i : Fin n, gaussianNorm i.val := by
  have h := integral_mixed_derivative_determinant n
  have point (x : Fin n → ℝ) :
      (gaussianDerivativeMatrix n x).det * (Matrix.vandermonde x).det =
      (-2 : ℝ)^(∑ i : Fin n, i.val) * (Real.exp (-(∑ i, (x i)^2)) *
        IsingBulk.AnisoF002.RegularTail.vandermondeSquared x) := by
    rw [gaussian_derivative_determinant, ← vandermonde_det_sq]
    ring
  simp_rw [point] at h
  rw [integral_const_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero (∑ i : Fin n, i.val) (show (-2:ℝ)≠0 by norm_num))
  rw [h]
  simp only [gaussianNorm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [show (-1:ℝ) = (-2)*(1/2) by norm_num, mul_pow]
  ring

end
end LinIsing.UISDC.Gaussian
