import IsingCommon.RealFanSums
import IsingCommon.RealCauchyInterpolation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Half-grid interpolation constants from the orthogonality of two
distinct antiperiodic Fourier columns. No Chebyshev normalization or
external summation formula is required. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open Matrix Finset Polynomial
open scoped Matrix BigOperators

namespace Cauchy
variable {m : ℕ} {x y : Fin m → ℝ}

theorem node_test (hx : Function.Injective x) (h : ∀ i j, x i ≠ y j) (q : Fin m) :
    ∑ i, value x y i / node x i * (x i-y q)⁻¹ = 1 := by
  have hd : ((univ : Finset (Fin m)).card : WithBot ℕ) =
      (Lagrange.nodal (univ.erase q) y).degree + 1 := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast (card_erase_add_one (mem_univ q)).symm
  have a := Lagrange.leadingCoeff_eq_sum hx.injOn hd
  rw [Lagrange.nodal_monic.leadingCoeff] at a
  rw [a]
  apply Finset.sum_congr rfl
  intro i _
  have e : value x y i = (x i-y q) * ∏ j ∈ univ.erase q,(x i-y j) :=
    (Finset.mul_prod_erase _ _ (mem_univ q)).symm
  have b := sub_ne_zero.mpr (h i q)
  rw [e,Lagrange.eval_nodal,node]
  field_simp

theorem node_unique (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, x i ≠ y j) {u : Fin m → ℝ}
    (hu : ∀ q, ∑ i, u i * (x i-y q)⁻¹ = 1) (i : Fin m) :
    value x y i / node x i = u i := by
  have a : IsUnit (mat x y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (nonsingular x y hx hy h))
  have e : (fun j => value x y j/node x j) = u := by
    apply (Matrix.vecMul_injective_iff_isUnit.mpr a)
    funext q
    exact (node_test hx h q).trans (hu q).symm
  exact congrFun e i

end Cauchy

namespace Curve
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem ref_opposite (n : ℕ) (θ φ : ℝ) :
    refReal n θ φ * refReal n θ (-φ) = -2 / (n:ℝ)^2 * (Real.cos θ - Real.cos φ)⁻¹ := by
  have a : plus θ (-φ) = -minus θ φ := by
    simp only [plus,minus,s,c,neg_div,Real.sin_neg,Real.cos_neg]
    ring
  rw [refReal,refReal,Real.cos_neg,a]
  by_cases e : Real.cos θ = Real.cos φ
  · simp [e]
  have k := sub_ne_zero.mpr e
  calc
    _ = -4 / (n:ℝ)^2 * (plus θ φ * minus θ φ) / (Real.cos θ - Real.cos φ)^2 := by
      simp only [div_eq_mul_inv,←inv_pow];ring
    _ = _ := by rw [plus_minus];field_simp;norm_num

namespace Fan
variable (u : Fan m n)
theorem inv_cos_sum (j : Fin m) : ∑ i, (Real.cos (u.θ i)-u.B j)⁻¹ = 0 := by
  have a := congrArg (fun M => M (u.l j) (u.r j)) (ref_orthogonal u.hp u.ha u.pi u.ai)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,refMat,Matrix.of_apply,u.aneg,
    Matrix.one_apply,u.lr_ne,ite_false,ref_opposite,←Finset.mul_sum] at a
  have hn : 0 < n := NeZero.pos n
  have t : -2/(n:ℝ)^2 ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  exact (mul_eq_zero.mp a).resolve_left t

theorem corrected_row (b : Bool) (j : Fin m) :
    ∑ i, (endSign b * 2 / (n:ℝ)) * halfBasis b (u.θ i) ^ 2 *
      (Real.cos (u.θ i)-u.B j)⁻¹ = 1 := by
  have hn : 0 < n := NeZero.pos n
  have es : endSign b ^ 2 = 1 := by cases b <;> norm_num [endSign]
  have he (i : Fin n) :
      (endSign b * 2 / (n:ℝ)) * halfBasis b (u.θ i) ^ 2 *
        (Real.cos (u.θ i)-u.B j)⁻¹ =
      (n:ℝ)⁻¹ + ((endSign b + u.B j) / n) * (Real.cos (u.θ i)-u.B j)⁻¹ := by
    have e := sub_ne_zero.mpr (cos_opposite (u.hp i) (u.ha (u.l j)))
    change Real.cos (u.θ i) - u.B j ≠ 0 at e
    field_simp
    linear_combination endSign b * halfBasis_sq b (u.θ i) + Real.cos (u.θ i) * es
  simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,u.inv_cos_sum,mul_zero,add_zero,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem node_formula (b : Bool) (i : Fin m) :
    Cauchy.value (u.A b) u.B i / Cauchy.node (u.A b) i =
      endSign b * 2 / n * mult i * halfBasis b (u.X b i) ^ 2 := by
  apply Cauchy.node_unique (u.ainj b) u.binj (u.AB b) (u:=fun k =>
    endSign b * 2 / n * mult k * halfBasis b (u.X b k) ^ 2)
  intro j
  have a := u.corrected_row b j
  rw [←a]
  have t := u.side_sum b (fun θ => (Real.cos θ-u.B j)⁻¹) (by simp)
  simp only [mul_assoc,←Finset.mul_sum,A]
  rw [t]
  simp only [mul_assoc]

end Fan
end Curve
end
end LinIsing.UISDC.RealSpin
