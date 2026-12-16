import IsingCommon.RealCauchyDet
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Field

/-!
# The transformed evaluation row of a Cauchy matrix

Lagrange interpolation at reciprocal abscissae replaces both an elliptic
matrix inverse and any residue argument. The suffix-free formula keeps
all constants, including the one-body normalizations.
-/
namespace LinIsing.UISDC.RealSpin.Cauchy
noncomputable section
open Matrix Finset Polynomial
open scoped BigOperators
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
variable (x y : ι → 𝕜)

def rev (t : 𝕜) := ∏ i, (1-t*x i)
def node (i : ι) := ∏ j ∈ univ.erase i, (x i-x j)
def value (i : ι) := ∏ j, (x i-y j)
def coeff (t : 𝕜) (i : ι) :=
  value x y i / node x i * (rev x t / rev y t) / (1-t*x i)

theorem interp (hx : Function.Injective x) (q : ι) (z : 𝕜) :
    (∑ i, (∏ j ∈ univ.erase q, (x i-y j)) *
      (∏ k ∈ univ.erase i, ((x i-x k)⁻¹ * (z-x k)))) =
      ∏ j ∈ univ.erase q, (z-y j) := by
  have hd : (Lagrange.nodal (univ.erase q) y).degree < (univ : Finset ι).card := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast Finset.card_erase_lt_of_mem (mem_univ q)
  have h := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hx.injOn hd)
  simp only [Lagrange.eval_nodal, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X] at h
  exact h.symm

theorem reciprocal (hx : Function.Injective x) (q : ι) {t : 𝕜} (ht : t ≠ 0) :
    (∑ i, (∏ j ∈ univ.erase q, (x i-y j)) *
      (∏ k ∈ univ.erase i, ((x i-x k)⁻¹ * (1-t*x k)))) =
      ∏ j ∈ univ.erase q, (1-t*y j) := by
  have e (b : 𝕜) : 1-t*b = t * (t⁻¹-b) := by rw [mul_sub,mul_inv_cancel₀ ht]
  have h := congrArg (t ^ (Fintype.card ι - 1) * ·) (interp x y hx q t⁻¹)
  simp only [e,Finset.prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ _),card_univ]
  simpa only [Finset.mul_sum, mul_assoc,mul_left_comm,mul_comm,Finset.prod_mul_distrib] using h

theorem coeff_row (h : ∀ i j, x i ≠ y j) {t : 𝕜} (hr : ∀ i, 1-t*x i ≠ 0)
    (q i : ι) :
    coeff x y t i * (x i-y q)⁻¹ =
      ((∏ j ∈ univ.erase q, (x i-y j)) * ∏ k ∈ univ.erase i, ((x i-x k)⁻¹ * (1-t*x k))) /
        rev y t := by
  have e : value x y i = (x i-y q) * ∏ j ∈ univ.erase q, (x i-y j) :=
    (Finset.mul_prod_erase _ _ (mem_univ q)).symm
  have f : rev x t = (1-t*x i) * ∏ k ∈ univ.erase i, (1-t*x k) :=
    (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  unfold coeff
  rw [e,f,Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hq := sub_ne_zero.mpr (h i q)
  have hi := hr i
  unfold node
  simp only [div_eq_mul_inv]
  calc
    _ = (1-t*x i) * (1-t*x i)⁻¹ * ((x i-y q) * (x i-y q)⁻¹) *
        ((∏ j ∈ univ.erase q, (x i-y j)) *
          ((∏ k ∈ univ.erase i, (x i-x k))⁻¹ * (∏ k ∈ univ.erase i, (1-t*x k))) * (rev y t)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hi,mul_inv_cancel₀ hq,one_mul,one_mul]

theorem inverse_row (hx : Function.Injective x) (h : ∀ i j, x i ≠ y j)
    {t : 𝕜} (ht : t ≠ 0) (hr : ∀ i, 1-t*x i ≠ 0) (hs : ∀ i, 1-t*y i ≠ 0)
    (q : ι) :
    ∑ i, coeff x y t i * (x i-y q)⁻¹ = (1-t*y q)⁻¹ := by
  simp_rw [coeff_row x y h hr q, ← Finset.sum_div]
  rw [reciprocal x y hx q ht]
  have e : rev y t = (1-t*y q) * ∏ k ∈ univ.erase q, (1-t*y k) :=
    (Finset.mul_prod_erase _ _ (mem_univ q)).symm
  have hq : (∏ j ∈ univ.erase q, (1-t*y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  rw [e,div_eq_mul_inv,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hq,one_mul]

end
end LinIsing.UISDC.RealSpin.Cauchy
