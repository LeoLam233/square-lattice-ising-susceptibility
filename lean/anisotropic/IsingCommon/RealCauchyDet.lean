import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ordinary finite Cauchy determinants

All statements work over a field. They will be used twice, for the two
reflection blocks on the signed periodic grid. No Cauchy-theta identity
is needed. Repetitions inside a list of abscissae are allowed: both sides
of the formula then vanish.
-/
namespace LinIsing.UISDC.RealSpin.Cauchy
noncomputable section
open Matrix
open scoped BigOperators
variable {𝕜 : Type*} [Field 𝕜] {n : ℕ}

def mat (x y : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j => (x i - y j)⁻¹

theorem scaled (F : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n → 𝕜) :
    (Matrix.of fun i j => a i * (b j * F i j)).det =
      (∏ i, a i) * ((∏ j, b j) * F.det) := by
  rw [← Matrix.det_mul_row b F, ← Matrix.det_mul_column a]
  rfl

theorem polarize {u v a b : 𝕜} (hu : u ≠ b) (hv : a ≠ v) (h : u ≠ v) :
    (u-v)⁻¹ + (-(a-b)/(u-b)) * (a-v)⁻¹ =
      ((a-u)/(u-b)) * (((v-b)/(a-v)) * (u-v)⁻¹) := by
  have h₁ := sub_ne_zero.mpr hu
  have h₂ := sub_ne_zero.mpr hv
  have h₃ := sub_ne_zero.mpr h
  field_simp
  ring

theorem step (x y : Fin (n+1) → 𝕜) (h : ∀ i j, x i ≠ y j) :
    (mat x y).det = (x 0-y 0)⁻¹ *
      ((∏ i : Fin n, (x 0-x i.succ)/(x i.succ-y 0)) *
        ((∏ j : Fin n, (y j.succ-y 0)/(x 0-y j.succ)) *
          (mat (x ∘ Fin.succ) (y ∘ Fin.succ)).det)) := by
  let a := fun i : Fin n => (x 0-x i.succ)/(x i.succ-y 0)
  let b := fun j : Fin n => (y j.succ-y 0)/(x 0-y j.succ)
  let c : Fin (n+1) → 𝕜 := Fin.cons (0:𝕜) (fun i : Fin n => -(x 0-y 0)/(x i.succ-y 0))
  let B := mat x y
  let A := Matrix.of fun i j => B i j + c i * B 0 j
  have e : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (Fin.cons_zero _ _) (fun _ _ => rfl)
  have e₀ : A 0 0 = (x 0-y 0)⁻¹ := by simp [A,c,B,mat]
  have e₁ (i : Fin n) : A i.succ 0 = 0 := by
    simp only [A,B,c,mat,Matrix.of_apply,Fin.cons_succ]
    have h₁ := sub_ne_zero.mpr (h i.succ 0)
    have h₂ := sub_ne_zero.mpr (h 0 0)
    field_simp
    ring
  have e₂ : A.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j => a i * (b j * mat (x ∘ Fin.succ) (y ∘ Fin.succ) i j) := by
    ext i j
    simp only [A,B,c,mat,Matrix.of_apply,Fin.cons_succ,Matrix.submatrix_apply,a,b,
      Function.comp_apply]
    exact polarize (h i.succ 0) (h 0 j.succ) (h i.succ j.succ)
  change B.det = _
  rw [← e, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [e₁,e₀,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,
    pow_zero,one_mul,Fin.succAbove_zero,e₂,scaled,a,b]

def pairs (f : 𝕜 → 𝕜 → 𝕜) : {m : ℕ} → (Fin m → 𝕜) → 𝕜
  | 0, _ => 1
  | m+1, x => (∏ i : Fin m, f (x 0) (x i.succ)) * pairs f (x ∘ Fin.succ)

def up (x : Fin n → 𝕜) := pairs (fun a b => a-b) x
def down (y : Fin n → 𝕜) := pairs (fun a b => b-a) y
def cross (x y : Fin n → 𝕜) := ∏ i, ∏ j, (x i - y j)

theorem cross_nonzero {x y : Fin n → 𝕜} (h : ∀ i j, x i ≠ y j) : cross x y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (h i j)))

theorem cross_step (x y : Fin (n+1) → 𝕜) :
    cross x y = (x 0-y 0) * (∏ j : Fin n, (x 0-y j.succ)) *
        ((∏ i : Fin n, (x i.succ-y 0)) * cross (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
  unfold cross
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib, Function.comp_apply]

theorem formula (x y : Fin n → 𝕜) (h : ∀ i j, x i ≠ y j) :
    (mat x y).det = up x * down y / cross x y := by
  induction n with
  | zero => simp [up,down,pairs,cross]
  | succ n ih =>
    rw [step x y h, ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i j => h i.succ j.succ),
      cross_step, Finset.prod_div_distrib, Finset.prod_div_distrib]
    unfold up down
    simp only [pairs]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem pairs_ne {f : 𝕜 → 𝕜 → 𝕜} {x : Fin n → 𝕜}
    (h : ∀ i j, i ≠ j → f (x i) (x j) ≠ 0) : pairs f x ≠ 0 := by
  induction n with
  | zero => rw [pairs]; exact one_ne_zero
  | succ n ih =>
    rw [pairs]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h 0 i.succ (Fin.succ_ne_zero i).symm)
      (ih (fun i j hij => h i.succ j.succ (Fin.succ_injective _ |>.ne hij)))

theorem nonsingular (x y : Fin n → 𝕜) (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, x i ≠ y j) : (mat x y).det ≠ 0 := by
  rw [formula x y h]
  apply div_ne_zero _ (cross_nonzero h)
  exact mul_ne_zero (pairs_ne fun i j hij => sub_ne_zero.mpr (hx.ne hij))
    (pairs_ne fun i j hij => sub_ne_zero.mpr (hy.ne hij.symm))

end
end LinIsing.UISDC.RealSpin.Cauchy
