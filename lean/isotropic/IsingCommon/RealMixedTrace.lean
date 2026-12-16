import IsingCommon.RealCARSectors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Mixed exterior trace by anticommutation and Laplace expansion

The second family need not even satisfy CAR: the only required identities
are skewness of X and the scalar cross anticommutators of X,Y. Moving X₀
around the trace cancels the uncontracted term with the opposite sign.
This accounts for the factor of two at every step of the induction.
-/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
def front (X : Fin n → Op Ω) := (List.ofFn X).prod
def back (X : Fin n → Op Ω) := (List.ofFn X).reverse.prod
theorem front_succ (X : Fin (n+1) → Op Ω) : front X = X 0 * front (X ∘ Fin.succ) := by
  simp only [front, List.ofFn_succ, List.prod_cons, Function.comp_def]
theorem back_succ (X : Fin (n+1) → Op Ω) : back X = back (X ∘ Fin.succ) * X 0 := by
  simp only [back, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
    Function.comp_def]

theorem skip_succ (X : Fin (n+2) → Op Ω) (j : Fin (n+1)) :
    back (X ∘ j.succ.succAbove) = back ((X ∘ Fin.succ) ∘ j.succAbove) * X 0 := by
  rw [back_succ]
  simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

theorem move_left (X : Fin n → Op Ω) (T : Op Ω) (h : ∀ i, X i * T = -(T * X i)) :
    front X * T = ((-1:ℂ)^n) • (T * front X) := by
  induction n with
  | zero => simp [front]
  | succ n ih =>
    rw [front_succ, mul_assoc, ih (X ∘ Fin.succ) (fun i => h i.succ), mul_smul_comm, ← mul_assoc, h,
      neg_mul, mul_assoc, pow_succ, mul_neg_one, neg_smul, smul_neg]

theorem move_back (T : Op Ω) (Y : Fin (n+1) → Op Ω) (c : Fin (n+1) → ℂ)
    (h : ∀ j, Y j * T + T * Y j = c j • 1) :
    back Y * T = ((-1:ℂ)^(n+1)) • (T * back Y) +
      ∑ j : Fin (n+1), ((-1:ℂ)^(j:ℕ) * c j) • back (Y ∘ j.succAbove) := by
  induction n with
  | zero =>
    have e := eq_sub_of_add_eq (h 0)
    simp [back,e]
    abel
  | succ n ih =>
    have e := eq_sub_of_add_eq (h 0)
    rw [back_succ, mul_assoc, e, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ih (Y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun j => h j.succ), add_mul, smul_mul_assoc, Finset.sum_mul]
    conv => rhs; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ,
      skip_succ, Function.comp_apply, pow_succ, mul_neg_one, neg_mul, neg_smul,
      smul_mul_assoc, mul_assoc, Finset.sum_neg_distrib]
    abel

theorem trace_step (X Y : Fin (n+1) → Op Ω) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hx : ∀ i j, X i * X j = -(X j * X i))
    (hd : ∀ i j, Y j * X i + X i * Y j = D i j • 1) :
    2 * (front X * back Y).trace = ∑ j : Fin (n+1), (-1:ℂ)^(j:ℕ) * D 0 j *
      (front (X ∘ Fin.succ) * back (Y ∘ j.succAbove)).trace := by
  let V := front (X ∘ Fin.succ)
  let W := back Y
  have e₁ : (front X * W).trace = (V * (W * X 0)).trace := by
    rw [front_succ, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have e₂ : V * X 0 = ((-1:ℂ)^n) • (X 0 * V) := move_left _ _ (fun i => hx i.succ 0)
  have e₃ : ((-1:ℂ)^(n+1)) * ((-1:ℂ)^n) = -1 := by
    rw [pow_succ, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have e₄ : V * (W * X 0) = -(front X * W) +
      ∑ j : Fin (n+1), ((-1:ℂ)^(j:ℕ) * D 0 j) • (V * back (Y ∘ j.succAbove)) := by
    have k : W * X 0 = _ := move_back _ _ _ (hd 0)
    rw [k, mul_add, mul_smul_comm, ← mul_assoc, e₂, smul_mul_assoc, smul_smul, e₃,
      neg_smul, one_smul, front_succ, Finset.mul_sum]
    simp only [mul_smul_comm]
    rfl
  rw [e₄, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sum] at e₁
  simp only [Matrix.trace_smul, smul_eq_mul] at e₁
  change 2 * (front X * W).trace = ∑ j : Fin (n+1), (-1:ℂ)^(j:ℕ) * D 0 j *
    (V * back (Y ∘ j.succAbove)).trace
  linear_combination e₁

theorem trace_contract (X Y : Fin n → Op Ω) (D : Matrix (Fin n) (Fin n) ℂ)
    (hx : ∀ i j, X i * X j = -(X j * X i))
    (hd : ∀ i j, Y j * X i + X i * Y j = D i j • 1) :
    (2:ℂ)^n * (front X * back Y).trace = Fintype.card Ω * D.det := by
  induction n with
  | zero => simp [front,back]
  | succ n ih =>
    rw [pow_succ, mul_assoc, trace_step X Y D hx hd, Matrix.det_succ_row_zero,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm, ih (X ∘ Fin.succ) (Y ∘ j.succAbove) (D.submatrix Fin.succ j.succAbove)
      (fun i k => hx i.succ k.succ) (fun i k => hd i.succ (j.succAbove k)), mul_left_comm]

theorem trace_contract_exact (X Y : Fin n → Op Ω) (D : Matrix (Fin n) (Fin n) ℂ)
    (hx : ∀ i j, X i * X j = -(X j * X i))
    (hd : ∀ i j, Y j * X i + X i * Y j = D i j • 1)
    (hcard : Fintype.card Ω = 2 ^ n) :
    (front X * back Y).trace = D.det := by
  apply mul_left_cancel₀ (show (2:ℂ)^n ≠ 0 from pow_ne_zero _ two_ne_zero)
  rw [trace_contract X Y D hx hd, hcard]
  norm_cast

end
end LinIsing.UISDC.RealSpin.CAR
