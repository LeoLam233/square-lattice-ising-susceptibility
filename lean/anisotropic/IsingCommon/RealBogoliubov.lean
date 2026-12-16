import IsingCommon.RealSpinWeights
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Recover all normalized vacuum matrix elements from the two mixed
anticommutators. No assumption on a Fock representation is needed:
the rank and trace of the vacuum are calculated in the actual spin space. -/
namespace LinIsing.UISDC.RealSpin.CAR
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {ι κ Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype κ]
variable {A : ι → Op Ω} {B : κ → Op Ω}
variable {D C : Matrix ι κ ℂ} {H : Matrix ι κ ℂ} {M : Matrix ι ι ℂ}

def rotate (H : Matrix ι κ ℂ) (B : κ → Op Ω) (i : ι) := ∑ j,H i j • B j

theorem rotate_cross (H : Matrix ι κ ℂ)
    (h : ∀ i j, B j * A i + A i * B j = D i j • 1) (i k : ι) :
    rotate H B i * A k + A k * rotate H B i = (H * Dᵀ) i k • 1 := by
  simp only [rotate,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,←smul_add,h,smul_smul,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.sum_smul]

theorem rotate_adjoint (H : Matrix ι κ ℂ)
    (h : ∀ i j, (B j)ᴴ * A i + A i * (B j)ᴴ = D i j • 1) (i k : ι) :
    rotate H B i * (A k)ᴴ + (A k)ᴴ * rotate H B i = (H * Dᴴ) i k • 1 := by
  have e (i j) : B j * (A i)ᴴ + (A i)ᴴ * B j = (Dᴴ)ᵀ i j • 1 := by
    have w := congrArg Matrix.conjTranspose (h i j)
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      add_comm] at w
    exact w
  simpa only [Matrix.transpose_transpose] using
    rotate_cross (A:=fun j => (A j)ᴴ) H e i k

omit [DecidableEq Ω] in
theorem rotate_odd {T : Op Ω} (H : Matrix ι κ ℂ)
    (hb : ∀ i, T * B i = -(B i * T)) (i : ι) :
    T * rotate H B i = -(rotate H B i * T) := by
  simp only [rotate, Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,
    hb,smul_neg,Finset.sum_neg_distrib]

theorem System.localδ [DecidableEq ι] (ha : System A) (i j : ι) :
    A i * (A j)ᴴ + (A j)ᴴ * A i = (1 : Matrix ι ι ℂ) i j • 1 := by
  by_cases e : i = j
  · subst j
    rw [Matrix.one_apply_eq,one_smul,ha.localCAR]
  · rw [Matrix.one_apply_ne e,zero_smul,ha.mixed i j e,neg_add_cancel]

theorem parity_vacuum {T : Op Ω} (hT : Tᴴ = T)
    (h : ∀ i, T * A i = -(A i * T)) (l : List ι) :
    T * vacuum A l = vacuum A l * T := by
  apply word_commute
  intro i _
  have a := congrArg Matrix.conjTranspose (h i)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hT] at a
  rw [block,←mul_assoc,h,neg_mul,mul_assoc,neg_eq_iff_eq_neg,
    mul_assoc,a,mul_neg,neg_neg]

theorem bogoliubov [DecidableEq ι] {l : List ι} {m : List κ}
    (ha : System A) (hb : System B) (hl : l.Nodup) (hm : ∀ i, i ∈ m)
    (hd : Fintype.card Ω = 2 ^ l.length)
    {T : Op Ω} (hT : T * T = 1) (ht : Tᴴ = T)
    (pa : ∀ i, T * A i = -(A i * T)) (pb : ∀ i, T * B i = -(B i * T))
    (d : ∀ i j, (B j)ᴴ * A i + A i * (B j)ᴴ = D i j • 1)
    (c : ∀ i j, B j * A i + A i * B j = C i j • 1)
    (inv : H * Dᴴ = 1) (rel : H * Cᵀ = M) :
    Wick.Modes A (rotate H B) (coeff (vacuum A l) (vacuum B m)) (fun i j => M i j) := by
  apply coeff_modes ha
  · intro i
    simp only [rotate, Finset.sum_mul,smul_mul_assoc,hb.kill (hm _),smul_zero,Finset.sum_const_zero]
  · intro i
    have hz : T * (rotate H B i - A i) = -((rotate H B i - A i)*T) := by
      rw [mul_sub,sub_mul,rotate_odd H pb,pa,neg_sub_neg,neg_sub]
    have hk (j : ι) (_ : j ∈ l) :
        (rotate H B i - A i) * (A j)ᴴ = -((A j)ᴴ * (rotate H B i - A i)) := by
      have e := rotate_adjoint H d i j
      rw [inv,←ha.localδ] at e
      rw [sub_mul,mul_sub,←add_eq_zero_iff_eq_neg]
      exact (show _ = _ by
        rw [sub_add_sub_comm,e,sub_self])
    have z := replace_on_left ha hl hd hT (parity_vacuum ht pa l) hz hk
    rwa [mul_sub,sub_eq_zero] at z
  · intro i j
    rw [rotate_cross H c,rel]

theorem solve_cross [Fintype ι] [DecidableEq ι] {D C M : Matrix ι ι ℂ}
    (hd : D.det ≠ 0) (hi : Dᴴ = -Dᵀ) (hs : Mᵀ = -M) (hc : M * D = C) :
    ∃ H : Matrix ι ι ℂ, H * Dᴴ = 1 ∧ H * Cᵀ = M := by
  have h' : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  have k : (D⁻¹)ᴴ * Dᴴ = 1 := by rw [←Matrix.conjTranspose_mul,h',Matrix.conjTranspose_one]
  refine ⟨(D⁻¹)ᴴ,k,?_⟩
  rw [←hc,Matrix.transpose_mul,hs,Matrix.mul_neg,←Matrix.neg_mul,←hi,←mul_assoc,k,one_mul]

end
end LinIsing.UISDC.RealSpin.CAR
