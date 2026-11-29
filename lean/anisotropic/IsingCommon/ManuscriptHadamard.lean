import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The row-norm Hadamard estimate used in both source proofs.
Gram–Schmidt gives a triangular coordinate matrix and the unitary basis
change has determinant of norm one; each diagonal projection is bounded
by the original Euclidean row length. -/
noncomputable section
namespace LinIsing.ManuscriptHadamard
open InnerProductSpace
open scoped BigOperators ComplexInnerProductSpace

theorem row_hadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖≤∏ i, Real.sqrt (∑ j,‖M i j‖^2) := by
  let row : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (M i)
  let standard := EuclideanSpace.basisFun (Fin n) ℂ
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n))=Fintype.card (Fin n) := by simp
  let adapted := gramSchmidtOrthonormalBasis hdim row
  have hM : standard.toBasis.toMatrix row=M.transpose := by ext i j; rfl
  have hdet : (standard.toBasis.toMatrix row).det=standard.toBasis.det adapted*adapted.toBasis.det row := by
    rw [Module.Basis.det_apply,Module.Basis.det_apply,←Matrix.det_mul]
    exact congrArg Matrix.det (standard.toBasis.toMatrix_mul_toMatrix adapted.toBasis row).symm
  rw [←Matrix.det_transpose M,←hM,hdet,norm_mul,OrthonormalBasis.det_to_matrix_orthonormalBasis,one_mul]
  rw [show adapted.toBasis.det row=∏ i,inner ℂ (adapted i) (row i) from gramSchmidtOrthonormalBasis_det hdim row,
    norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  calc
    _ ≤ ‖adapted i‖*‖row i‖ := norm_inner_le_norm _ _
    _ = Real.sqrt (∑ j,‖M i j‖^2) := by rw [adapted.orthonormal.norm_eq_one i,one_mul,EuclideanSpace.norm_eq]

theorem row_bound_by_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (K : Fin n → ℝ)
    (hK : ∀ i,0≤K i) (hentry : ∀ i j, ‖M i j‖≤K i) :
    ‖M.det‖≤(Real.sqrt n)^n*∏ i,K i := by
  apply (row_hadamard M).trans
  rw [show (Real.sqrt n)^n=∏ _i : Fin n,Real.sqrt n by simp,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _)
  intro i _
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq (hK i)])

end LinIsing.ManuscriptHadamard
