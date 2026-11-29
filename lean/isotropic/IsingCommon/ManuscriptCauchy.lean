import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The original two-family Cauchy proof common to ISO 152–158 and
UISDC 2873–2882. Clearing the row denominators leaves an evaluation
determinant of degree at most N−1 in each row variable. -/
noncomputable section
namespace LinIsing.ManuscriptCauchy
open Set Filter Polynomial
open scoped BigOperators Topology Polynomial

def ordinary {n : ℕ} (v w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (1-v i*w j)⁻¹

def cleared {n : ℕ} (v w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (1-v i*w k)

def columnPoly {n : ℕ} (w : Fin n → ℂ) (j : Fin n) : ℂ[X] :=
  ∏ k ∈ Finset.univ.erase j, (1-X*C (w k))

def coefficientMatrix {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (columnPoly w j).coeff i.val

theorem cleared_from_ordinary {n : ℕ} (v w : Fin n → ℂ) (hg : ∀ i j, 1-v i*w j≠0) :
    (cleared v w).det=(∏ i, ∏ j, (1-v i*w j))*(ordinary v w).det := by
  rw [←Matrix.det_mul_column]
  apply congrArg Matrix.det
  ext i j
  change (∏ k ∈ Finset.univ.erase j,(1-v i*w k))=(∏ k,(1-v i*w k))*(1-v i*w j)⁻¹
  rw [←Finset.prod_erase_mul Finset.univ (fun k => 1-v i*w k) (Finset.mem_univ j)]
  field_simp [hg i j]

theorem column_degree {n : ℕ} (w : Fin n → ℂ) (j : Fin n) : (columnPoly w j).natDegree<n := by
  have hb (k : Fin n) : (1-(X:ℂ[X])*C (w k)).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_mul_le.trans (by simp))
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase j, (1-(X:ℂ[X])*C (w k)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase j, (1:ℕ) := Finset.sum_le_sum fun k _ => hb k
    _ < n := by simp [Finset.card_erase_of_mem,Fin.pos j]

theorem evaluation_matrix {n : ℕ} (v w : Fin n → ℂ) :
    cleared v w = Matrix.vandermonde v * coefficientMatrix w := by
  ext i j
  have he := eval_eq_sum_range' (column_degree w j) (v i)
  rw [←Fin.sum_univ_eq_sum_range] at he
  change (∏ k ∈ Finset.univ.erase j,(1-v i*w k)) = ∑ k : Fin n, v i^k.val*(columnPoly w j).coeff k.val
  simpa only [columnPoly,eval_prod,eval_sub,eval_one,eval_mul,eval_X,eval_C,mul_comm (v i ^ _)] using he

theorem first_vandermonde {n : ℕ} (v w : Fin n → ℂ) :
    (cleared v w).det=(Matrix.vandermonde v).det*(coefficientMatrix w).det := by
  rw [evaluation_matrix,Matrix.det_mul]

theorem regular_swap {n : ℕ} (v w : Fin n → ℂ) (hg : ∀ i j, 1-v i*w j≠0) :
    (cleared v w).det=(cleared w v).det := by
  have hh : ∀ i j, 1-w i*v j≠0 := fun i j => by simpa [mul_comm] using hg j i
  have ha : ordinary w v=(ordinary v w).transpose := by ext i j; simp [ordinary,mul_comm]
  rw [cleared_from_ordinary v w hg,cleared_from_ordinary w v hh,ha,Matrix.det_transpose]
  congr 1
  rw [Finset.prod_comm]
  simp only [mul_comm]

/-- The numerator after clearing is polynomial, so even at a reciprocal
collision the same two-family alternating determinant is obtained by continuity. -/
theorem cleared_swap {n : ℕ} (v w : Fin n → ℂ) : (cleared v w).det=(cleared w v).det := by
  let f := fun t : ℂ => (cleared (fun i => t*v i) w).det
  let g := fun t : ℂ => (cleared w (fun i => t*v i)).det
  have hf : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous fun t : ℂ => ∏ k ∈ Finset.univ.erase j,(1-t*v i*w k)
    fun_prop
  have hg : Continuous g := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    change Continuous fun t : ℂ => ∏ k ∈ Finset.univ.erase j,(1-w i*(t*v k))
    fun_prop
  have ev : ∀ᶠ t in 𝓝[≠] (1:ℂ), ∀ i j, 1-(t*v i)*w j≠0 := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    by_cases ha : v i*w j=1
    · filter_upwards [self_mem_nhdsWithin (s:=({1}:Set ℂ)ᶜ) (a:=(1:ℂ))] with t ht
      change t≠1 at ht
      simp only [mul_assoc,ha,mul_one,sub_ne_zero]
      exact ht.symm
    · have hc : ContinuousAt (fun t : ℂ => 1-(t*v i)*w j) 1 := by fun_prop
      exact (hc.eventually_ne (show 1-(1:ℂ)*v i*w j≠0 by rw [one_mul]; exact sub_ne_zero.mpr (Ne.symm ha))).filter_mono nhdsWithin_le_nhds
  have he := tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt (x:=1)).continuousWithinAt
    (hg.continuousAt (x:=1)).continuousWithinAt (ev.mono fun t ht => regular_swap (fun i => t*v i) w ht)
  simpa only [f,g,one_mul] using he

/-- Alternation and the column degree bound give both Vandermondes. The
remaining scalar depends only on the particle number. -/
theorem two_alternants (n : ℕ) : ∃ c : ℂ, ∀ v w : Fin n → ℂ,
    (cleared v w).det=c*(Matrix.vandermonde v).det*(Matrix.vandermonde w).det := by
  let a : Fin n → ℂ := fun i => (i.val:ℂ)
  have ha : Function.Injective a := by
    intro i j hh
    apply Fin.ext
    change (i.val:ℂ)=(j.val:ℂ) at hh
    exact_mod_cast hh
  have hn := Matrix.det_vandermonde_ne_zero_iff.mpr ha
  let c := (coefficientMatrix a).det/(Matrix.vandermonde a).det
  refine ⟨c,?_⟩
  intro v w
  have he := cleared_swap a w
  rw [first_vandermonde,first_vandermonde] at he
  have hcoef : (coefficientMatrix w).det=c*(Matrix.vandermonde w).det := by
    dsimp [c]
    field_simp [hn]
    linear_combination he
  rw [first_vandermonde,hcoef]
  ring

end LinIsing.ManuscriptCauchy
