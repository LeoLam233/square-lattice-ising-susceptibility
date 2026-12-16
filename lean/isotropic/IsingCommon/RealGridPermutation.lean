import IsingCommon.RealAllWidths
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The two root grids are the right and midpoint rules on (−π,π].
They have exactly the same angular normalization as the manuscript. -/
namespace LinIsing.UISDC.RealSpin.Mesh
noncomputable section
open Spin Curve Filter Set
open scoped BigOperators Topology Real

def step (n : ℕ) : ℝ := π/(n:ℝ)
def atNode (n : ℕ) (j : ℕ) := -π + (j:ℝ)*(2*step n)
def left {n : ℕ} (j : Fin n) := atNode n j.val
def right {n : ℕ} (j : Fin n) := atNode n (j.val+1)
def mid {n : ℕ} (j : Fin n) := left j + step n
def box := Icc (-π) π
def cell {n : ℕ} (j : Fin n) := Ioc (left j) (right j)

variable {n : ℕ} [NeZero n]

theorem step_pos (n : ℕ) [NeZero n] : 0 < step n :=
  div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos _))

theorem step_mul (n : ℕ) [NeZero n] : n * step n = π := by
  rw [step,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

theorem at_first (n : ℕ) : atNode n 0 = -π := by simp [atNode]
theorem at_last (n : ℕ) [NeZero n] : atNode n n = π := by
  rw [atNode,mul_left_comm (n:ℝ),step_mul];ring

theorem at_strict (n : ℕ) [NeZero n] : StrictMono (atNode n) := by
  intro i j hij
  rw [atNode,atNode]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
    (mul_pos two_pos (step_pos n))) _

theorem node_bounds (j : Fin n) : -π ≤ left j ∧ right j ≤ π := by
  rw [left,right,←at_first n,←at_last n]
  exact ⟨(at_strict n).monotone (Nat.zero_le _),(at_strict n).monotone j.isLt⟩

omit [NeZero n] in
theorem right_eq (j : Fin n) : right j = mid j + step n := by
  rw [right,mid,left,atNode,atNode,Nat.cast_add,Nat.cast_one];ring

omit [NeZero n] in
theorem width (j : Fin n) : right j - left j = 2*step n := by
  rw [right_eq,mid];ring

theorem nodes_lt (j : Fin n) : left j < mid j ∧ mid j < right j := by
  rw [right_eq,mid]
  exact ⟨lt_add_of_pos_right _ (step_pos n),lt_add_of_pos_right _ (step_pos n)⟩

theorem right_mem (j : Fin n) : right j ∈ box :=
  ⟨(node_bounds j).1.trans ((nodes_lt j).1.trans (nodes_lt j).2).le,(node_bounds j).2⟩

def idxP (h : Even n) (i : Fin n) : Fin n :=
  ⟨(((n/2:ℕ):ℤ)+posIndex i-1).toNat,by
    obtain ⟨k,hk⟩ := h
    unfold posIndex
    split <;> omega⟩

def idxA (h : Even n) (i : Fin n) : Fin n :=
  ⟨(((n/2:ℕ):ℤ)+antiIndex i).toNat,by
    obtain ⟨k,hk⟩ := h
    unfold antiIndex
    split <;> omega⟩

omit [NeZero n] in
theorem p_coords (h : Even n) (i : Fin n) :
    ((idxP h i).val:ℝ)+1 = (n:ℝ)/2 + (posIndex i:ℝ) := by
  have a : ((idxP h i).val:ℤ)+1 = ((n/2:ℕ):ℤ) + posIndex i := by
    obtain ⟨k,hk⟩ := h
    unfold idxP posIndex
    split <;> simp only <;> omega
  have b : ((idxP h i).val:ℝ)+1 = ((n/2:ℕ):ℝ) + (posIndex i:ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
      congrArg (fun z : ℤ => (z:ℝ)) a
  have c : ((n/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff two_ne_zero]
    exact_mod_cast (show n/2*2=n by obtain ⟨k,hk⟩ := h; omega)
  rw [b,c]

omit [NeZero n] in
theorem a_coords (h : Even n) (i : Fin n) :
    ((idxA h i).val:ℝ) = (n:ℝ)/2 + (antiIndex i:ℝ) := by
  have a : ((idxA h i).val:ℤ) = ((n/2:ℕ):ℤ) + antiIndex i := by
    obtain ⟨k,hk⟩ := h
    unfold idxA antiIndex
    split <;> simp only <;> omega
  have b : ((idxA h i).val:ℝ) = ((n/2:ℕ):ℝ) + (antiIndex i:ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
      congrArg (fun z : ℤ => (z:ℝ)) a
  have c : ((n/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [eq_div_iff two_ne_zero]
    exact_mod_cast (show n/2*2=n by obtain ⟨k,hk⟩ := h; omega)
  rw [b,c]

theorem p_eq (h : Even n) (i : Fin n) :
    right (idxP h i) = pAngle n i := by
  have t : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [right,atNode,Nat.cast_add,Nat.cast_one,p_coords,step,pAngle,angle]
  field_simp
  ring

theorem a_eq (h : Even n) (i : Fin n) :
    mid (idxA h i) = aAngle n i := by
  have t : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mid,left,atNode,a_coords,step,aAngle,angle]
  field_simp
  ring

theorem p_bij (h : Even n) : Function.Bijective (idxP h) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  apply p_inj
  change phase (pAngle n i) = phase (pAngle n j)
  rw [←p_eq h,←p_eq h,e]

theorem a_bij (h : Even n) : Function.Bijective (idxA h) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  apply a_inj h
  change phase (aAngle n i) = phase (aAngle n j)
  rw [←a_eq h,←a_eq h,e]

theorem p_sum {M : Type*} [AddCommMonoid M] (h : Even n) (f : ℝ → M) :
    ∑ i,f (pAngle n i) = ∑ i : Fin n,f (right i) := by
  simpa only [p_eq] using (p_bij h).sum_comp (fun i => f (right i))

theorem a_sum {M : Type*} [AddCommMonoid M] (h : Even n) (f : ℝ → M) :
    ∑ i,f (aAngle n i) = ∑ i : Fin n,f (mid i) := by
  simpa only [a_eq] using (a_bij h).sum_comp (fun i => f (mid i))

theorem endpoint_sum (f : ℝ → ℝ) (he : f (-π) = f π) :
    ∑ j : Fin n,f (right j) = ∑ j : Fin n,f (left j) := by
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  have k := Finset.sum_range_sub (fun i => f (atNode n i)) n
  rw [at_last,at_first,he,sub_self] at k
  rw [←Fin.sum_univ_eq_sum_range] at k
  exact k

end
end LinIsing.UISDC.RealSpin.Mesh
