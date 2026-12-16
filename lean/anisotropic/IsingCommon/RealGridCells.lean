import IsingCommon.RealLogFactors
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact disjoint right-endpoint cells in every particle dimension,
including dimension zero. -/
namespace LinIsing.UISDC.RealSpin.Mesh
noncomputable section
open Set MeasureTheory
open scoped Real BigOperators
variable {d n : ℕ} [NeZero n]

def closed (d : ℕ) := Set.pi Set.univ (fun _ : Fin d => box)
def block {d n : ℕ} (i : Fin d → Fin n) :=
  Set.pi Set.univ (fun j => cell (i j))
def sample {d n : ℕ} (i : Fin d → Fin n) (j : Fin d) := right (i j)

theorem closed_compact (d : ℕ) : IsCompact (closed d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem sample_mem (i : Fin d → Fin n) : sample i ∈ closed d :=
  fun j _ => right_mem (i j)

theorem cell_mem (j : Fin n) : cell j ⊆ Ioc (-π) π :=
  fun _ h => ⟨lt_of_le_of_lt (node_bounds j).1 h.1,h.2.trans (node_bounds j).2⟩

theorem cell_cover {x : ℝ} (hx : x ∈ Ioc (-π) π) : ∃ j : Fin n,x ∈ cell j := by
  have a : ∃ k : ℕ,x ≤ atNode n k := ⟨n,by rw [at_last];exact hx.2⟩
  have k := Nat.find_spec a
  have h : 0 < Nat.find a := Nat.pos_of_ne_zero (by
    intro e
    rw [e,at_first] at k
    exact hx.1.not_ge k)
  have b : Nat.find a ≤ n := Nat.find_min' a (by rw [at_last];exact hx.2)
  refine ⟨⟨Nat.find a - 1,by omega⟩,?_,?_⟩
  · exact lt_of_not_ge (Nat.find_min a (show Nat.find a-1 < Nat.find a by omega))
  · change x ≤ atNode n (Nat.find a-1+1)
    rw [Nat.sub_add_cancel h]
    exact k

theorem cell_unique {i j : Fin n} {x : ℝ} (hi : x ∈ cell i) (hj : x ∈ cell j) : i=j := by
  rcases lt_trichotomy i j with a|a|a
  · have e : right i ≤ left j := (at_strict n).monotone a
    exact (hj.1.not_ge (hi.2.trans e)).elim
  · exact a
  · have e : right j ≤ left i := (at_strict n).monotone a
    exact (hi.1.not_ge (hj.2.trans e)).elim

theorem block_subset (i : Fin d → Fin n) : block i ⊆ angularCube d :=
  fun _ h j hj => cell_mem (i j) (h j hj)

theorem cube_subset (d : ℕ) : angularCube d ⊆ closed d :=
  fun _ h j hj => ⟨(h j hj).1.le,(h j hj).2⟩

theorem block_cover : (⋃ i : Fin d → Fin n,block i) = angularCube d := by
  apply Subset.antisymm (iUnion_subset (fun i => block_subset i))
  intro z h
  choose i hi using (fun j => cell_cover (n:=n) (h j (mem_univ j)))
  exact mem_iUnion.mpr ⟨i,fun j _ => hi j⟩

theorem block_disjoint {i j : Fin d → Fin n} (h : i ≠ j) : Disjoint (block i) (block j) := by
  apply Set.disjoint_left.mpr
  intro x a b
  exact h (funext fun k => cell_unique (a k (mem_univ _)) (b k (mem_univ _)))

theorem block_dist {i : Fin d → Fin n} {x : Fin d → ℝ} (h : x ∈ block i) :
    dist (sample i) x ≤ 2 * step n := by
  apply (dist_pi_le_iff (mul_pos two_pos (step_pos n)).le).mpr
  intro j
  have a := h j (mem_univ j)
  rw [sample,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a.2),←width (i j)]
  exact sub_le_sub_left a.1.le _

omit [NeZero n] in
theorem measurable_block (i : Fin d → Fin n) : MeasurableSet (block i) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc

theorem block_measure (i : Fin d → Fin n) :
    (volume : Measure (Fin d → ℝ)).real (block i) = (2*step n)^d := by
  rw [Measure.real,block,volume_pi_pi]
  simp only [cell,Real.volume_Ioc,width,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_pos two_pos (step_pos n)).le]

theorem block_finite (i : Fin d → Fin n) :
    (volume : Measure (Fin d → ℝ)) (block i) < ⊤ :=
  (measure_mono ((block_subset i).trans (cube_subset d))).trans_lt (closed_compact d).measure_lt_top

theorem integral_cells {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    (∫ x in angularCube d,f x) = ∑ i : Fin d → Fin n,∫ x in block i,f x := by
  rw [←block_cover (n:=n)]
  exact integral_iUnion_fintype measurable_block (fun _ _ e => block_disjoint e)
    (fun i => (hf.continuousOn.integrableOn_compact (closed_compact d)).mono_set
      ((block_subset i).trans (cube_subset d)))

end
end LinIsing.UISDC.RealSpin.Mesh
