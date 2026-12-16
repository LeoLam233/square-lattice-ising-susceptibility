import IsingCommon.RealPairEquality
import IsingCommon.RealFiniteBoundary

/-! Two copies with unequal fields. In particular an exterior spin need not be positive. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Replica
variable {V : Type} [Fintype V] [DecidableEq V] {A B C D : Obs V}

def addRow (A B : Obs V) (s : V → Two.Row) :=
  A (fun i=>(s i).1)+B (fun i=>(s i).2)
def subRow (A B : Obs V) (s : V → Two.Row) :=
  A (fun i=>(s i).1)-B (fun i=>(s i).2)
def Coupled (A B : Obs V) : Prop :=
  Acts Two.Local (addRow A B) ∧ Acts Two.Local (subRow A B)

theorem same (ha : Positive A) : Coupled A A := ha

theorem Coupled.const {a b : ℝ} (h : |b|≤a) :
    Coupled (fun _:V→Bool=>a) (fun _=>b) :=
  ⟨Acts.const (by linarith [(abs_le.mp h).1] : 0≤a+b),
   Acts.const (by linarith [(abs_le.mp h).2] : 0≤a-b)⟩

theorem Coupled.add (ha : Coupled A B) (hb : Coupled C D) :
    Coupled (fun σ=>A σ+C σ) (fun σ=>B σ+D σ) := by
  constructor
  · convert ha.1.add hb.1 using 1
    funext s; unfold addRow; ring
  · convert ha.2.add hb.2 using 1
    funext s; unfold subRow; ring

theorem Coupled.mul (ha : Coupled A B) (hb : Coupled C D) :
    Coupled (fun σ=>A σ*C σ) (fun σ=>B σ*D σ) := by
  have half := Acts.const (L:=Two.Local) (V:=V) (by norm_num : (0:ℝ)≤1/2)
  constructor
  · convert half.mul ((ha.1.mul hb.1).add (ha.2.mul hb.2)) using 1
    funext s; unfold addRow subRow; ring
  · convert half.mul ((ha.1.mul hb.2).add (ha.2.mul hb.1)) using 1
    funext s; unfold addRow subRow; ring

theorem Coupled.sum {ι : Type} (I : Finset ι) (a b : ι → Obs V)
    (h : ∀ i∈I,Coupled (a i) (b i)) :
    Coupled (fun σ=>∑ i∈I,a i σ) (fun σ=>∑ i∈I,b i σ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using same (Positive.const (V:=V) (le_refl (0:ℝ)))
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j I)).add (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

theorem comparison (hh : Coupled A B) (ha : Positive C) : avg B C ≤ avg A C := by
  have hs := (hh.1.exp.mul ha.2).sum_nonneg local_one local_pos
  rw [←(pack V).sum_comp (fun s=>Real.exp (addRow A B s)*M C s),Fintype.sum_prod_type] at hs
  change 0 ≤ ∑ σ,∑ τ,Real.exp (A σ+B τ)*(C σ-C τ) at hs
  have f (σ τ) : Real.exp (A σ+B τ)*(C σ-C τ)=
      Real.exp (A σ)*C σ*Real.exp (B τ)-Real.exp (A σ)*(Real.exp (B τ)*C τ) := by
    rw [Real.exp_add]; ring
  simp only [f,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul] at hs
  rw [avg_eq,avg_eq,div_le_div_iff₀ (partition_pos _) (partition_pos _),mul_comm (numerator B C)]
  exact sub_nonneg.mp hs

theorem cut_comparison_signed (J : ℝ) (hh : Coupled (cut A D J) (cut B D J))
    (he : ∀ σ,D σ=1 ∨ D σ= -1) (ha : Positive C) :
    cutIneq J (avg B C) (avg B (fun σ=>C σ*D σ)) (avg B D)
      (avg A C) (avg A (fun σ=>C σ*D σ)) (avg A D) := by
  have h := comparison hh ha
  rw [←tilt_empty _ C,←tilt_empty (cut A D J) C,
    tilt_cut _ _ _ _ _ he,tilt_cut _ _ _ _ _ he,
    div_le_div_iff₀ (cut_den_pos _ _ _ _ he) (cut_den_pos _ _ _ _ he)] at h
  simpa only [tilt_empty,cutIneq] using h

end
end LinIsing.UISDC.RealSpin.Equality

