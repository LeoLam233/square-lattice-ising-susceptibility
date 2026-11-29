import IsingCommon.UISDCGibbsNestedBoxes

/-! Upper fixed boundary bounds are retained in every larger physical box,
after conditioning on the actual complementary spins. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Finset BoundaryJets.Physical
open scoped BigOperators

def innerSpins {V W : Finset LatticeSite} (h : V⊆W) (b : W→Bool) (i : V) := b ⟨i,h i.property⟩

theorem inner_merge {V W : Finset LatticeSite} (h : V⊆W) (a : V→Bool) (t : ↥(W\V)→Bool) :
    innerSpins h (mergeSpins a t)=a := by funext i;simp [innerSpins,mergeSpins,i.property]

theorem expectation_bound_iff {ι : Type*} [Fintype ι] [Nonempty ι] (f F : ι→ℝ) (D : ℝ) :
    (∑ a,f a*boltzmann F a)≤D ↔ (∑ a,f a*Real.exp (F a))≤D*(∑ a,Real.exp (F a)) := by
  have hZ : 0<∑ a,Real.exp (F a) := by positivity
  simp only [boltzmann,←mul_div_assoc,←Finset.sum_div,div_le_iff₀ hZ]

theorem upper_bound_in_larger_volume {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    {V W : Finset LatticeSite} (h : V⊆W) (ξ : External.Configuration)
    (f : (V→Bool)→ℝ) (hf : Monotone f) :
    boundaryMean x y W ξ (fun z => f (innerSpins h z))≤boundaryMean x y V (fun _ => true) f := by
  classical
  let D := boundaryMean x y V (fun _ => true) f
  let A := fun b : W→Bool => physicalLogWeight x y W ξ b
  change (∑ b,f (innerSpins h b)*boltzmann A b)≤D
  rw [expectation_bound_iff]
  let Wt := fun t : ↥(W\V)→Bool => Real.exp (omittedBonds x y V W (exteriorSpins (V:=V) (W:=W) ξ t))
  let F := fun (t : ↥(W\V)→Bool) (a : V→Bool) => physicalLogWeight x y V (exteriorSpins (V:=V) (W:=W) ξ t) a
  have exp_split (a : V→Bool) (t : ↥(W\V)→Bool) : Real.exp (A (mergeSpins a t))=Real.exp (F t a)*Wt t := by
    dsimp only [A,F,Wt]
    rw [boundary_energy_decomposition h,Real.exp_add]
  have inner (t : ↥(W\V)→Bool) : (∑ a,f a*Real.exp (F t a))≤D*(∑ a,Real.exp (F t a)) :=
    (expectation_bound_iff f (F t) D).mp (physical_boundary_order hx hy (show exteriorSpins (V:=V) (W:=W) ξ t≤(fun _ => true) from fun i => Bool.le_true _) f hf)
  have sum_split (g : (W→Bool)→ℝ) : (∑ b,g b)=∑ t : ↥(W\V)→Bool,∑ a : V→Bool,g (mergeSpins a t) := by
    rw [←(spinSplit h).sum_comp g,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  rw [sum_split (fun b => f (innerSpins h b)*Real.exp (A b)),sum_split (fun b => Real.exp (A b))]
  simp_rw [inner_merge h,exp_split,←mul_assoc,←Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  exact (mul_le_mul_of_nonneg_right (inner t) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)

end LinIsing.UISDC.Gibbs
