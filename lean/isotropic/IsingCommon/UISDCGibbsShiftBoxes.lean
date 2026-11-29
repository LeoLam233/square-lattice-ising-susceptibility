import IsingCommon.UISDCGibbsExhaustion

/-! Translating any finite physical box reindexes its edges, spins and
properly normalized fixed-boundary Boltzmann law. -/
noncomputable section
namespace LinIsing.UISDC.Gibbs
open Set Filter MeasureTheory BoundaryJets.Physical
open scoped Topology BigOperators

def move (v : LatticeSite) (V : Finset LatticeSite) := V.image (fun i => i+v)

theorem in_move {v i : LatticeSite} {V : Finset LatticeSite} : i∈move v V ↔ i-v∈V := by
  change i∈Finset.image _ V ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p,h,rfl⟩
    simpa using h
  · intro h
    exact ⟨i-v,h,sub_add_cancel _ _⟩

def movingSite (v : LatticeSite) (V : Finset LatticeSite) : V≃↥(move v V) where
  toFun i := ⟨i.val+v,in_move.mpr (by simp)⟩
  invFun i := ⟨i.val-v,in_move.mp i.property⟩
  left_inv i := by ext <;> simp
  right_inv i := by ext <;> simp

def moveSpins (v : LatticeSite) (V : Finset LatticeSite) : (V→Bool)≃(↥(move v V)→Bool) where
  toFun a := a ∘ (movingSite v V).symm
  invFun b := b ∘ movingSite v V
  left_inv a := by funext i;simp
  right_inv b := by funext i;simp

def moveExterior (v : LatticeSite) (ξ : External.Configuration) : External.Configuration := fun i => ξ (i-v)

theorem move_sum (v : LatticeSite) (V : Finset LatticeSite) (f : LatticeSite→ℝ) :
    (∑ i∈move v V,f i)=∑ i∈V,f (i+v) := Finset.sum_image (fun _ _ _ _ hh => add_right_cancel hh)

def rightSite (i : LatticeSite) : LatticeSite := (i.1+1,i.2)
def upperSite (i : LatticeSite) : LatticeSite := (i.1,i.2+1)

theorem right_move (i v : LatticeSite) : rightSite (i+v)=rightSite i+v := by
  ext <;> simp [rightSite,Prod.add_def]
  ring
theorem upper_move (i v : LatticeSite) : upperSite (i+v)=upperSite i+v := by
  ext <;> simp [upperSite,Prod.add_def]
  ring

theorem move_anchors (v : LatticeSite) (V : Finset LatticeSite) :
    horizontalBondAnchors (move v V)=move v (horizontalBondAnchors V) ∧
    verticalBondAnchors (move v V)=move v (verticalBondAnchors V) := by
  constructor
  · ext i
    rw [horizontal_incident,in_move,in_move,in_move,horizontal_incident]
    have hh : rightSite i-v=rightSite (i-v) := by simpa only [sub_add_cancel,add_sub_cancel_right] using congrArg (fun x => x-v) (right_move (i-v) v)
    exact or_congr_right (by change rightSite i-v∈V ↔ rightSite (i-v)∈V;rw [hh])
  · ext i
    rw [vertical_incident,in_move,in_move,in_move,vertical_incident]
    have hh : upperSite i-v=upperSite (i-v) := by simpa only [sub_add_cancel,add_sub_cancel_right] using congrArg (fun x => x-v) (upper_move (i-v) v)
    exact or_congr_right (by change upperSite i-v∈V ↔ upperSite (i-v)∈V;rw [hh])

theorem moving_splice (v : LatticeSite) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) (i : LatticeSite) :
    External.splice (move v V) (moveExterior v ξ) (moveSpins v V a) (i+v)=External.splice V ξ a i := by
  by_cases h : i∈V
  · have hm : i+v∈move v V := in_move.mpr (by simpa using h)
    simp only [External.splice,dite_eq_left h,dite_eq_left hm,moveSpins,Equiv.coe_fn_mk,Function.comp_apply]
    congr 1
    apply Subtype.ext
    exact add_sub_cancel_right i v
  · have hm : i+v∉move v V := fun hh => h (by simpa using in_move.mp hh)
    simp [External.splice,h,hm,moveExterior]

theorem move_energy (v : LatticeSite) (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    physicalLogWeight x y (move v V) (moveExterior v ξ) (moveSpins v V a)=physicalLogWeight x y V ξ a := by
  have h := moving_splice v V ξ a
  change -(-x*(∑ i∈horizontalBondAnchors (move v V), External.spin _ i*External.spin _ (rightSite i))-
    y*(∑ i∈verticalBondAnchors (move v V),External.spin _ i*External.spin _ (upperSite i)))=_
  rw [(move_anchors v V).1,(move_anchors v V).2,move_sum,move_sum]
  simp_rw [right_move,upper_move,External.spin,h]
  rfl

theorem moving_weight (v : LatticeSite) (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (a : V→Bool) :
    External.conditionalWeight x y (move v V) (moveExterior v ξ) (moveSpins v V a)=External.conditionalWeight x y V ξ a := by
  change boltzmann (physicalLogWeight x y (move v V) (moveExterior v ξ)) (moveSpins v V a)=boltzmann (physicalLogWeight x y V ξ) a
  unfold boltzmann
  rw [move_energy]
  congr 1
  symm
  exact Fintype.sum_equiv (moveSpins v V) _ _ (fun b => by rw [move_energy])

theorem moving_mean (v : LatticeSite) (x y : ℝ) (V : Finset LatticeSite) (ξ : External.Configuration) (f : (↥(move v V)→Bool)→ℝ) :
    boundaryMean x y (move v V) (moveExterior v ξ) f=boundaryMean x y V ξ (fun a => f (moveSpins v V a)) := by
  unfold boundaryMean
  symm
  exact Fintype.sum_equiv (moveSpins v V) _ _ (fun a => by rw [moving_weight])

end LinIsing.UISDC.Gibbs
