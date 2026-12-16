import IsingCommon.StateSymmetry

/-! Every local observable is a linear combination of spin products: direct finite-support induction. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus
variable {q : Phase} {x y : ℝ} {F G : FunctionOnSpins}

theorem Regular.add (hf : Regular x y F) (hg : Regular x y G) :
    Regular x y (fun σ=>F σ+G σ) := by
  have h:=Tendsto.add hf hg
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  unfold residual
  simp only [freeE_eq,exposed]
  unfold restrictF
  simp only [Function.comp_apply,avg_add']
  ring

theorem Regular.mul (hf : Regular x y F) (c : ℝ) :
    Regular x y (fun σ=>c*F σ) := by
  have h:=Tendsto.const_mul c hf
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold residual
  simp only [freeE_eq,exposed]
  unfold restrictF
  simp only [Function.comp_apply,avg_scale]
  ring

def On (V : Finset Λ) (F : FunctionOnSpins) : Prop :=
  ∀ σ ξ, (∀ i∈V,σ i=ξ i) → F σ=F ξ

def put (i : Λ) (b : Bool) (σ : Configuration) : Configuration :=
  fun j=>if j=i then b else σ j

theorem On.put {V : Finset Λ} {i : Λ}
    (h : On (insert i V) F) (b : Bool) : On V (fun σ=>F (put i b σ)) := by
  intro σ ξ he
  apply h
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj'
  · simp [Equality.put]
  simp only [Equality.put,he j hj']

theorem affine_site (F : FunctionOnSpins) (i : Λ) (σ : Configuration) :
    (F (put i true σ)+F (put i false σ))/2 +
      (F (put i true σ)-F (put i false σ))/2*spin σ i=F σ := by
  have e : put i (σ i) σ=σ := by
    funext j;unfold put;split
    · subst j;rfl
    rfl
  cases h:σ i <;> rw [h] at e <;> simp only [spin,h,e] <;> norm_num <;> ring

theorem generated_all (h : realPhase q x y) (V : Finset Λ) :
    ∀ F : FunctionOnSpins,On V F → ∀ G,Product G → Regular x y (fun σ=>F σ*G σ) := by
  induction V using Finset.induction_on with
  | empty =>
    intro F hF G hG
    have e : F=fun _=>F (fun _=>true) := by
      funext σ;exact hF _ _ (by simp)
    rw [e]
    exact (hG.regular h).mul _
  | @insert i V _ ih =>
    intro F hF G hG
    let A:=fun σ=>(F (put i true σ)+F (put i false σ))/2
    let B:=fun σ=>(F (put i true σ)-F (put i false σ))/2
    have ha : On V A := by
      intro σ ξ he; unfold A
      rw [show F (put i true σ)=F (put i true ξ) from hF.put true σ ξ he,
        show F (put i false σ)=F (put i false ξ) from hF.put false σ ξ he]
    have hb : On V B := by
      intro σ ξ he; unfold B
      rw [show F (put i true σ)=F (put i true ξ) from hF.put true σ ξ he,
        show F (put i false σ)=F (put i false ξ) from hF.put false σ ξ he]
    have e : (fun σ=>F σ*G σ)=(fun σ=>A σ*G σ + B σ*(G σ*spin σ i)) := by
      funext σ
      unfold A B
      linear_combination -G σ*affine_site F i σ
    rw [e]
    exact (ih A ha G hG).add (ih B hb _ (hG.times i))

theorem cylinder_regular (h : realPhase q x y) (hc : Cylinder F) : Regular x y F := by
  obtain ⟨V,f,e⟩:=hc
  have hF : On V F := by
    intro σ ξ he
    rw [e σ,e ξ]
    exact congrArg f (funext (fun i=>he i.val i.property))
  simpa only [mul_one] using generated_all h V F hF _ (.even .unit)

end
end LinIsing.UISDC.RealSpin.Equality

