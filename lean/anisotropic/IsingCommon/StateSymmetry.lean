import IsingCommon.StatePairs

/-! Free Hamiltonian and local spin reversal; even and odd monomials generate a separating family. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus
variable {q : Phase} {x y : ℝ}

inductive Product : FunctionOnSpins → Prop
  | even {F : FunctionOnSpins} (h : Generated F) : Product F
  | odd {F : FunctionOnSpins} (h : Generated F) (i : Λ) : Product (fun σ=>F σ*spin σ i)

theorem Product.times {F : FunctionOnSpins} (h : Product F) (i : Λ) :
    Product (fun σ=>F σ*spin σ i) := by
  cases h with
  | even h => exact .odd h i
  | odd h j => simp only [mul_assoc];exact .even (h.pair j i)

theorem Generated.flip_eq {F : FunctionOnSpins} (h : Generated F) :
    F ∘ flip = F := by
  induction h with
  | unit => rfl
  | @edge F _ i d _ ih =>
    funext σ
    change F (flip σ)*(spin (flip σ) i*spin (flip σ) (i+d))=_
    rw [flip_spin,flip_spin,neg_mul_neg,show F (flip σ)=F σ from congrFun ih σ]

theorem free_part_flip (D : Finset Λ) (d : Λ) (σ : D→Bool) :
    freePart D d (flip σ)=freePart D d σ := by
  have e (i : Λ) (hi : i∈D) : plusSpin (flip σ) i= -plusSpin σ i := by
    simp only [plusSpin,dite_eq_left hi,Gibbs.flip]
    have k (p : Bool) : (if !p then (1:ℝ) else -1)= -(if p then 1 else -1) := by
      cases p <;> norm_num
    exact k _
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hi
  rw [e i ha,e (i+d) hb,neg_mul_neg]

theorem free_invariant (x y : ℝ) (D : Finset Λ) (f : Obs D) :
    avg (free D x y) (fun σ=>f (flip σ))=avg (free D x y) f := by
  have h (σ : D→Bool) : free D x y (flip σ)=free D x y σ := by
    simp only [free,free_part_flip]
  rw [avg_eq,avg_eq]
  apply congrArg (·/partition _)
  exact Fintype.sum_equiv (flipEquiv D) _ _ (fun σ=>by
    change _=Real.exp (free D x y (flip σ))*f (flip σ)
    rw [h])

theorem free_local_flip {F : FunctionOnSpins} (h : Cylinder F) (x y : ℝ) :
    ∀ᶠ n in atTop,(Scheme.free : Scheme x y).read (F ∘ flip) n=(Scheme.free : Scheme x y).read F n := by
  obtain ⟨V,f,hf⟩:=h
  filter_upwards [finite_in_box V] with n hn
  let D:=squareBox n
  change avg (energy D none x y) (restrictF D (F ∘ flip))=avg (energy D none x y) (restrictF D F)
  rw [energy_none,←free_invariant x y D (restrictF D F)]
  apply congrArg (avg _)
  funext σ
  simp only [restrictF,Function.comp_apply,hf]
  apply congrArg f
  funext i
  have hi : i.val∈D := hn i.property
  simp only [localSpins,Gibbs.flip,splice,dite_eq_left hi]

def freeE (x y : ℝ) (F : FunctionOnSpins) := (Scheme.free : Scheme x y).read F

theorem freeE_eq (x y : ℝ) (F : FunctionOnSpins) (n : ℕ) :
    freeE x y F n=avg (free (squareBox n) x y) (restrictF (squareBox n) F) := by
  change avg (energy (squareBox n) none x y) _=_
  rw [energy_none]

def residual (x y : ℝ) (F : FunctionOnSpins) (n : ℕ) :=
  freeE x y F n - (exposed x y F n+exposed x y (F ∘ flip) n)/2
def Regular (x y : ℝ) (F : FunctionOnSpins) :=
  Tendsto (residual x y F) atTop (𝓝 0)

theorem Product.regular {F : FunctionOnSpins} (hF : Product F)
    (h : realPhase q x y) : Regular x y F := by
  cases hF with
  | @even F g =>
    obtain ⟨μ,hp,hμ,_⟩:=state_and_cluster h.1.le h.2.1.le
    have h₁ := g.limit .free h hp hμ
    have h₂ := hμ F g.cyl
    have h₃ := h₁.sub h₂
    rw [sub_self] at h₃
    apply h₃.congr'
    filter_upwards with n
    rw [residual,g.flip_eq,exposed_eq]
    unfold freeE
    ring
  | @odd F g i =>
    let G:=fun σ=>F σ*spin σ i
    have hc : Cylinder G := by
      obtain ⟨V,f,hf⟩:=g.cyl
      apply cylinder_of_support (insert i V)
      intro σ ξ he
      have e : localSpins V σ=localSpins V ξ :=
        funext (fun j=>he _ (Finset.mem_insert_of_mem j.property))
      simp only [G,hf,e,spin,he i (by simp)]
    have e : G ∘ flip = fun σ=> -G σ := by
      funext σ
      simp only [Function.comp_apply,G,flip_spin,
        show F (flip σ)=F σ from congrFun g.flip_eq σ,mul_neg]
    apply tendsto_const_nhds.congr'
    filter_upwards [free_local_flip hc x y] with n hn
    change freeE x y (G ∘ flip) n=freeE x y G n at hn
    change 0=residual x y G n
    rw [e,freeE_eq,freeE_eq] at hn
    rw [residual,e,freeE_eq]
    unfold exposed restrictF
    unfold restrictF at hn
    rw [avg_neg] at hn
    rw [avg_neg]
    linarith only [hn]

end
end LinIsing.UISDC.RealSpin.Equality

