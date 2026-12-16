import IsingCommon.StateEven

/-! All displacements, free-box limits and the actual restricted mixture proposition for noncritical positive couplings. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus

theorem spinSq (σ : Configuration) (i : Λ) : spin σ i^2=1 := by
  cases e : σ i <;> simp [spin,e]

theorem Generated.pair {F : FunctionOnSpins} (g : Generated F) (i j : Λ) :
    Generated (fun σ=>F σ*(spin σ i*spin σ j)) := by
  let Good := fun k=>Generated (fun σ=>F σ*(spin σ i*spin σ k))
  have base : Good i := by
    simpa only [Good,←sq,spinSq,mul_one] using g
  have step {k d} (hk : Good k) (hd : direction d) : Good (k+d) := by
    change Generated _ at hk
    convert hk.edge k hd using 1
    funext σ
    linear_combination -F σ*spin σ i*spin σ (k+d)*spinSq σ k
  have back {k d} (hk : Good k) (hd : direction d) : Good (k-d) := by
    change Generated _ at hk
    convert hk.edge (k-d) hd using 1
    funext σ
    rw [sub_add_cancel]
    linear_combination -F σ*spin σ i*spin σ (k-d)*spinSq σ k
  have row (m : ℤ) : Good (i+(m,0)) := by
    induction m using Int.induction_on with
    | zero => simpa only [show ((0,0):Λ)=0 from rfl,add_zero] using base
    | succ n ih => simpa [east,Prod.add_def,add_assoc] using step ih (d:=east) (.inl rfl)
    | pred n ih => simpa [east,Prod.sub_def,Prod.add_def,sub_eq_add_neg,add_assoc] using back ih (d:=east) (.inl rfl)
  have grid (m n : ℤ) : Good (i+(m,n)) := by
    induction n using Int.induction_on with
    | zero => exact row m
    | succ n ih => simpa [north,Prod.add_def,add_assoc] using step ih (d:=north) (.inr rfl)
    | pred n ih => simpa [north,Prod.sub_def,Prod.add_def,sub_eq_add_neg,add_assoc] using back ih (d:=north) (.inr rfl)
  simpa only [Prod.mk.eta,add_sub_cancel] using grid (j-i).1 (j-i).2

theorem pair_gen (i j : Λ) : Generated (fun σ=>spin σ i*spin σ j) := by
  simpa only [one_mul] using Generated.unit.pair i j

variable {q : Phase} {x y : ℝ}

theorem free_pairs (h : realPhase q x y) (v : Λ) :
    Tendsto (freeTwoSpin x y v) atTop (𝓝 (Plus.pair x y v)) := by
  obtain ⟨μ,hp,hμ,_⟩:=state_and_cluster h.1.le h.2.1.le
  rw [←hμ.pair_eq h.1.le h.2.1.le]
  apply ((pair_gen 0 v).limit .free h hp hμ).congr'
  filter_upwards with n
  change avg (energy (squareBox n) none x y) _=_
  rw [energy_none,free_eq]
  apply congrArg (avg _)
  funext σ
  simp only [restrictF,plus_splice]

theorem all_homogeneous_pairs (h : realPhase q x y)
    {ν : Measure Configuration} (hg : homogeneousGibbs x y ν) (v : Λ) :
    correlation ν v=Plus.pair x y v := by
  obtain ⟨μ,hp,hμ,_⟩:=state_and_cluster h.1.le h.2.1.le
  rw [←hμ.pair_eq h.1.le h.2.1.le]
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ=>correlation ν v) atTop (𝓝 (correlation ν v)) from tendsto_const_nhds)
  apply ((pair_gen 0 v).limit (.gibbs ν hg) h hp hμ).congr'
  filter_upwards [finite_in_box {0,v}] with n hn
  have h₀ : (0:Λ)∈squareBox n := hn (by simp)
  have hv : 0+v∈squareBox n := hn (by simp)
  rw [←bond_cyl hg h₀ hv]
  unfold Scheme.read
  apply congrArg ((Scheme.gibbs ν hg).law (squareBox n))
  funext σ
  simp only [restrictF,bondAt,link,zero_add,site_top,plus_splice]


end
end LinIsing.UISDC.RealSpin.Equality

