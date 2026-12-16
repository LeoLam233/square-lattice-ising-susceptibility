import IsingCommon.StateSpinFlip

/-! A genuine probability-measure identity, the same coefficient at every site and every event. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {q : Phase} {x y : ℝ} {μ ν : Measure Configuration} {t : ℝ}

theorem plus_cyl (hμ : Realizes x y μ) (V : Finset Λ) (f : Obs V) :
    Tendsto (fun n=>finiteLaw x y V true n f) atTop (𝓝 (∫ σ,f (localSpins V σ) ∂μ)) :=
  hμ.cylinder V f

theorem minus_cyl (hμ : Realizes x y μ) (V : Finset Λ) (f : Obs V) :
    Tendsto (fun n=>finiteLaw x y V false n f) atTop
      (𝓝 (∫ σ,f (localSpins V σ) ∂(reverse μ))) := by
  rw [reverse,integral_map_equiv]
  simp_rw [finite_spin_flip]
  exact plus_cyl hμ V (fun a=>f (flip a))

theorem combo_limit (hg : homogeneousGibbs x y μ) (hμ : Realizes x y μ)
    (ht : t∈Icc (0:ℝ) 1) : Mixture x y (combine μ (reverse μ) t) t := by
  let _:=hg.1
  let _:=(reverse_gibbs hg).1
  intro V f
  rw [combine_integral ht (integrable_cylinder μ V f) (integrable_cylinder (reverse μ) V f)]
  exact ((plus_cyl hμ V f).const_mul t).add ((minus_cyl hμ V f).const_mul (1-t))

theorem law_identity (hg : homogeneousGibbs x y μ) (hμ : Realizes x y μ)
    (hν : homogeneousGibbs x y ν) (ht : t∈Icc (0:ℝ) 1) (hm : Mixture x y ν t) :
    ν=combine μ (reverse μ) t := by
  let _:=hν.1
  let _:=(combine_gibbs hg (reverse_gibbs hg) ht).1
  apply eq_of_local_laws
  intro V f
  exact tendsto_nhds_unique (hm V f) (combo_limit hg hμ ht V f)

theorem mixture_mean (h : realPhase q x y) (hm : Mixture x y ν t) (i : Λ) :
    (∫ σ,spin σ i ∂ν)=(2*t-1)*magnet q x y := by
  let V:Finset Λ:={i}
  let j:V:=⟨i,Finset.mem_singleton_self i⟩
  have ht:=hm V (localSpin j)
  simp_rw [finite_spin_mean,minus_finite_spin_mean] at ht
  have hg:=coordinate_mean_limit h.1.le h.2.1.le (plus_order h) i
  have he:=tendsto_nhds_unique ht ((hg.const_mul t).add (hg.neg.const_mul (1-t)))
  exact he.trans (by ring)

theorem full_mixture (h : realPhase q x y) :
    ∃ μ : Measure Configuration, homogeneousGibbs x y μ ∧ Realizes x y μ ∧
      homogeneousGibbs x y (reverse μ) ∧
      (∀ (V : Finset Λ) (f : Obs V), Tendsto (fun n=>finiteLaw x y V false n f) atTop
        (𝓝 (∫ σ,f (localSpins V σ) ∂(reverse μ)))) ∧
      ∀ ν : Measure Configuration, homogeneousGibbs x y ν →
        ∃ t∈Icc (0:ℝ) 1,ν=combine μ (reverse μ) t ∧
        ∀ i : Λ,(∫ σ,spin σ i ∂ν)=(2*t-1)*magnet q x y := by
  obtain ⟨μ,hp,hμ,_⟩:=state_and_cluster h.1.le h.2.1.le
  refine ⟨μ,hp,hμ,reverse_gibbs hp,minus_cyl hμ,?_⟩
  intro ν hν
  obtain ⟨t,ht,hm⟩:=all_locals h hν
  exact ⟨t,ht,law_identity hp hμ hν ht hm,mixture_mean h hm⟩

end
end LinIsing.UISDC.RealSpin.Equality

