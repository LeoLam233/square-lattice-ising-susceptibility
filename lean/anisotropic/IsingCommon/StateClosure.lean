import IsingCommon.StateCritical
import IsingCommon.StateSandwich

/-! Complete the source propositions even at the unused positive critical curve. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {x y : ℝ} {μ : Measure Configuration}

theorem open_or_critical (hx : 0<x) (hy : 0<y) :
    (∃ q : Phase,realPhase q x y) ∨ realP x y=1 := by
  have h : 0<realP x y := mul_pos (Real.sinh_pos_iff.mpr (by positivity))
    (Real.sinh_pos_iff.mpr (by positivity))
  rcases lt_trichotomy (realP x y) 1 with hh|hh|hh
  · exact Or.inl ⟨.high,hx,hy,h,hh⟩
  · exact Or.inr hh
  · exact Or.inl ⟨.low,hx,hy,hh⟩

theorem critical_sym (hx : 0<x) (hy : 0<y) (hc : realP x y=1)
    (hp : homogeneousGibbs x y μ) : reverse μ=μ := by
  have hr:=reverse_gibbs hp
  exact zero_magnetization_unique x y hx.le hy.le (critical_zero hx hy hc) (reverse μ) μ
    hr.1 hp.1 hr.2.2 hp.2.2

def freeLinear (x y : ℝ) (V : Finset Λ) (n : ℕ) : Obs V →ₗ[ℝ] ℝ where
  toFun := freeLaw x y V n
  map_add' _ _ := avg_add' _ _ _
  map_smul' _ _ := avg_scale _ _ _

theorem critical_locals (hx : 0<x) (hy : 0<y) (hc : realP x y=1)
    (hp : homogeneousGibbs x y μ) (hμ : Realizes x y μ)
    (V : Finset Λ) (f : Obs V) :
    Tendsto (fun n=>freeLaw x y V n f) atTop (𝓝 (∫ σ,f (localSpins V σ) ∂μ)) := by
  let _:=hp.1
  have hg (g : Obs V) (hm : Monotone g) :
      Tendsto (fun n=>freeLinear x y V n g) atTop (𝓝 (infiniteLaw μ V g)) := by
    have hm₀:=minus_cyl hμ V g
    rw [critical_sym hx hy hc hp] at hm₀
    have h:=law_sandwich hx.le hy.le V g hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm₀ (plus_cyl hμ V g)
      (h.mono (fun _ hv=>hv.1)) (h.mono (fun _ hv=>hv.2))
  obtain ⟨L,_,ha,hb⟩:=cylinder_monotone_comparisons V f
  have e:=((hg _ ha).sub (hg _ hb)).div_const 2
  have he (A : Obs V→ₗ[ℝ]ℝ) :
      (A (L • totalSpin V +f) - A (L • totalSpin V - f))/2=A f := by
    rw [map_add,map_sub]
    ring
  simp only [he] at e
  exact e

theorem free_pair_law (x y : ℝ) (v : Λ) (n : ℕ) :
    freeLaw x y (pairSupport v) n (pairTest v)=freeTwoSpin x y v n := by
  rw [freeLaw,free_eq]
  apply congrArg (avg _)
  funext σ
  rw [pair_test,fillBox,plus_splice,plus_splice]

theorem boxes_all (x y : ℝ) (hx : 0<x) (hy : 0<y) : BoxStates x y := by
  rcases open_or_critical hx hy with ⟨q,h⟩ | hc
  · exact original_box_states h
  obtain ⟨μ,hp,hμ,he,hm⟩:=state_and_cluster hx.le hy.le
  refine ⟨μ,μ,hp,hp,he,?_,hm⟩
  intro v
  have hf:=critical_locals hx hy hc hp hμ (pairSupport v) (pairTest v)
  simp_rw [free_pair_law,pair_test] at hf
  exact hf

theorem mixture_all (x y : ℝ) (hx : 0<x) (hy : 0<y) : HomogeneousPairMixture x y := by
  rcases open_or_critical hx hy with ⟨q,h⟩ | hc
  · exact original_mixture h
  intro μ ν hμ _ hν
  have e:=zero_magnetization_unique x y hx.le hy.le (critical_zero hx hy hc)
    ν μ hν.1 hμ.1 hν.2.2 hμ.2.2
  refine ⟨1,⟨zero_le_one,le_rfl⟩,fun v=>?_⟩
  rw [e,one_mul,sub_self,zero_mul,add_zero]

theorem full_mixture_all (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    ∃ μ : Measure Configuration, homogeneousGibbs x y μ ∧ Realizes x y μ ∧
      homogeneousGibbs x y (reverse μ) ∧ homogeneousGibbs x y (symmetric μ) ∧
      (∀ (V : Finset Λ) (f : Obs V), Tendsto (fun n=>freeLaw x y V n f) atTop
        (𝓝 (∫ σ,f (localSpins V σ) ∂(symmetric μ)))) ∧
      (∀ (V : Finset Λ) (f : Obs V), Tendsto (fun n=>finiteLaw x y V false n f) atTop
        (𝓝 (∫ σ,f (localSpins V σ) ∂(reverse μ)))) ∧
      ∀ ν : Measure Configuration, homogeneousGibbs x y ν →
        ∃ t∈Icc (0:ℝ) 1,ν=combine μ (reverse μ) t := by
  obtain ⟨μ,hp,hμ,_⟩:=state_and_cluster hx.le hy.le
  have hr:=reverse_gibbs hp
  have hs:=symmetric_gibbs hp
  refine ⟨μ,hp,hμ,hr,hs,?_,minus_cyl hμ,?_⟩
  · rcases open_or_critical hx hy with ⟨q,h⟩|hc
    · exact free_local h hp hμ
    have e:=zero_magnetization_unique x y hx.le hy.le (critical_zero hx hy hc)
      (symmetric μ) μ hs.1 hp.1 hs.2.2 hp.2.2
    rw [e]
    exact critical_locals hx hy hc hp hμ
  intro ν hν
  rcases open_or_critical hx hy with ⟨q,h⟩|hc
  · obtain ⟨t,ht,hm⟩:=all_locals h hν
    exact ⟨t,ht,law_identity hp hμ hν ht hm⟩
  exact ⟨1/2,half_mem,zero_magnetization_unique x y hx.le hy.le (critical_zero hx hy hc)
    ν (symmetric μ) hν.1 hs.1 hν.2.2 hs.2.2⟩

end
end LinIsing.UISDC.RealSpin.Equality

