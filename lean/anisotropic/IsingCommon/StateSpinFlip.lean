import IsingCommon.StateMixture

/-! Spin reversal and the full zero-field DLR specification, not just lattice averages. -/

namespace LinIsing.UISDC.RealSpin.Equality
noncomputable section
open RealPlane BoundaryJets.Physical Graph Two Gibbs Filter External MeasureTheory Edges
open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Plus Set
variable {x y : ℝ} {μ ν : Measure Configuration}

theorem measurable_flip : Measurable (flip : Configuration→Configuration) :=
  Measurable.of_eval (fun i=>(measurable_of_countable (fun b:Bool=>!b)).comp
    (measurable_pi_apply i))

def invert : Configuration ≃ᵐ Configuration where
  toEquiv:=flipEquiv Λ
  measurable_toFun:=measurable_flip
  measurable_invFun:=measurable_flip

def reverse (μ : Measure Configuration) := μ.map invert

theorem reverse_gibbs (hg : homogeneousGibbs x y μ) :
    homogeneousGibbs x y (reverse μ) := by
  let hμ:=hg.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff invert.measurable.aemeasurable).mpr hμ,?_,?_⟩
  · intro v
    have h : MeasurePreserving (latticeShift v) μ μ:=hg.2.1 v
    refine ⟨h.measurable,?_⟩
    change (μ.map invert).map (latticeShift v)=μ.map invert
    rw [Measure.map_map h.measurable invert.measurable,
      show latticeShift v ∘ invert = invert ∘ latticeShift v from rfl,
      ←Measure.map_map invert.measurable h.measurable,h.map_eq]
  · intro V a E hE hs
    have he := hg.2.2 V (flip a) (invert ⁻¹' E) (invert.measurable hE) (by
      intro σ hσ ξ ht
      apply hs (invert σ) hσ (invert ξ)
      intro i hi
      change (!(σ i))=(!(ξ i))
      rw [ht i hi])
    have h₁ (σ : Configuration) :
        ((fun i:V=>invert σ i)=a) ↔ ((fun i:V=>σ i)=flip a) := by
      change flip (fun i:V=>σ i)=a ↔ _
      constructor
      · intro h;rw [←h,flip_twice]
      · intro h;rw [h,flip_twice]
    have h₂ (σ : Configuration) :
        conditionalWeight x y V (invert σ) a=conditionalWeight x y V σ (flip a) := by
      change conditionalWeight x y V (flip σ) a=_
      simpa only [flip_twice] using conditional_flip x y V σ (flip a)
    unfold reverse
    rw [setIntegral_map_equiv,setIntegral_map_equiv]
    simp_rw [h₁,h₂]
    exact he

def combine (μ ν : Measure Configuration) (t : ℝ) :=
  ENNReal.ofReal t • μ + ENNReal.ofReal (1-t) • ν

theorem combine_prob [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : IsProbabilityMeasure (combine μ ν t) := by
  constructor
  simp only [combine,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),add_sub_cancel,ENNReal.ofReal_one]

theorem combine_integral {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    {F : FunctionOnSpins} (h₁ : Integrable F μ) (h₂ : Integrable F ν) :
    (∫ σ,F σ ∂(combine μ ν t))=t*(∫ σ,F σ ∂μ)+(1-t)*(∫ σ,F σ ∂ν) := by
  rw [combine,integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ht.1,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),smul_eq_mul,smul_eq_mul]

theorem combine_set {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (E : Set Configuration)
    {F : FunctionOnSpins} (h₁ : Integrable F μ) (h₂ : Integrable F ν) :
    (∫ σ in E,F σ ∂(combine μ ν t))=t*(∫ σ in E,F σ ∂μ)+(1-t)*(∫ σ in E,F σ ∂ν) := by
  rw [combine,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul]
  exact combine_integral ht h₁.integrableOn h₂.integrableOn

theorem combine_gibbs (hμ : homogeneousGibbs x y μ) (hν : homogeneousGibbs x y ν)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    homogeneousGibbs x y (combine μ ν t) := by
  let _:=hμ.1
  let _:=hν.1
  refine ⟨combine_prob ht,?_,?_⟩
  · intro v
    have g:=hμ.2.1 v
    have k:=hν.2.1 v
    refine ⟨g.measurable,?_⟩
    ext E hE
    rw [Measure.map_apply g.measurable hE]
    simp only [combine,Measure.add_apply,Measure.smul_apply,g.measure_preimage hE.nullMeasurableSet,
      k.measure_preimage hE.nullMeasurableSet]
  · intro V a E hE hs
    have hm (ρ : Measure Configuration) [IsProbabilityMeasure ρ] : Integrable (hit V a) ρ :=
      integrable_cylinder ρ V (fun b=>if b=a then 1 else 0)
    change (∫ σ in E,hit V a σ ∂(combine μ ν t))=_
    rw [combine_set ht E (hm μ) (hm ν),
      combine_set ht E (conditional_integrable x y V a) (conditional_integrable x y V a)]
    exact congrArg₂ (·+·) (congrArg (t*·) (hμ.2.2 V a E hE hs))
      (congrArg ((1-t)*·) (hν.2.2 V a E hE hs))

end
end LinIsing.UISDC.RealSpin.Equality

