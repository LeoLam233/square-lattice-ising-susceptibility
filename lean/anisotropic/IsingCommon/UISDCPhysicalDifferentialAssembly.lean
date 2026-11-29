import IsingCommon.UISDCUnifiedFinitePhysicalJets
import IsingCommon.UISDCSepProofEqualApplication
import IsingCommon.UISDCSepProofEnergyCorridor

/-! Lines 2797–2814. Apply the original separant in each actual scalar
variable on its own connected physical domain. -/
namespace LinIsing.UISDC.PhysicalDifferential
noncomputable section
open Set Targets FixedJets SeparantProof

theorem prescribed_germs_of_fixed_boundaries (bounds : fixedRatioTarget) {r : ℝ}
    (hr : 0<r) (phase : Phase) {t : ℂ} (ht : t∈sliceRegion phase r) :
    (differentialTranscendentalAt (lineSusceptibility phase r) t ∧
      ¬ISO.hasRationalGermRelation (lineSusceptibility phase r) t) ∧
    ∀ J : ℝ,0<J → differentialTranscendentalAt (energySusceptibility phase r J) t ∧
      ¬ISO.hasRationalGermRelation (energySusceptibility phase r J) t := by
  by_cases he : r=1
  · subst r
    exact manuscript_equal_temperature_germs phase ht
  have hphysical:=bounds r hr phase
  have hd:=phase_region_open hr phase
  have hc:=(Lines.slice_topology hr phase).1
  have hj:=fun order=>manuscript_unequal_temperature_jets hr he phase order
  refine ⟨differential_at_of_physical_arcs hd hc hphysical.2.1 hphysical.2.2.1
    (fun order=>(hj order).1) ht,?_⟩
  intro J hJ
  have henergy:=hphysical.2.2.2 J hJ
  exact differential_at_of_physical_arcs hd hc henergy.1 henergy.2
    (fun order=>(hj order).2 J hJ) ht

theorem all_cleared_germs_of_fixed_boundaries (bounds : fixedRatioTarget) : differentialTranscendenceTarget := by
  refine ⟨fun p _ hs=>(manuscript_equal_scalar_germs p hs).1,?_⟩
  intro r hr p _ ht
  obtain ⟨hline,henergy⟩:=prescribed_germs_of_fixed_boundaries bounds hr p ht
  exact ⟨hline.1,fun J hJ=>(henergy J hJ).1⟩

theorem all_rational_germs_of_fixed_boundaries (bounds : fixedRatioTarget) :
    (∀ phase : Phase,∀ s∈(if phase=.high then disk else exterior),
      ¬ISO.hasRationalGermRelation (isoReduced phase) s) ∧
    (∀ r : ℝ,0<r → ∀ phase : Phase,∀ t∈sliceRegion phase r,
      (¬ISO.hasRationalGermRelation (lineSusceptibility phase r) t) ∧
      ∀ J : ℝ,0<J → ¬ISO.hasRationalGermRelation (energySusceptibility phase r J) t) ∧
    ∀ (phase : Phase) (J s : ℝ),0<J → s∈ISO.realInterval (EqualRatio.shortPhase phase) →
      (¬ISO.hasRationalGermRelation (scalarEnergy phase J) (s:ℂ)) ∧
      scalarEnergy phase J (s:ℂ)=energySusceptibility phase 1 J (Real.arsinh s:ℝ) := by
  refine ⟨fun p _ hs=>(manuscript_equal_scalar_germs p hs).2,?_,?_⟩
  · intro r hr p _ ht
    obtain ⟨h,e⟩:=prescribed_germs_of_fixed_boundaries bounds hr p ht
    exact ⟨h.2,fun J hJ=>(e J hJ).2⟩
  · exact fun _ _ _ hJ hs=>(manuscript_positive_s_energy_germ hJ hs).2

end
end LinIsing.UISDC.PhysicalDifferential
