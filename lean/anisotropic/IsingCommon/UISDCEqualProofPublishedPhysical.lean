import IsingCommon.UISDCEqualProofExternalGraph
import IsingCommon.UISDCEqualProofEnergySeed
import IsingCommon.ISOPhysicalSum

/-! Real physical identification directly from the two printed source
inputs in their graph and spin normalizations. The energy-field derivative
is proved from finite boxes and common-coupling connected correlations. -/
namespace LinIsing.UISDC.EqualRatio
noncomputable section
open Set Filter
open scoped Topology

theorem both_real_identifications (ongp : External.publishedONGP) (ghs : Graph.publishedSimpleGraphGHS) :
    (∀ (p : ISO.Phase) (s : ℝ),s∈ISO.realInterval p →
      Summable (ISO.realConnected p s) ∧ (ISO.realSusceptibility p s:ℂ)=ISO.reduced p (s:ℂ)) ∧
    (∀ (J : ℝ),0<J → ∀ (p : ISO.Phase) (s : ℝ),s∈ISO.realInterval p →
      (ISO.realFieldResponse p J s:ℂ)=ISO.highBeta J (s:ℂ)*ISO.reduced p (s:ℂ)) ∧
    ∀ (phase : Phase) (t J r : ℝ),0<t → 0<J → 0<r → realPhase phase (t/2) (r*t/2) →
      let β:=t/(2*J)
      let m:=EnergyField.thermalMagnetization β J (r*J)
      let χ:=β*∑' v,realConnected phase (t/2) (r*t/2) v
      (∀ u,Tendsto (BoundaryJets.Physical.boxMean β J (r*J) (fun _ => u) 0) atTop (𝓝 (m u))) ∧
      energySusceptibility phase r J (t:ℂ)=(χ:ℂ) ∧
      match phase with
      | .high => HasDerivAt m χ 0
      | .low => HasDerivWithinAt m χ (Ici 0) 0 := by
  have source:=Graph.simpleGraph_iff_labelled.mp ghs
  obtain ⟨sites,field⟩:=actual_equal_physical_seeds ongp source
  refine ⟨ISO.physical_reduced_identification sites,ISO.physical_field_identification sites field,?_⟩
  intro p t J r ht hJ hr hph
  cases p <;> exact EnergyField.temperature_slice_energy ongp source _ ht hJ hr hph

end
end LinIsing.UISDC.EqualRatio
