import IsingCommon.UISDCEulerSpecialization
import IsingCommon.UISDCSepProofEqualApplication
import IsingCommon.UISDCNormalSeries

/-! Lines 2834–2836. Both actual coupling-domain functions have a
transcendental temperature germ on the specified equal-coupling line. -/
noncomputable section
namespace LinIsing.UISDC.Euler
open Set Targets

theorem phase_open_connected (p : Phase) :
    IsOpen (phaseDomain p) ∧ IsConnected (phaseDomain p) := by
  have hc : ContractibleSpace (phaseDomain p) := by
    cases p with
    | high => exact DomainTopology.high_contractible
    | low => exact DomainTopology.low_contractible
  let := hc
  refine ⟨?_,isConnected_iff_connectedSpace.mpr inferInstance⟩
  cases p with
  | high => exact DomainTopology.high_open
  | low => exact DomainTopology.low_open

theorem physical_radial_transcendence (phase : Phase) :
    ∀ q ∈ phaseDomain phase, radialTranscendentalAt (susceptibility phase) q := by
  obtain ⟨t,ht⟩ := (Lines.slice_topology one_pos phase).1.nonempty
  have hp := phase_open_connected phase
  apply radial_transcendence_from_fixed_line hp.1 hp.2
    (InteriorSite.susceptibility_differentiable phase) 1 (t₀:=t)
  · change t∈slice 1 ⁻¹' phaseDomain phase
    rwa [Profiles.exact_pullbacks one_pos]
  · exact (SeparantProof.manuscript_equal_temperature_germs phase ht).1.1

theorem manuscript_radial_derivation : Targets.radialDerivationTarget := by
  refine ⟨?_,physical_radial_transcendence⟩
  rintro D f ho hc hf ratio _ ⟨t,ht,htrans⟩
  exact radial_transcendence_from_fixed_line ho hc hf ratio ht htrans

end LinIsing.UISDC.Euler
