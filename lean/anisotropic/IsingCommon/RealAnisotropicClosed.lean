import IsingCommon.RealFieldClosed
import IsingCommon.RealFiniteBoundary

/-! Original long physical root, by the pressure / edge propagation
route instead of a classification theorem for all homogeneous states. -/
namespace LinIsing.UISDC.RealSpin
noncomputable section
open RealPlane EqualRatio BoundaryJets.Physical Filter External MeasureTheory
open scoped BigOperators Topology

theorem manuscript_anisotropic :
    Targets.couplingDomainsTarget ∧ Targets.physicalFunctionsTarget ∧
    Orientation.jointBoundaryTarget ∧ Targets.fixedRatioTarget ∧ Targets.equalCouplingsTarget ∧
    FixedJets.boundaryDerivatives ∧ Orientation.sharpTarget ∧
    (Targets.differentialTranscendenceTarget ∧
      ∀ (p : Phase) (J s : ℝ), 0 < J → s ∈ ISO.realInterval (EqualRatio.shortPhase p) →
        ¬ISO.hasRationalGermRelation (SeparantProof.scalarEnergy p J) (s : ℂ)) := by
  obtain ⟨domains, functions, boundary, ratios, equal, _, sharp, transcendence⟩ :=
    complete_physical_main RealSpin.real_spin_identification
  exact ⟨domains, functions, boundary, ratios, equal, FixedJets.manuscript_boundary_derivatives,
    sharp, transcendence, fun p J s hJ hs =>
      ((PhysicalDifferential.manuscript_differential_over_rational_fields.2.2 p J s hJ hs).1)⟩


end
end LinIsing.UISDC.RealSpin

