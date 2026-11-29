import IsingCommon.UISDCExhaustion
import IsingCommon.UISDCPhysicalIdentification
import IsingCommon.UISDCJointPhysicalBoundary
import IsingCommon.UISDCPhysicalFixedRatios
import IsingCommon.UISDCEqualProofMain
import IsingCommon.UISDCUnifiedFinitePhysicalJets
import IsingCommon.UISDCLocalSharpAsymptotics
import IsingCommon.UISDCManuscriptDifferential

/-! Original Theorem 2.1, lines 206–295. The published real-temperature
input identifies the genuine equilibrium functions in (ii) and fixes the
complex low-temperature onsite normalization in (v). -/
namespace LinIsing.UISDC

theorem physical_main (input : External.publishedONGP) :
    Targets.couplingDomainsTarget ∧ Targets.physicalFunctionsTarget ∧
    Targets.jointBoundaryTarget ∧ Targets.fixedRatioTarget ∧
    Targets.equalCouplingsTarget ∧ Quantitative.unifiedVITarget ∧
    Quantitative.unifiedVIITarget ∧ Targets.differentialTranscendenceTarget :=
  ⟨Exhaustion.coupling_domains, physical_functions input,
    PhysicalBoundary.manuscript_joint_boundary, PhysicalBoundary.manuscript_fixed_ratios,
    EqualRatio.equal_couplings input, FixedJets.manuscript_unified_vi,
    Quantitative.physical_sharp_asymptotics, PhysicalDifferential.manuscript_differential_transcendence⟩

end LinIsing.UISDC
