import IsingCommon.UISDCOrientationTargets
import IsingCommon.UISDCPhysicalMain

/-! The eight clauses of UISDC Theorem 2.1, with both physical orientations written out in the third and seventh clauses. -/
namespace LinIsing.UISDC.Orientation

def completePhysicalMainTarget : Prop :=
  External.publishedONGP →
    Targets.couplingDomainsTarget ∧ Targets.physicalFunctionsTarget ∧
    jointBoundaryTarget ∧ Targets.fixedRatioTarget ∧
    Targets.equalCouplingsTarget ∧ Quantitative.unifiedVITarget ∧
    sharpTarget ∧ Targets.differentialTranscendenceTarget

end LinIsing.UISDC.Orientation
