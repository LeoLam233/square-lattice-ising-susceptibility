import IsingCommon.UISDCCompleteTarget
import IsingCommon.UISDCOrientedCollarBudget
import IsingCommon.UISDCOrientedCollarPeriods
import IsingCommon.UISDCAdmissibleSides
import IsingCommon.UISDCOrientedNegativeTransport

/-! The two physical orientations in Theorem 2.1. The third and seventh clauses below retain their compact parameter estimates in the original angular integrals, and the second clause uses the general DLR identification for the real high-temperature Gibbs state. -/
namespace LinIsing.UISDC.Orientation

theorem lower_negative_family : lowerNegativeTarget := by
  intro d F hF K hK hKP
  exact ⟨lower_negative_domain F hF hK hKP,(lower_compact_indicator F hF hK hKP).1,
    fun η hη=>lower_prescribed_family F hF (hKP hη)⟩

theorem negative_physical_indicator : physicalNegativeTarget := by
  intro den num sw hp ho hn hn' hc V z₀ hv hK hed hd u hu hu₀
  exact every_negative_regular_face sw hp ho hn hn' hc hv hK hed hd hu hu₀

theorem negative_line_indicators : lineNegativeTarget := by
  intro den num sw hp ho hn hn' hc ratio Jx z₀ hratio hJx hz hK hed hd
  exact selected_line_reduced_and_energy sw hp ho hn hn' hc hratio hJx hz hK hed hd

theorem manuscript_joint_boundary : jointBoundaryTarget :=
  ⟨PhysicalBoundary.manuscript_joint_boundary,collar_physical_side,upper_mixed_jets,lower_periods,
    lower_budget,negative_physical_side,lower_negative_family,negative_physical_indicator⟩

theorem manuscript_sharp_asymptotics : sharpTarget :=
  ⟨Quantitative.physical_sharp_asymptotics,negative_physical_side,lower_negative_family,
    lower_coordinate_transport,negative_physical_indicator,negative_line_indicators⟩

end LinIsing.UISDC.Orientation

namespace LinIsing.UISDC

theorem complete_physical_main : Orientation.completePhysicalMainTarget := fun input=>
  ⟨Exhaustion.coupling_domains,physical_functions input,Orientation.manuscript_joint_boundary,
    PhysicalBoundary.manuscript_fixed_ratios,EqualRatio.equal_couplings input,
    FixedJets.manuscript_unified_vi,Orientation.manuscript_sharp_asymptotics,
    PhysicalDifferential.manuscript_differential_transcendence⟩

end LinIsing.UISDC
