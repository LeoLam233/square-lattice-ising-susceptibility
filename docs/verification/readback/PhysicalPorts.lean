import IsoManuscript
import BoundaryJetsManuscript
import PaperAuditSupport

/-! Typecheck each *applied* replacement at the old literature interface.
No new mathematical declarations, no assumed input. -/
open LinIsing.UISDC
open Lean Elab Command
set_option pp.fullNames true
set_option maxHeartbeats 0
run_cmd do
  for n in [``LinIsing.ISO.Sharp.revised_isotropic,
      ``LinIsing.UISDC.RealSpin.Equality.revised_anisotropic,
      ``LinIsing.UISDC.RealSpin.Equality.all_sources] do
    let .thmInfo info ← getConstInfo n | throwError "not a theorem: {n}"
    if info.type.isForall then throwError "unexpected outer parameter: {n}"
    logInfo m!"NO_OUTER_PARAMETERS|{n}"
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|1|45,47"
example : ∀ p x y, realPhase p x y → RealPlane.OrderedPlaneSeries p x y := RealSpin.scalar_expansion
#check (show ∀ p x y, realPhase p x y → RealPlane.OrderedPlaneSeries p x y from RealSpin.scalar_expansion)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|2|4"
example : IsotropicResponse.PeriodicExpansion := RealSpin.iso_ff RealSpin.scalar_expansion
#check (show IsotropicResponse.PeriodicExpansion from RealSpin.iso_ff RealSpin.scalar_expansion)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|3|1,4"
example : IsotropicResponse.IsotropicBoundaryValues := RealSpin.iso_boundary RealSpin.scalar_expansion
#check (show IsotropicResponse.IsotropicBoundaryValues from RealSpin.iso_boundary RealSpin.scalar_expansion)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|4|47"
example : ∀ (x y : ℝ), 0<x → 0<y → RealPlane.FiniteBoundaryComparison x y := RealSpin.Edges.finite_comparison
#check (show ∀ (x y : ℝ), 0<x → 0<y → RealPlane.FiniteBoundaryComparison x y from RealSpin.Edges.finite_comparison)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|5|47"
example : ∀ (x y : ℝ), 0<x → 0<y → RealPlane.BoxStates x y := RealSpin.Equality.boxes_all
#check (show ∀ (x y : ℝ), 0<x → 0<y → RealPlane.BoxStates x y from RealSpin.Equality.boxes_all)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|6|47"
example : ∀ (x y : ℝ), 0<x → 0<y → RealPlane.HomogeneousPairMixture x y := RealSpin.Equality.mixture_all
#check (show ∀ (x y : ℝ), 0<x → 0<y → RealPlane.HomogeneousPairMixture x y from RealSpin.Equality.mixture_all)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|7|17,49"
example : Graph.publishedSimpleGraphGHS := RealSpin.Four.simple_graph_ghs
#check (show Graph.publishedSimpleGraphGHS from RealSpin.Four.simple_graph_ghs)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|8|17,49"
example : Graph.publishedFiniteGraphGHS ∧ BoundaryJets.Physical.FiniteIsingGHS := ⟨RealSpin.Four.finite_graph_ghs, RealSpin.Four.box_ghs⟩
#check (show Graph.publishedFiniteGraphGHS ∧ BoundaryJets.Physical.FiniteIsingGHS from ⟨RealSpin.Four.finite_graph_ghs, RealSpin.Four.box_ghs⟩)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|9|17,49"
example : BoundaryJets.Physical.FiniteIsingGKS2 := EnergyField.spin_covariance_from_ghs RealSpin.Four.finite_graph_ghs
#check (show BoundaryJets.Physical.FiniteIsingGKS2 from EnergyField.spin_covariance_from_ghs RealSpin.Four.finite_graph_ghs)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|10|45,47,49"
example : External.publishedONGP := RealSpin.Equality.via_equilibrium
#check (show External.publishedONGP from RealSpin.Equality.via_equilibrium)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|11|1,4"
example : LinIsing.ISO.PublishedSiteExpansion := RealSpin.isotropic_sites_and_response.1
#check (show LinIsing.ISO.PublishedSiteExpansion from RealSpin.isotropic_sites_and_response.1)
run_cmd Lean.logInfo "CHECK_APPLIED_PORT|12|1,17"
example : LinIsing.ISO.PublishedEnergyResponse := RealSpin.isotropic_sites_and_response.2
#check (show LinIsing.ISO.PublishedEnergyResponse from RealSpin.isotropic_sites_and_response.2)
#print axioms LinIsing.UISDC.RealSpin.Four.finite_graph_ghs
#print axioms LinIsing.UISDC.RealSpin.Equality.via_equilibrium
#print axioms LinIsing.UISDC.RealSpin.Equality.all_sources
#print axioms LinIsing.UISDC.RealSpin.isotropic_sites_and_response
#print axioms LinIsing.ISO.Sharp.revised_isotropic
#print axioms LinIsing.UISDC.RealSpin.Equality.revised_anisotropic
run_cmd Lean.logInfo "ALL_TWELVE_PORTS_TYPECHECKED"
