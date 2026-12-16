import IsoManuscript
import PaperAuditSupport

/-! Diagnostic for a frozen paper root. Each node is written once. The outgoing
edge lists distinguish references in the type, the actual kernel value, and
the extra constructor or recursor references recorded by the pinned checker. -/
namespace PaperAuditGraph
open Lean Elab Command PaperAuditSupport

private def idsFor (indices : Std.HashMap Name Nat) (refs : NameSet) :
    CommandElabM (Array Nat) := do
  let mut result := #[]
  for n in refs.toArray do
    let some i := indices[n]? | throwError "No index for dependency {n}"
    result := result.push i
  return result.qsort (· < ·)

syntax (name := paperDependencyGraph) "#paper_dependency_graph " str " [" ident,* "]" : command

elab_rules : command
  | `(#paper_dependency_graph $path:str [$roots:ident,*]) => do
    let env := (← getEnv).setExporting false
    let names := roots.getElems.map (·.getId)
    let rootSet : NameSet := .ofList names.toList
    let state := ((names.forM (visit env)).run ({} : ClosureState)).2
    unless state.missing.isEmpty do
      throwError "Missing constants in the compiled proof graph: {state.missing.toArray}"
    let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
    for n in state.axioms.toArray do
      unless standard.contains n do
        throwError "Nonstandard axiom in compiled proof graph: {n}"
    let ordered := state.seen.toArray.qsort Name.lt
    let mut indices : Std.HashMap Name Nat := {}
    for n in ordered do
      indices := indices.insert n indices.size
    let out ← IO.FS.Handle.mk path.getString .write
    let header := Json.mkObj [("schema", toJson (1 : Nat)), ("nodes", toJson ordered.size),
      ("roots", toJson (names.map toString)),
      ("axioms", toJson ((state.axioms.toArray.qsort Name.lt).map toString))]
    out.putStrLn header.compress
    let cachedModuleNames := env.header.moduleNames
    for n in ordered do
      let some info := env.checked.get.find? n | throwError "Unknown compiled constant {n}"
      let some id := indices[n]? | throwError "Missing index for {n}"
      let origin := match env.getModuleIdxFor? n with
        | some idx => cachedModuleNames[idx.toNat]!
        | none => env.mainModule
      let typeDeps := info.type.getUsedConstantsAsSet
      let valueDeps := match info.value? (allowOpaque := true) with
        | some body => body.getUsedConstantsAsSet
        | none => ({} : NameSet)
      let allDeps := info.getUsedConstantsAsSet
      let familyDeps := allDeps.toArray.foldl (init := ({} : NameSet)) fun ds dep =>
        if typeDeps.contains dep || valueDeps.contains dep then ds else ds.insert dep
      let t ← idsFor indices typeDeps
      let v ← idsFor indices valueDeps
      let f ← idsFor indices familyDeps
      let mut range := Json.null
      if rootSet.contains n then
        if let some r ← Lean.findDeclarationRanges? n then
          range := toJson #[r.range.pos.line, r.range.endPos.line]
      let row := Json.arr #[toJson id, toJson n.toString, toJson (constantKind info),
        toJson origin.toString, toJson t, toJson v, toJson f, range]
      out.putStrLn row.compress
    out.flush
    logInfo m!"PAPER_GRAPH_COMPLETE|{ordered.size}|{names.size}|{path.getString}"

end PaperAuditGraph

set_option maxHeartbeats 0
set_option pp.universes true
set_option pp.explicit true
run_cmd do
  for n in (← Lean.getEnv).header.moduleNames do
    Lean.logInfo m!"PAPER_IMPORT|{n}"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|Complex.hasSum_deriv_of_summable_norm"
#check @Complex.hasSum_deriv_of_summable_norm
#print axioms Complex.hasSum_deriv_of_summable_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|Complex.hasSum_deriv_of_summable_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le"
#check @Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
#print axioms Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
run_cmd Lean.logInfo "PAPER_ITEM_END|Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|Filter.EventuallyEq.deriv_eq"
#check @Filter.EventuallyEq.deriv_eq
#print axioms Filter.EventuallyEq.deriv_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|Filter.EventuallyEq.deriv_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_constrained_damping_sum"
#check @LinIsing.ISO.actual_constrained_damping_sum
#print axioms LinIsing.ISO.actual_constrained_damping_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_constrained_damping_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_full_jet_uniform"
#check @LinIsing.ISO.actual_full_jet_uniform
#print axioms LinIsing.ISO.actual_full_jet_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_full_jet_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_lower_poles_uniform"
#check @LinIsing.ISO.actual_lower_poles_uniform
#print axioms LinIsing.ISO.actual_lower_poles_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_lower_poles_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_particle_site_sum"
#check @LinIsing.ISO.actual_particle_site_sum
#print axioms LinIsing.ISO.actual_particle_site_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_particle_site_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_section_homotopy_tube"
#check @LinIsing.ISO.actual_section_homotopy_tube
#print axioms LinIsing.ISO.actual_section_homotopy_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_section_homotopy_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.admitted_constrained_center"
#check @LinIsing.ISO.admitted_constrained_center
#print axioms LinIsing.ISO.admitted_constrained_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.admitted_constrained_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.admitted_energy_interval"
#check @LinIsing.ISO.admitted_energy_interval
#print axioms LinIsing.ISO.admitted_energy_interval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.admitted_energy_interval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.admitted_grid_has_least_order"
#check @LinIsing.ISO.admitted_grid_has_least_order
#print axioms LinIsing.ISO.admitted_grid_has_least_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.admitted_grid_has_least_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.admitted_grid_integral"
#check @LinIsing.ISO.admitted_grid_integral
#print axioms LinIsing.ISO.admitted_grid_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.admitted_grid_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.admitted_near_energy"
#check @LinIsing.ISO.admitted_near_energy
#print axioms LinIsing.ISO.admitted_near_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.admitted_near_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.affine_graph_stokes"
#check @LinIsing.ISO.affine_graph_stokes
#print axioms LinIsing.ISO.affine_graph_stokes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.affine_graph_stokes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.all_collision_annuli"
#check @LinIsing.ISO.all_collision_annuli
#print axioms LinIsing.ISO.all_collision_annuli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.all_collision_annuli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.all_section_angles_ae_off_walls"
#check @LinIsing.ISO.all_section_angles_ae_off_walls
#print axioms LinIsing.ISO.all_section_angles_ae_off_walls
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.all_section_angles_ae_off_walls"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.all_tail_site_jet_bounds"
#check @LinIsing.ISO.all_tail_site_jet_bounds
#print axioms LinIsing.ISO.all_tail_site_jet_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.all_tail_site_jet_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_angular_integral"
#check @LinIsing.ISO.analytic_angular_integral
#print axioms LinIsing.ISO.analytic_angular_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_angular_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_disk_submean"
#check @LinIsing.ISO.analytic_disk_submean
#print axioms LinIsing.ISO.analytic_disk_submean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_disk_submean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_energy_derivative"
#check @LinIsing.ISO.analytic_energy_derivative
#print axioms LinIsing.ISO.analytic_energy_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_energy_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_exp_dslope"
#check @LinIsing.ISO.analytic_exp_dslope
#print axioms LinIsing.ISO.analytic_exp_dslope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_exp_dslope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_glue_real_axis"
#check @LinIsing.ISO.analytic_glue_real_axis
#print axioms LinIsing.ISO.analytic_glue_real_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_glue_real_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_graph_cubature"
#check @LinIsing.ISO.analytic_graph_cubature
#print axioms LinIsing.ISO.analytic_graph_cubature
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_graph_cubature"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_product_chain_jet"
#check @LinIsing.ISO.analytic_product_chain_jet
#print axioms LinIsing.ISO.analytic_product_chain_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_product_chain_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_weighted_compact_graph"
#check @LinIsing.ISO.analytic_weighted_compact_graph
#print axioms LinIsing.ISO.analytic_weighted_compact_graph
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_weighted_compact_graph"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularDenominatorLine_analyticAt_zero"
#check @LinIsing.ISO.angularDenominatorLine_analyticAt_zero
#print axioms LinIsing.ISO.angularDenominatorLine_analyticAt_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularDenominatorLine_analyticAt_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularDenominatorLine_eq_exp"
#check @LinIsing.ISO.angularDenominatorLine_eq_exp
#print axioms LinIsing.ISO.angularDenominatorLine_eq_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularDenominatorLine_eq_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularDenominatorLine_real_jet"
#check @LinIsing.ISO.angularDenominatorLine_real_jet
#print axioms LinIsing.ISO.angularDenominatorLine_real_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularDenominatorLine_real_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularEntry_area"
#check @LinIsing.ISO.angularEntry_area
#print axioms LinIsing.ISO.angularEntry_area
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularEntry_area"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularGap_inverse_area"
#check @LinIsing.ISO.angularGap_inverse_area
#print axioms LinIsing.ISO.angularGap_inverse_area
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularGap_inverse_area"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularPartial_analytic"
#check @LinIsing.ISO.angularPartial_analytic
#print axioms LinIsing.ISO.angularPartial_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularPartial_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularPartial_hasDerivAt"
#check @LinIsing.ISO.angularPartial_hasDerivAt
#print axioms LinIsing.ISO.angularPartial_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularPartial_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angularRowNorm_area"
#check @LinIsing.ISO.angularRowNorm_area
#print axioms LinIsing.ISO.angularRowNorm_area
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angularRowNorm_area"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angular_integral_neg"
#check @LinIsing.ISO.angular_integral_neg
#print axioms LinIsing.ISO.angular_integral_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angular_integral_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angular_mass_pos"
#check @LinIsing.ISO.angular_mass_pos
#print axioms LinIsing.ISO.angular_mass_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angular_mass_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angular_row_log_mean"
#check @LinIsing.ISO.angular_row_log_mean
#print axioms LinIsing.ISO.angular_row_log_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angular_row_log_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angular_taylor_coeffs"
#check @LinIsing.ISO.angular_taylor_coeffs
#print axioms LinIsing.ISO.angular_taylor_coeffs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angular_taylor_coeffs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.annulus_profile_le"
#check @LinIsing.ISO.annulus_profile_le
#print axioms LinIsing.ISO.annulus_profile_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.annulus_profile_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.below_critical_actual_jet_uniform"
#check @LinIsing.ISO.below_critical_actual_jet_uniform
#print axioms LinIsing.ISO.below_critical_actual_jet_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.below_critical_actual_jet_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.boundaryPhase_le_endpoint"
#check @LinIsing.ISO.boundaryPhase_le_endpoint
#print axioms LinIsing.ISO.boundaryPhase_le_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.boundaryPhase_le_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.boundary_coordinate_trace"
#check @LinIsing.ISO.boundary_coordinate_trace
#print axioms LinIsing.ISO.boundary_coordinate_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.boundary_coordinate_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.boundary_for_real_continued_beta"
#check @LinIsing.ISO.boundary_for_real_continued_beta
#print axioms LinIsing.ISO.boundary_for_real_continued_beta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.boundary_for_real_continued_beta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.boundary_reciprocal_roots"
#check @LinIsing.ISO.boundary_reciprocal_roots
#print axioms LinIsing.ISO.boundary_reciprocal_roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.boundary_reciprocal_roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.bounded_analytic_ray"
#check @LinIsing.ISO.bounded_analytic_ray
#print axioms LinIsing.ISO.bounded_analytic_ray
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.bounded_analytic_ray"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.bounded_section_tube"
#check @LinIsing.ISO.bounded_section_tube
#print axioms LinIsing.ISO.bounded_section_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.bounded_section_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.canceled_pair_analyticAt"
#check @LinIsing.ISO.canceled_pair_analyticAt
#print axioms LinIsing.ISO.canceled_pair_analyticAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.canceled_pair_analyticAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.canceled_pair_eq_H"
#check @LinIsing.ISO.canceled_pair_eq_H
#print axioms LinIsing.ISO.canceled_pair_eq_H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.canceled_pair_eq_H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.carry_zero_to_collar"
#check @LinIsing.ISO.carry_zero_to_collar
#print axioms LinIsing.ISO.carry_zero_to_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.carry_zero_to_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cauchy_det"
#check @LinIsing.ISO.cauchy_det
#print axioms LinIsing.ISO.cauchy_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cauchy_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cellGraph_eq_physical"
#check @LinIsing.ISO.cellGraph_eq_physical
#print axioms LinIsing.ISO.cellGraph_eq_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cellGraph_eq_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.centered_profile_sum"
#check @LinIsing.ISO.centered_profile_sum
#print axioms LinIsing.ISO.centered_profile_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.centered_profile_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chain_coefficient_analytic"
#check @LinIsing.ISO.chain_coefficient_analytic
#print axioms LinIsing.ISO.chain_coefficient_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chain_coefficient_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chain_coefficient_leading"
#check @LinIsing.ISO.chain_coefficient_leading
#print axioms LinIsing.ISO.chain_coefficient_leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chain_coefficient_leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chartB_analytic"
#check @LinIsing.ISO.chartB_analytic
#print axioms LinIsing.ISO.chartB_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chartB_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chartD_analytic"
#check @LinIsing.ISO.chartD_analytic
#print axioms LinIsing.ISO.chartD_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chartD_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chartNumerator_at_center"
#check @LinIsing.ISO.chartNumerator_at_center
#print axioms LinIsing.ISO.chartNumerator_at_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chartNumerator_at_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chartRoot_regular"
#check @LinIsing.ISO.chartRoot_regular
#print axioms LinIsing.ISO.chartRoot_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chartRoot_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chart_angle_difference"
#check @LinIsing.ISO.chart_angle_difference
#print axioms LinIsing.ISO.chart_angle_difference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chart_angle_difference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chart_pair_factor"
#check @LinIsing.ISO.chart_pair_factor
#print axioms LinIsing.ISO.chart_pair_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chart_pair_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chart_pole_uniform_majorant"
#check @LinIsing.ISO.chart_pole_uniform_majorant
#print axioms LinIsing.ISO.chart_pole_uniform_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chart_pole_uniform_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chart_product_factor"
#check @LinIsing.ISO.chart_product_factor
#print axioms LinIsing.ISO.chart_product_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chart_product_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chart_recovers_temperature"
#check @LinIsing.ISO.chart_recovers_temperature
#print axioms LinIsing.ISO.chart_recovers_temperature
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chart_recovers_temperature"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.chebyshev_root_real_interval"
#check @LinIsing.ISO.chebyshev_root_real_interval
#print axioms LinIsing.ISO.chebyshev_root_real_interval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.chebyshev_root_real_interval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.clear_reciprocal_relation"
#check @LinIsing.ISO.clear_reciprocal_relation
#print axioms LinIsing.ISO.clear_reciprocal_relation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.clear_reciprocal_relation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cleared_jet_identity"
#check @LinIsing.ISO.cleared_jet_identity
#print axioms LinIsing.ISO.cleared_jet_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cleared_jet_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cleared_jet_nonzero"
#check @LinIsing.ISO.cleared_jet_nonzero
#print axioms LinIsing.ISO.cleared_jet_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cleared_jet_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.closed_form_box_boundary"
#check @LinIsing.ISO.closed_form_box_boundary
#print axioms LinIsing.ISO.closed_form_box_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.closed_form_box_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collisionCenters_mem"
#check @LinIsing.ISO.collisionCenters_mem
#print axioms LinIsing.ISO.collisionCenters_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collisionCenters_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collisionCutoff_inside"
#check @LinIsing.ISO.collisionCutoff_inside
#print axioms LinIsing.ISO.collisionCutoff_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collisionCutoff_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collisionCutoff_smooth"
#check @LinIsing.ISO.collisionCutoff_smooth
#print axioms LinIsing.ISO.collisionCutoff_smooth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collisionCutoff_smooth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collisionDenominator_axis_jet"
#check @LinIsing.ISO.collisionDenominator_axis_jet
#print axioms LinIsing.ISO.collisionDenominator_axis_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collisionDenominator_axis_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_chart_mean"
#check @LinIsing.ISO.collision_chart_mean
#print axioms LinIsing.ISO.collision_chart_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_chart_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_graph_angular_jet"
#check @LinIsing.ISO.collision_graph_angular_jet
#print axioms LinIsing.ISO.collision_graph_angular_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_graph_angular_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_joint_expansion"
#check @LinIsing.ISO.collision_joint_expansion
#print axioms LinIsing.ISO.collision_joint_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_joint_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_mem_finite_energies"
#check @LinIsing.ISO.collision_mem_finite_energies
#print axioms LinIsing.ISO.collision_mem_finite_energies
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_mem_finite_energies"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_order_one_impossible"
#check @LinIsing.ISO.collision_order_one_impossible
#print axioms LinIsing.ISO.collision_order_one_impossible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_order_one_impossible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_quadratic_constants_pos"
#check @LinIsing.ISO.collision_quadratic_constants_pos
#print axioms LinIsing.ISO.collision_quadratic_constants_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_quadratic_constants_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.collision_sector_bound"
#check @LinIsing.ISO.collision_sector_bound
#print axioms LinIsing.ISO.collision_sector_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.collision_sector_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.commonCenterPhase_formula"
#check @LinIsing.ISO.commonCenterPhase_formula
#print axioms LinIsing.ISO.commonCenterPhase_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.commonCenterPhase_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.commonCenterPhase_ne_zero"
#check @LinIsing.ISO.commonCenterPhase_ne_zero
#print axioms LinIsing.ISO.commonCenterPhase_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.commonCenterPhase_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_common_translation"
#check @LinIsing.ISO.compact_common_translation
#print axioms LinIsing.ISO.compact_common_translation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_common_translation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_graph_nonvanishing"
#check @LinIsing.ISO.compact_graph_nonvanishing
#print axioms LinIsing.ISO.compact_graph_nonvanishing
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_graph_nonvanishing"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_graph_phase"
#check @LinIsing.ISO.compact_graph_phase
#print axioms LinIsing.ISO.compact_graph_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_graph_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_mixed_graph"
#check @LinIsing.ISO.compact_mixed_graph
#print axioms LinIsing.ISO.compact_mixed_graph
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_mixed_graph"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_regular_bulk_tube"
#check @LinIsing.ISO.compact_regular_bulk_tube
#print axioms LinIsing.ISO.compact_regular_bulk_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_regular_bulk_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_site_first_bound"
#check @LinIsing.ISO.compact_site_first_bound
#print axioms LinIsing.ISO.compact_site_first_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_site_first_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_slit_factors"
#check @LinIsing.ISO.compact_slit_factors
#print axioms LinIsing.ISO.compact_slit_factors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_slit_factors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.compact_two_parameter_estimate"
#check @LinIsing.ISO.compact_two_parameter_estimate
#print axioms LinIsing.ISO.compact_two_parameter_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.compact_two_parameter_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.complete_chart_section"
#check @LinIsing.ISO.complete_chart_section
#print axioms LinIsing.ISO.complete_chart_section
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.complete_chart_section"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.complete_critical_chart_divergence"
#check @LinIsing.ISO.complete_critical_chart_divergence
#print axioms LinIsing.ISO.complete_critical_chart_divergence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.complete_critical_chart_divergence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.complete_critical_particle_divergence"
#check @LinIsing.ISO.complete_critical_particle_divergence
#print axioms LinIsing.ISO.complete_critical_particle_divergence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.complete_critical_particle_divergence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.complete_subcritical_chart_bound"
#check @LinIsing.ISO.complete_subcritical_chart_bound
#print axioms LinIsing.ISO.complete_subcritical_chart_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.complete_subcritical_chart_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.complete_subcritical_particle_bound"
#check @LinIsing.ISO.complete_subcritical_particle_bound
#print axioms LinIsing.ISO.complete_subcritical_particle_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.complete_subcritical_particle_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constant_graph_pole_iff"
#check @LinIsing.ISO.constant_graph_pole_iff
#print axioms LinIsing.ISO.constant_graph_pole_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constant_graph_pole_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrainedCenterFamily_compact"
#check @LinIsing.ISO.constrainedCenterFamily_compact
#print axioms LinIsing.ISO.constrainedCenterFamily_compact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrainedCenterFamily_compact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrainedPoints_shift"
#check @LinIsing.ISO.constrainedPoints_shift
#print axioms LinIsing.ISO.constrainedPoints_shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrainedPoints_shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_center_strict"
#check @LinIsing.ISO.constrained_center_strict
#print axioms LinIsing.ISO.constrained_center_strict
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_center_strict"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_density_factor"
#check @LinIsing.ISO.constrained_density_factor
#print axioms LinIsing.ISO.constrained_density_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_density_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_graph_character"
#check @LinIsing.ISO.constrained_graph_character
#print axioms LinIsing.ISO.constrained_graph_character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_graph_character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_graph_imaginary_sum"
#check @LinIsing.ISO.constrained_graph_imaginary_sum
#print axioms LinIsing.ISO.constrained_graph_imaginary_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_graph_imaginary_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_pole_exclusion"
#check @LinIsing.ISO.constrained_pole_exclusion
#print axioms LinIsing.ISO.constrained_pole_exclusion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_pole_exclusion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.constrained_real_pole_locus"
#check @LinIsing.ISO.constrained_real_pole_locus
#print axioms LinIsing.ISO.constrained_real_pole_locus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.constrained_real_pole_locus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.continued_phase_endpoint"
#check @LinIsing.ISO.continued_phase_endpoint
#print axioms LinIsing.ISO.continued_phase_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.continued_phase_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.continued_phase_exterior"
#check @LinIsing.ISO.continued_phase_exterior
#print axioms LinIsing.ISO.continued_phase_exterior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.continued_phase_exterior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.continued_phase_interior"
#check @LinIsing.ISO.continued_phase_interior
#print axioms LinIsing.ISO.continued_phase_interior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.continued_phase_interior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.continuous_zero_from_high_collisions"
#check @LinIsing.ISO.continuous_zero_from_high_collisions
#print axioms LinIsing.ISO.continuous_zero_from_high_collisions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.continuous_zero_from_high_collisions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_abs_le"
#check @LinIsing.ISO.contourProfile_abs_le
#print axioms LinIsing.ISO.contourProfile_abs_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_abs_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_circle_endpoints"
#check @LinIsing.ISO.contourProfile_circle_endpoints
#print axioms LinIsing.ISO.contourProfile_circle_endpoints
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_circle_endpoints"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_inner"
#check @LinIsing.ISO.contourProfile_inner
#print axioms LinIsing.ISO.contourProfile_inner
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_inner"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_left_line"
#check @LinIsing.ISO.contourProfile_left_line
#print axioms LinIsing.ISO.contourProfile_left_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_left_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_right"
#check @LinIsing.ISO.contourProfile_right
#print axioms LinIsing.ISO.contourProfile_right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.contourProfile_right_line"
#check @LinIsing.ISO.contourProfile_right_line
#print axioms LinIsing.ISO.contourProfile_right_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.contourProfile_right_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.coordinate_on_region"
#check @LinIsing.ISO.coordinate_on_region
#print axioms LinIsing.ISO.coordinate_on_region
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.coordinate_on_region"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cosineSite_eq_siteCoefficient"
#check @LinIsing.ISO.cosineSite_eq_siteCoefficient
#print axioms LinIsing.ISO.cosineSite_eq_siteCoefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cosineSite_eq_siteCoefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.criticalAnnulus_diverges"
#check @LinIsing.ISO.criticalAnnulus_diverges
#print axioms LinIsing.ISO.criticalAnnulus_diverges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.criticalAnnulus_diverges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.criticalOrder_even"
#check @LinIsing.ISO.criticalOrder_even
#print axioms LinIsing.ISO.criticalOrder_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.criticalOrder_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.criticalOrder_exceeds"
#check @LinIsing.ISO.criticalOrder_exceeds
#print axioms LinIsing.ISO.criticalOrder_exceeds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.criticalOrder_exceeds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.criticalOrder_le_iff"
#check @LinIsing.ISO.criticalOrder_le_iff
#print axioms LinIsing.ISO.criticalOrder_le_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.criticalOrder_le_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.criticalOrder_odd"
#check @LinIsing.ISO.criticalOrder_odd
#print axioms LinIsing.ISO.criticalOrder_odd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.criticalOrder_odd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.critical_profile_radial"
#check @LinIsing.ISO.critical_profile_radial
#print axioms LinIsing.ISO.critical_profile_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.critical_profile_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cube_time_swap_integrable"
#check @LinIsing.ISO.cube_time_swap_integrable
#print axioms LinIsing.ISO.cube_time_swap_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cube_time_swap_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.cutoff_jet_split"
#check @LinIsing.ISO.cutoff_jet_split
#print axioms LinIsing.ISO.cutoff_jet_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.cutoff_jet_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.deformedSpectral_im"
#check @LinIsing.ISO.deformedSpectral_im
#print axioms LinIsing.ISO.deformedSpectral_im
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.deformedSpectral_im"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.dense_arbitrarily_high_first_order"
#check @LinIsing.ISO.dense_arbitrarily_high_first_order
#print axioms LinIsing.ISO.dense_arbitrarily_high_first_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.dense_arbitrarily_high_first_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.derivativePhase_formula"
#check @LinIsing.ISO.derivativePhase_formula
#print axioms LinIsing.ISO.derivativePhase_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.derivativePhase_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.derivativePhase_ne_zero"
#check @LinIsing.ISO.derivativePhase_ne_zero
#print axioms LinIsing.ISO.derivativePhase_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.derivativePhase_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.diagonal_is_collision"
#check @LinIsing.ISO.diagonal_is_collision
#print axioms LinIsing.ISO.diagonal_is_collision
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.diagonal_is_collision"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.diskRoot_analytic_offSegment"
#check @LinIsing.ISO.diskRoot_analytic_offSegment
#print axioms LinIsing.ISO.diskRoot_analytic_offSegment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.diskRoot_analytic_offSegment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.diskRoot_spec"
#check @LinIsing.ISO.diskRoot_spec
#print axioms LinIsing.ISO.diskRoot_spec
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.diskRoot_spec"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.diskRoot_unique"
#check @LinIsing.ISO.diskRoot_unique
#print axioms LinIsing.ISO.diskRoot_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.diskRoot_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.disk_row_jensen"
#check @LinIsing.ISO.disk_row_jensen
#print axioms LinIsing.ISO.disk_row_jensen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.disk_row_jensen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.distinct_direction_exists"
#check @LinIsing.ISO.distinct_direction_exists
#print axioms LinIsing.ISO.distinct_direction_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.distinct_direction_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.divergent_norm_add_bounded"
#check @LinIsing.ISO.divergent_norm_add_bounded
#print axioms LinIsing.ISO.divergent_norm_add_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.divergent_norm_add_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.dividedPair_at_center"
#check @LinIsing.ISO.dividedPair_at_center
#print axioms LinIsing.ISO.dividedPair_at_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.dividedPair_at_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.doubleCircleCoefficient_swap"
#check @LinIsing.ISO.doubleCircleCoefficient_swap
#print axioms LinIsing.ISO.doubleCircleCoefficient_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.doubleCircleCoefficient_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.doubleCircle_eq_physical_site"
#check @LinIsing.ISO.doubleCircle_eq_physical_site
#print axioms LinIsing.ISO.doubleCircle_eq_physical_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.doubleCircle_eq_physical_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.doubleDensity_swap"
#check @LinIsing.ISO.doubleDensity_swap
#print axioms LinIsing.ISO.doubleDensity_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.doubleDensity_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_damping_dominates"
#check @LinIsing.ISO.endpoint_damping_dominates
#print axioms LinIsing.ISO.endpoint_damping_dominates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_damping_dominates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_im_lower"
#check @LinIsing.ISO.endpoint_im_lower
#print axioms LinIsing.ISO.endpoint_im_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_im_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_im_over_damping"
#check @LinIsing.ISO.endpoint_im_over_damping
#print axioms LinIsing.ISO.endpoint_im_over_damping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_im_over_damping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_phase_inequality"
#check @LinIsing.ISO.endpoint_phase_inequality
#print axioms LinIsing.ISO.endpoint_phase_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_phase_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_profile_product"
#check @LinIsing.ISO.endpoint_profile_product
#print axioms LinIsing.ISO.endpoint_profile_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_profile_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energyPartial_analytic"
#check @LinIsing.ISO.energyPartial_analytic
#print axioms LinIsing.ISO.energyPartial_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energyPartial_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energyQuotient_deriv"
#check @LinIsing.ISO.energyQuotient_deriv
#print axioms LinIsing.ISO.energyQuotient_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energyQuotient_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energy_derivative_nonzero"
#check @LinIsing.ISO.energy_derivative_nonzero
#print axioms LinIsing.ISO.energy_derivative_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energy_derivative_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energy_im_sign"
#check @LinIsing.ISO.energy_im_sign
#print axioms LinIsing.ISO.energy_im_sign
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energy_im_sign"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energy_mem_slit"
#check @LinIsing.ISO.energy_mem_slit
#print axioms LinIsing.ISO.energy_mem_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energy_mem_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energy_real_gt_two"
#check @LinIsing.ISO.energy_real_gt_two
#print axioms LinIsing.ISO.energy_real_gt_two
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energy_real_gt_two"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.energy_taylor_coeff"
#check @LinIsing.ISO.energy_taylor_coeff
#print axioms LinIsing.ISO.energy_taylor_coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.energy_taylor_coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.even_annulus_value"
#check @LinIsing.ISO.even_annulus_value
#print axioms LinIsing.ISO.even_annulus_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.even_annulus_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.even_critical_radialExponent"
#check @LinIsing.ISO.even_critical_radialExponent
#print axioms LinIsing.ISO.even_critical_radialExponent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.even_critical_radialExponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.eventual_chart_separation"
#check @LinIsing.ISO.eventual_chart_separation
#print axioms LinIsing.ISO.eventual_chart_separation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.eventual_chart_separation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.every_angle_interval_hits"
#check @LinIsing.ISO.every_angle_interval_hits
#print axioms LinIsing.ISO.every_angle_interval_hits
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.every_angle_interval_hits"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.every_collision_center"
#check @LinIsing.ISO.every_collision_center
#print axioms LinIsing.ISO.every_collision_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.every_collision_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exact_collision_homotopy_germ"
#check @LinIsing.ISO.exact_collision_homotopy_germ
#print axioms LinIsing.ISO.exact_collision_homotopy_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exact_collision_homotopy_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exists_least_of_hit"
#check @LinIsing.ISO.exists_least_of_hit
#print axioms LinIsing.ISO.exists_least_of_hit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exists_least_of_hit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exponential_real_initial"
#check @LinIsing.ISO.exponential_real_initial
#print axioms LinIsing.ISO.exponential_real_initial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exponential_real_initial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.extended_tail_site_continuous"
#check @LinIsing.ISO.extended_tail_site_continuous
#print axioms LinIsing.ISO.extended_tail_site_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.extended_tail_site_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.extension_neighborhood"
#check @LinIsing.ISO.extension_neighborhood
#print axioms LinIsing.ISO.extension_neighborhood
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.extension_neighborhood"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exterior_beta_sheet_of_continuation"
#check @LinIsing.ISO.exterior_beta_sheet_of_continuation
#print axioms LinIsing.ISO.exterior_beta_sheet_of_continuation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exterior_beta_sheet_of_continuation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exterior_beta_unit_germ"
#check @LinIsing.ISO.exterior_beta_unit_germ
#print axioms LinIsing.ISO.exterior_beta_unit_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exterior_beta_unit_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exterior_phase_inequality"
#check @LinIsing.ISO.exterior_phase_inequality
#print axioms LinIsing.ISO.exterior_phase_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exterior_phase_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.exterior_spectral_gt_one"
#check @LinIsing.ISO.exterior_spectral_gt_one
#print axioms LinIsing.ISO.exterior_spectral_gt_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.exterior_spectral_gt_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_chart_piece_identity"
#check @LinIsing.ISO.finite_chart_piece_identity
#print axioms LinIsing.ISO.finite_chart_piece_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_chart_piece_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_collision_angles"
#check @LinIsing.ISO.finite_collision_angles
#print axioms LinIsing.ISO.finite_collision_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_collision_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_head_formula"
#check @LinIsing.ISO.finite_head_formula
#print axioms LinIsing.ISO.finite_head_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_head_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_minus_magnetization"
#check @LinIsing.ISO.finite_minus_magnetization
#print axioms LinIsing.ISO.finite_minus_magnetization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_minus_magnetization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_particle_cutoff_germ"
#check @LinIsing.ISO.finite_particle_cutoff_germ
#print axioms LinIsing.ISO.finite_particle_cutoff_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_particle_cutoff_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_particle_ray_formula"
#check @LinIsing.ISO.finite_particle_ray_formula
#print axioms LinIsing.ISO.finite_particle_ray_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_particle_ray_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.finite_sum_norm_bounded"
#check @LinIsing.ISO.finite_sum_norm_bounded
#print axioms LinIsing.ISO.finite_sum_norm_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.finite_sum_norm_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.first_order_is_in_finite_head"
#check @LinIsing.ISO.first_order_is_in_finite_head
#print axioms LinIsing.ISO.first_order_is_in_finite_head
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.first_order_is_in_finite_head"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.first_separant_derivative"
#check @LinIsing.ISO.first_separant_derivative
#print axioms LinIsing.ISO.first_separant_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.first_separant_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.fixed_graph_pair_bound"
#check @LinIsing.ISO.fixed_graph_pair_bound
#print axioms LinIsing.ISO.fixed_graph_pair_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.fixed_graph_pair_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.fixed_phase_character"
#check @LinIsing.ISO.fixed_phase_character
#print axioms LinIsing.ISO.fixed_phase_character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.fixed_phase_character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.fixed_regular_constrained_graph"
#check @LinIsing.ISO.fixed_regular_constrained_graph
#print axioms LinIsing.ISO.fixed_regular_constrained_graph
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.fixed_regular_constrained_graph"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.fixed_site_disk_from_gap"
#check @LinIsing.ISO.fixed_site_disk_from_gap
#print axioms LinIsing.ISO.fixed_site_disk_from_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.fixed_site_disk_from_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.fullEnergy_analytic"
#check @LinIsing.ISO.fullEnergy_analytic
#print axioms LinIsing.ISO.fullEnergy_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.fullEnergy_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.full_energy_conj"
#check @LinIsing.ISO.full_energy_conj
#print axioms LinIsing.ISO.full_energy_conj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.full_energy_conj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.full_energy_reflection"
#check @LinIsing.ISO.full_energy_reflection
#print axioms LinIsing.ISO.full_energy_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.full_energy_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.full_jet_at_one_head_index"
#check @LinIsing.ISO.full_jet_at_one_head_index
#print axioms LinIsing.ISO.full_jet_at_one_head_index
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.full_jet_at_one_head_index"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.gaussian_cube"
#check @LinIsing.ISO.gaussian_cube
#print axioms LinIsing.ISO.gaussian_cube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.gaussian_cube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.gaussian_window"
#check @LinIsing.ISO.gaussian_window
#print axioms LinIsing.ISO.gaussian_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.gaussian_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.geometric_integral_compact"
#check @LinIsing.ISO.geometric_integral_compact
#print axioms LinIsing.ISO.geometric_integral_compact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.geometric_integral_compact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graphCubature_snoc"
#check @LinIsing.ISO.graphCubature_snoc
#print axioms LinIsing.ISO.graphCubature_snoc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graphCubature_snoc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graphDerivativeMatrix_eq"
#check @LinIsing.ISO.graphDerivativeMatrix_eq
#print axioms LinIsing.ISO.graphDerivativeMatrix_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graphDerivativeMatrix_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graphEnergyAngle_continuousAt"
#check @LinIsing.ISO.graphEnergyAngle_continuousAt
#print axioms LinIsing.ISO.graphEnergyAngle_continuousAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graphEnergyAngle_continuousAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_agrees_off_walls"
#check @LinIsing.ISO.graph_agrees_off_walls
#print axioms LinIsing.ISO.graph_agrees_off_walls
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_agrees_off_walls"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_endpoint_inside"
#check @LinIsing.ISO.graph_endpoint_inside
#print axioms LinIsing.ISO.graph_endpoint_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_endpoint_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_factor_norm"
#check @LinIsing.ISO.graph_factor_norm
#print axioms LinIsing.ISO.graph_factor_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_factor_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_gaussian_integral"
#check @LinIsing.ISO.graph_gaussian_integral
#print axioms LinIsing.ISO.graph_gaussian_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_gaussian_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_jacobian"
#check @LinIsing.ISO.graph_jacobian
#print axioms LinIsing.ISO.graph_jacobian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_jacobian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_pair_nonvanishing_near"
#check @LinIsing.ISO.graph_pair_nonvanishing_near
#print axioms LinIsing.ISO.graph_pair_nonvanishing_near
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_pair_nonvanishing_near"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.graph_tube_transfer_bounds"
#check @LinIsing.ISO.graph_tube_transfer_bounds
#print axioms LinIsing.ISO.graph_tube_transfer_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.graph_tube_transfer_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.grid_hits_avoiding_finite"
#check @LinIsing.ISO.grid_hits_avoiding_finite
#print axioms LinIsing.ISO.grid_hits_avoiding_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.grid_hits_avoiding_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.grid_temperature_growth"
#check @LinIsing.ISO.grid_temperature_growth
#print axioms LinIsing.ISO.grid_temperature_growth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.grid_temperature_growth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.head_index_of_order"
#check @LinIsing.ISO.head_index_of_order
#print axioms LinIsing.ISO.head_index_of_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.head_index_of_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.highBeta_real_physical"
#check @LinIsing.ISO.highBeta_real_physical
#print axioms LinIsing.ISO.highBeta_real_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.highBeta_real_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.high_beta_unit"
#check @LinIsing.ISO.high_beta_unit
#print axioms LinIsing.ISO.high_beta_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.high_beta_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.high_near_origin_split"
#check @LinIsing.ISO.high_near_origin_split
#print axioms LinIsing.ISO.high_near_origin_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.high_near_origin_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.high_reduced_continuous_origin"
#check @LinIsing.ISO.high_reduced_continuous_origin
#print axioms LinIsing.ISO.high_reduced_continuous_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.high_reduced_continuous_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.high_root_factor_analytic"
#check @LinIsing.ISO.high_root_factor_analytic
#print axioms LinIsing.ISO.high_root_factor_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.high_root_factor_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.higher_orders_integrable_exponent"
#check @LinIsing.ISO.higher_orders_integrable_exponent
#print axioms LinIsing.ISO.higher_orders_integrable_exponent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.higher_orders_integrable_exponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.higher_particle_actual_jet_uniform"
#check @LinIsing.ISO.higher_particle_actual_jet_uniform
#print axioms LinIsing.ISO.higher_particle_actual_jet_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.higher_particle_actual_jet_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.highest_energy_pole"
#check @LinIsing.ISO.highest_energy_pole
#print axioms LinIsing.ISO.highest_energy_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.highest_energy_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.highest_jet_argument"
#check @LinIsing.ISO.highest_jet_argument
#print axioms LinIsing.ISO.highest_jet_argument
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.highest_jet_argument"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.holomorphic_jet_of_real_axis"
#check @LinIsing.ISO.holomorphic_jet_of_real_axis
#print axioms LinIsing.ISO.holomorphic_jet_of_real_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.holomorphic_jet_of_real_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.holomorphic_volume_closed"
#check @LinIsing.ISO.holomorphic_volume_closed
#print axioms LinIsing.ISO.holomorphic_volume_closed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.holomorphic_volume_closed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.independent_critical_period_diverges"
#check @LinIsing.ISO.independent_critical_period_diverges
#print axioms LinIsing.ISO.independent_critical_period_diverges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.independent_critical_period_diverges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.independent_polynomial_not_relation"
#check @LinIsing.ISO.independent_polynomial_not_relation
#print axioms LinIsing.ISO.independent_polynomial_not_relation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.independent_polynomial_not_relation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.independent_to_plane_integral"
#check @LinIsing.ISO.independent_to_plane_integral
#print axioms LinIsing.ISO.independent_to_plane_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.independent_to_plane_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.inner_physical_residue"
#check @LinIsing.ISO.inner_physical_residue
#print axioms LinIsing.ISO.inner_physical_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.inner_physical_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.inner_quadratic_factor"
#check @LinIsing.ISO.inner_quadratic_factor
#print axioms LinIsing.ISO.inner_quadratic_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.inner_quadratic_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.insidePhase_at_angle_deriv"
#check @LinIsing.ISO.insidePhase_at_angle_deriv
#print axioms LinIsing.ISO.insidePhase_at_angle_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.insidePhase_at_angle_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.insidePhase_boundary"
#check @LinIsing.ISO.insidePhase_boundary
#print axioms LinIsing.ISO.insidePhase_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.insidePhase_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.insidePhase_eq_actual_upper"
#check @LinIsing.ISO.insidePhase_eq_actual_upper
#print axioms LinIsing.ISO.insidePhase_eq_actual_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.insidePhase_eq_actual_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.inside_damping_vertical_deriv"
#check @LinIsing.ISO.inside_damping_vertical_deriv
#print axioms LinIsing.ISO.inside_damping_vertical_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.inside_damping_vertical_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.integral_interior_chebyshev_zero"
#check @LinIsing.ISO.integral_interior_chebyshev_zero
#print axioms LinIsing.ISO.integral_interior_chebyshev_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.integral_interior_chebyshev_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.interior_phase_inequality"
#check @LinIsing.ISO.interior_phase_inequality
#print axioms LinIsing.ISO.interior_phase_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.interior_phase_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.interior_phase_linear_bound"
#check @LinIsing.ISO.interior_phase_linear_bound
#print axioms LinIsing.ISO.interior_phase_linear_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.interior_phase_linear_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.inverse_energy_chart"
#check @LinIsing.ISO.inverse_energy_chart
#print axioms LinIsing.ISO.inverse_energy_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.inverse_energy_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.iterated_deriv_normal_sum"
#check @LinIsing.ISO.iterated_deriv_normal_sum
#print axioms LinIsing.ISO.iterated_deriv_normal_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.iterated_deriv_normal_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.iterated_weighted_graph_derivative"
#check @LinIsing.ISO.iterated_weighted_graph_derivative
#print axioms LinIsing.ISO.iterated_weighted_graph_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.iterated_weighted_graph_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jetGrowth_congr_germs"
#check @LinIsing.ISO.jetGrowth_congr_germs
#print axioms LinIsing.ISO.jetGrowth_congr_germs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jetGrowth_congr_germs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jetGrowth_congr_path"
#check @LinIsing.ISO.jetGrowth_congr_path
#print axioms LinIsing.ISO.jetGrowth_congr_path
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jetGrowth_congr_path"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jetGrowth_obstructs_extension"
#check @LinIsing.ISO.jetGrowth_obstructs_extension
#print axioms LinIsing.ISO.jetGrowth_obstructs_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jetGrowth_obstructs_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jet_arguments_analytic"
#check @LinIsing.ISO.jet_arguments_analytic
#print axioms LinIsing.ISO.jet_arguments_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jet_arguments_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jet_arguments_hasDeriv"
#check @LinIsing.ISO.jet_arguments_hasDeriv
#print axioms LinIsing.ISO.jet_arguments_hasDeriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jet_arguments_hasDeriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.jet_velocity_eval"
#check @LinIsing.ISO.jet_velocity_eval
#print axioms LinIsing.ISO.jet_velocity_eval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.jet_velocity_eval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_order_at_least_two"
#check @LinIsing.ISO.least_order_at_least_two
#print axioms LinIsing.ISO.least_order_at_least_two
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_order_at_least_two"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_order_unique"
#check @LinIsing.ISO.least_order_unique
#print axioms LinIsing.ISO.least_order_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_order_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_particle_bounds"
#check @LinIsing.ISO.least_particle_bounds
#print axioms LinIsing.ISO.least_particle_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_particle_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_relation_exists"
#check @LinIsing.ISO.least_relation_exists
#print axioms LinIsing.ISO.least_relation_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_relation_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_relation_top_degree"
#check @LinIsing.ISO.least_relation_top_degree
#print axioms LinIsing.ISO.least_relation_top_degree
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_relation_top_degree"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_resonance_all_annuli"
#check @LinIsing.ISO.least_resonance_all_annuli
#print axioms LinIsing.ISO.least_resonance_all_annuli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_resonance_all_annuli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_separant_germ_nonzero"
#check @LinIsing.ISO.least_separant_germ_nonzero
#print axioms LinIsing.ISO.least_separant_germ_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_separant_germ_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.lift_jet_evaluation"
#check @LinIsing.ISO.lift_jet_evaluation
#print axioms LinIsing.ISO.lift_jet_evaluation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.lift_jet_evaluation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.liftedAngle_at_real"
#check @LinIsing.ISO.liftedAngle_at_real
#print axioms LinIsing.ISO.liftedAngle_at_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.liftedAngle_at_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.liftedAngle_first_jet"
#check @LinIsing.ISO.liftedAngle_first_jet
#print axioms LinIsing.ISO.liftedAngle_first_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.liftedAngle_first_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.liftedAngle_second_jet"
#check @LinIsing.ISO.liftedAngle_second_jet
#print axioms LinIsing.ISO.liftedAngle_second_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.liftedAngle_second_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.liftedBulkDensity_analytic"
#check @LinIsing.ISO.liftedBulkDensity_analytic
#print axioms LinIsing.ISO.liftedBulkDensity_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.liftedBulkDensity_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.lifted_bulk_int_periods"
#check @LinIsing.ISO.lifted_bulk_int_periods
#print axioms LinIsing.ISO.lifted_bulk_int_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.lifted_bulk_int_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.local_center_angle_concavity"
#check @LinIsing.ISO.local_center_angle_concavity
#print axioms LinIsing.ISO.local_center_angle_concavity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.local_center_angle_concavity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.local_chart_window_analytic"
#check @LinIsing.ISO.local_chart_window_analytic
#print axioms LinIsing.ISO.local_chart_window_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.local_chart_window_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.local_energy_damping"
#check @LinIsing.ISO.local_energy_damping
#print axioms LinIsing.ISO.local_energy_damping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.local_energy_damping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.local_vertical_cubic"
#check @LinIsing.ISO.local_vertical_cubic
#print axioms LinIsing.ISO.local_vertical_cubic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.local_vertical_cubic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.log_norm_hasDerivAt"
#check @LinIsing.ISO.log_norm_hasDerivAt
#print axioms LinIsing.ISO.log_norm_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.log_norm_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.low_exp_analytic_outside"
#check @LinIsing.ISO.low_exp_analytic_outside
#print axioms LinIsing.ISO.low_exp_analytic_outside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.low_exp_analytic_outside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.lower_poles_integrable_exponent"
#check @LinIsing.ISO.lower_poles_integrable_exponent
#print axioms LinIsing.ISO.lower_poles_integrable_exponent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.lower_poles_integrable_exponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.lower_polynomial_same_ray"
#check @LinIsing.ISO.lower_polynomial_same_ray
#print axioms LinIsing.ISO.lower_polynomial_same_ray
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.lower_polynomial_same_ray"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.minus_bond_reversed"
#check @LinIsing.ISO.minus_bond_reversed
#print axioms LinIsing.ISO.minus_bond_reversed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.minus_bond_reversed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.minus_gibbs_flip"
#check @LinIsing.ISO.minus_gibbs_flip
#print axioms LinIsing.ISO.minus_gibbs_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.minus_gibbs_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.minus_spin_reversed"
#check @LinIsing.ISO.minus_spin_reversed
#print axioms LinIsing.ISO.minus_spin_reversed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.minus_spin_reversed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.multiplier_unit"
#check @LinIsing.ISO.multiplier_unit
#print axioms LinIsing.ISO.multiplier_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.multiplier_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.near_chart_quotient_analytic"
#check @LinIsing.ISO.near_chart_quotient_analytic
#print axioms LinIsing.ISO.near_chart_quotient_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.near_chart_quotient_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.no_grid_endpoint_any_order"
#check @LinIsing.ISO.no_grid_endpoint_any_order
#print axioms LinIsing.ISO.no_grid_endpoint_any_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.no_grid_endpoint_any_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.nonempty_finite_sum_diverges"
#check @LinIsing.ISO.nonempty_finite_sum_diverges
#print axioms LinIsing.ISO.nonempty_finite_sum_diverges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.nonempty_finite_sum_diverges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.norm_diverges_of_rotated_real"
#check @LinIsing.ISO.norm_diverges_of_rotated_real
#print axioms LinIsing.ISO.norm_diverges_of_rotated_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.norm_diverges_of_rotated_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalization_inverse_at_zero"
#check @LinIsing.ISO.normalization_inverse_at_zero
#print axioms LinIsing.ISO.normalization_inverse_at_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalization_inverse_at_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalized_fourth_roots"
#check @LinIsing.ISO.normalized_fourth_roots
#print axioms LinIsing.ISO.normalized_fourth_roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalized_fourth_roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalized_no_germ_relation"
#check @LinIsing.ISO.normalized_no_germ_relation
#print axioms LinIsing.ISO.normalized_no_germ_relation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalized_no_germ_relation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalized_reduced_formula"
#check @LinIsing.ISO.normalized_reduced_formula
#print axioms LinIsing.ISO.normalized_reduced_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalized_reduced_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalized_series_analytic_zero"
#check @LinIsing.ISO.normalized_series_analytic_zero
#print axioms LinIsing.ISO.normalized_series_analytic_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalized_series_analytic_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.normalized_statistical_identity"
#check @LinIsing.ISO.normalized_statistical_identity
#print axioms LinIsing.ISO.normalized_statistical_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.normalized_statistical_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.observable_multiplier_eq"
#check @LinIsing.ISO.observable_multiplier_eq
#print axioms LinIsing.ISO.observable_multiplier_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.observable_multiplier_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.odd_annulus_value"
#check @LinIsing.ISO.odd_annulus_value
#print axioms LinIsing.ISO.odd_annulus_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.odd_annulus_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.odd_critical_radialExponent"
#check @LinIsing.ISO.odd_critical_radialExponent
#print axioms LinIsing.ISO.odd_critical_radialExponent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.odd_critical_radialExponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.off_axes_energy_data"
#check @LinIsing.ISO.off_axes_energy_data
#print axioms LinIsing.ISO.off_axes_energy_data
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.off_axes_energy_data"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.off_axes_ne_zero"
#check @LinIsing.ISO.off_axes_ne_zero
#print axioms LinIsing.ISO.off_axes_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.off_axes_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.off_axes_near_unit"
#check @LinIsing.ISO.off_axes_near_unit
#print axioms LinIsing.ISO.off_axes_near_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.off_axes_near_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.onGrid_exp_iff"
#check @LinIsing.ISO.onGrid_exp_iff
#print axioms LinIsing.ISO.onGrid_exp_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.onGrid_exp_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.on_translated_piece"
#check @LinIsing.ISO.on_translated_piece
#print axioms LinIsing.ISO.on_translated_piece
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.on_translated_piece"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.oneBody_at_interior_angle"
#check @LinIsing.ISO.oneBody_at_interior_angle
#print axioms LinIsing.ISO.oneBody_at_interior_angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.oneBody_at_interior_angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.oneBody_exp_neg"
#check @LinIsing.ISO.oneBody_exp_neg
#print axioms LinIsing.ISO.oneBody_exp_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.oneBody_exp_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.one_particle_exact"
#check @LinIsing.ISO.one_particle_exact
#print axioms LinIsing.ISO.one_particle_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.one_particle_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.opposite_shared_faces_cancel"
#check @LinIsing.ISO.opposite_shared_faces_cancel
#print axioms LinIsing.ISO.opposite_shared_faces_cancel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.opposite_shared_faces_cancel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.order_without_collision_extension"
#check @LinIsing.ISO.order_without_collision_extension
#print axioms LinIsing.ISO.order_without_collision_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.order_without_collision_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ordered_minus_connected_sum"
#check @LinIsing.ISO.ordered_minus_connected_sum
#print axioms LinIsing.ISO.ordered_minus_connected_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ordered_minus_connected_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ordered_physical_tail_sum"
#check @LinIsing.ISO.ordered_physical_tail_sum
#print axioms LinIsing.ISO.ordered_physical_tail_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ordered_physical_tail_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ordered_site_identity"
#check @LinIsing.ISO.ordered_site_identity
#print axioms LinIsing.ISO.ordered_site_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ordered_site_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.originalGraphJacobian_ae_bound"
#check @LinIsing.ISO.originalGraphJacobian_ae_bound
#print axioms LinIsing.ISO.originalGraphJacobian_ae_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.originalGraphJacobian_ae_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.originalGraphJacobian_measurable"
#check @LinIsing.ISO.originalGraphJacobian_measurable
#print axioms LinIsing.ISO.originalGraphJacobian_measurable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.originalGraphJacobian_measurable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.original_coordinate_ray_limit"
#check @LinIsing.ISO.original_coordinate_ray_limit
#print axioms LinIsing.ISO.original_coordinate_ray_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.original_coordinate_ray_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.original_physical_coordinate"
#check @LinIsing.ISO.original_physical_coordinate
#print axioms LinIsing.ISO.original_physical_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.original_physical_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.original_section_stokes"
#check @LinIsing.ISO.original_section_stokes
#print axioms LinIsing.ISO.original_section_stokes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.original_section_stokes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.original_spatial_integrable"
#check @LinIsing.ISO.original_spatial_integrable
#print axioms LinIsing.ISO.original_spatial_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.original_spatial_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.other_particle_bound"
#check @LinIsing.ISO.other_particle_bound
#print axioms LinIsing.ISO.other_particle_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.other_particle_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.outer_pair_inner_circle"
#check @LinIsing.ISO.outer_pair_inner_circle
#print axioms LinIsing.ISO.outer_pair_inner_circle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.outer_pair_inner_circle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.parityCharacter_value"
#check @LinIsing.ISO.parityCharacter_value
#print axioms LinIsing.ISO.parityCharacter_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.parityCharacter_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.particle_majorant_summable"
#check @LinIsing.ISO.particle_majorant_summable
#print axioms LinIsing.ISO.particle_majorant_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.particle_majorant_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.particle_one_quotient"
#check @LinIsing.ISO.particle_one_quotient
#print axioms LinIsing.ISO.particle_one_quotient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.particle_one_quotient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.particle_reflection"
#check @LinIsing.ISO.particle_reflection
#print axioms LinIsing.ISO.particle_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.particle_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.partition_of_graph_integrals"
#check @LinIsing.ISO.partition_of_graph_integrals
#print axioms LinIsing.ISO.partition_of_graph_integrals
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.partition_of_graph_integrals"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.periodic_graph_in_section"
#check @LinIsing.ISO.periodic_graph_in_section
#print axioms LinIsing.ISO.periodic_graph_in_section
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.periodic_graph_in_section"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.perturbed_site_weight"
#check @LinIsing.ISO.perturbed_site_weight
#print axioms LinIsing.ISO.perturbed_site_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.perturbed_site_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phaseCurvature_neg"
#check @LinIsing.ISO.phaseCurvature_neg
#print axioms LinIsing.ISO.phaseCurvature_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phaseCurvature_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phaseExponential_collision"
#check @LinIsing.ISO.phaseExponential_collision
#print axioms LinIsing.ISO.phaseExponential_collision
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phaseExponential_collision"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phaseSlope_hasDerivAt"
#check @LinIsing.ISO.phaseSlope_hasDerivAt
#print axioms LinIsing.ISO.phaseSlope_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phaseSlope_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phase_damping_imaginary_formula"
#check @LinIsing.ISO.phase_damping_imaginary_formula
#print axioms LinIsing.ISO.phase_damping_imaginary_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phase_damping_imaginary_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phase_graph_pointwise"
#check @LinIsing.ISO.phase_graph_pointwise
#print axioms LinIsing.ISO.phase_graph_pointwise
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phase_graph_pointwise"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phase_hasDerivAt"
#check @LinIsing.ISO.phase_hasDerivAt
#print axioms LinIsing.ISO.phase_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phase_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physicalDamping_continuousAt"
#check @LinIsing.ISO.physicalDamping_continuousAt
#print axioms LinIsing.ISO.physicalDamping_continuousAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physicalDamping_continuousAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physicalDamping_pos"
#check @LinIsing.ISO.physicalDamping_pos
#print axioms LinIsing.ISO.physicalDamping_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physicalDamping_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physicalPlaneMeasure_haar"
#check @LinIsing.ISO.physicalPlaneMeasure_haar
#print axioms LinIsing.ISO.physicalPlaneMeasure_haar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physicalPlaneMeasure_haar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_angular_reciprocals"
#check @LinIsing.ISO.physical_angular_reciprocals
#print axioms LinIsing.ISO.physical_angular_reciprocals
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_angular_reciprocals"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_beta_exponentials"
#check @LinIsing.ISO.physical_beta_exponentials
#print axioms LinIsing.ISO.physical_beta_exponentials
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_beta_exponentials"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_center_energyPartial"
#check @LinIsing.ISO.physical_center_energyPartial
#print axioms LinIsing.ISO.physical_center_energyPartial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_center_energyPartial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_center_phase"
#check @LinIsing.ISO.physical_center_phase
#print axioms LinIsing.ISO.physical_center_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_center_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_chart_denominator_gap"
#check @LinIsing.ISO.physical_chart_denominator_gap
#print axioms LinIsing.ISO.physical_chart_denominator_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_chart_denominator_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_chart_density_germ"
#check @LinIsing.ISO.physical_chart_density_germ
#print axioms LinIsing.ISO.physical_chart_density_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_chart_density_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_collision_chart_jacobian"
#check @LinIsing.ISO.physical_collision_chart_jacobian
#print axioms LinIsing.ISO.physical_collision_chart_jacobian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_collision_chart_jacobian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_complete_top_cutoff"
#check @LinIsing.ISO.physical_complete_top_cutoff
#print axioms LinIsing.ISO.physical_complete_top_cutoff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_complete_top_cutoff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_constrained_damping"
#check @LinIsing.ISO.physical_constrained_damping
#print axioms LinIsing.ISO.physical_constrained_damping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_constrained_damping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_constrained_graph_factors"
#check @LinIsing.ISO.physical_constrained_graph_factors
#print axioms LinIsing.ISO.physical_constrained_graph_factors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_constrained_graph_factors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_constrained_graph_integral"
#check @LinIsing.ISO.physical_constrained_graph_integral
#print axioms LinIsing.ISO.physical_constrained_graph_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_constrained_graph_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_constrained_homotopy_analytic"
#check @LinIsing.ISO.physical_constrained_homotopy_analytic
#print axioms LinIsing.ISO.physical_constrained_homotopy_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_constrained_homotopy_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_contour_gaps"
#check @LinIsing.ISO.physical_contour_gaps
#print axioms LinIsing.ISO.physical_contour_gaps
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_contour_gaps"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_cosine_site_input"
#check @LinIsing.ISO.physical_cosine_site_input
#print axioms LinIsing.ISO.physical_cosine_site_input
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_cosine_site_input"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_cutoff_complement"
#check @LinIsing.ISO.physical_cutoff_complement
#print axioms LinIsing.ISO.physical_cutoff_complement
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_cutoff_complement"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_det_row_bound"
#check @LinIsing.ISO.physical_det_row_bound
#print axioms LinIsing.ISO.physical_det_row_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_det_row_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_determinant_identity"
#check @LinIsing.ISO.physical_determinant_identity
#print axioms LinIsing.ISO.physical_determinant_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_determinant_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_diskRoot_tendsto_endpoint"
#check @LinIsing.ISO.physical_diskRoot_tendsto_endpoint
#print axioms LinIsing.ISO.physical_diskRoot_tendsto_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_diskRoot_tendsto_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_domains"
#check @LinIsing.ISO.physical_domains
#print axioms LinIsing.ISO.physical_domains
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_domains"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_double_residues"
#check @LinIsing.ISO.physical_double_residues
#print axioms LinIsing.ISO.physical_double_residues
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_double_residues"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_energyPartial_ray_rate"
#check @LinIsing.ISO.physical_energyPartial_ray_rate
#print axioms LinIsing.ISO.physical_energyPartial_ray_rate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_energyPartial_ray_rate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_field_boundary"
#check @LinIsing.ISO.physical_field_boundary
#print axioms LinIsing.ISO.physical_field_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_field_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_field_dt"
#check @LinIsing.ISO.physical_field_dt
#print axioms LinIsing.ISO.physical_field_dt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_field_dt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_field_identification"
#check @LinIsing.ISO.physical_field_identification
#print axioms LinIsing.ISO.physical_field_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_field_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_first_resonance"
#check @LinIsing.ISO.physical_first_resonance
#print axioms LinIsing.ISO.physical_first_resonance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_first_resonance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_fixed_graph_germ"
#check @LinIsing.ISO.physical_fixed_graph_germ
#print axioms LinIsing.ISO.physical_fixed_graph_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_fixed_graph_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_fixed_graph_upper_tube"
#check @LinIsing.ISO.physical_fixed_graph_upper_tube
#print axioms LinIsing.ISO.physical_fixed_graph_upper_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_fixed_graph_upper_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_fourier_site_input"
#check @LinIsing.ISO.physical_fourier_site_input
#print axioms LinIsing.ISO.physical_fourier_site_input
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_fourier_site_input"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_gamma_root"
#check @LinIsing.ISO.physical_gamma_root
#print axioms LinIsing.ISO.physical_gamma_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_gamma_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_graph_line_integral"
#check @LinIsing.ISO.physical_graph_line_integral
#print axioms LinIsing.ISO.physical_graph_line_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_graph_line_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_head_analytic"
#check @LinIsing.ISO.physical_head_analytic
#print axioms LinIsing.ISO.physical_head_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_head_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_head_tail_split"
#check @LinIsing.ISO.physical_head_tail_split
#print axioms LinIsing.ISO.physical_head_tail_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_head_tail_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_highest_pole"
#check @LinIsing.ISO.physical_highest_pole
#print axioms LinIsing.ISO.physical_highest_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_highest_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_initial_section_ae"
#check @LinIsing.ISO.physical_initial_section_ae
#print axioms LinIsing.ISO.physical_initial_section_ae
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_initial_section_ae"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_jet_head_tail_split"
#check @LinIsing.ISO.physical_jet_head_tail_split
#print axioms LinIsing.ISO.physical_jet_head_tail_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_jet_head_tail_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_local_chart_jets"
#check @LinIsing.ISO.physical_local_chart_jets
#print axioms LinIsing.ISO.physical_local_chart_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_local_chart_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_main"
#check @LinIsing.ISO.physical_main
#print axioms LinIsing.ISO.physical_main
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_main"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_no_germ_relation"
#check @LinIsing.ISO.physical_no_germ_relation
#print axioms LinIsing.ISO.physical_no_germ_relation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_no_germ_relation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_observable_jet"
#check @LinIsing.ISO.physical_observable_jet
#print axioms LinIsing.ISO.physical_observable_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_observable_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_observable_resonance"
#check @LinIsing.ISO.physical_observable_resonance
#print axioms LinIsing.ISO.physical_observable_resonance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_observable_resonance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_observable_traces"
#check @LinIsing.ISO.physical_observable_traces
#print axioms LinIsing.ISO.physical_observable_traces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_observable_traces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_order_site_absolute"
#check @LinIsing.ISO.physical_order_site_absolute
#print axioms LinIsing.ISO.physical_order_site_absolute
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_order_site_absolute"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_pair_bound"
#check @LinIsing.ISO.physical_pair_bound
#print axioms LinIsing.ISO.physical_pair_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_pair_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_pair_eq_H"
#check @LinIsing.ISO.physical_pair_eq_H
#print axioms LinIsing.ISO.physical_pair_eq_H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_pair_eq_H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_particle_conj"
#check @LinIsing.ISO.physical_particle_conj
#print axioms LinIsing.ISO.physical_particle_conj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_particle_conj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_particle_of_site_summable"
#check @LinIsing.ISO.physical_particle_of_site_summable
#print axioms LinIsing.ISO.physical_particle_of_site_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_particle_of_site_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_particle_slit_analytic"
#check @LinIsing.ISO.physical_particle_slit_analytic
#print axioms LinIsing.ISO.physical_particle_slit_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_particle_slit_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_phase_estimate"
#check @LinIsing.ISO.physical_phase_estimate
#print axioms LinIsing.ISO.physical_phase_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_phase_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_phase_order_positive"
#check @LinIsing.ISO.physical_phase_order_positive
#print axioms LinIsing.ISO.physical_phase_order_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_phase_order_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_polar_formula"
#check @LinIsing.ISO.physical_polar_formula
#print axioms LinIsing.ISO.physical_polar_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_polar_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_polynomial_trace"
#check @LinIsing.ISO.physical_polynomial_trace
#print axioms LinIsing.ISO.physical_polynomial_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_polynomial_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_prefactor_unit"
#check @LinIsing.ISO.physical_prefactor_unit
#print axioms LinIsing.ISO.physical_prefactor_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_prefactor_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_prolongation_collar"
#check @LinIsing.ISO.physical_prolongation_collar
#print axioms LinIsing.ISO.physical_prolongation_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_prolongation_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_pullback_closed"
#check @LinIsing.ISO.physical_pullback_closed
#print axioms LinIsing.ISO.physical_pullback_closed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_pullback_closed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_real_section_density"
#check @LinIsing.ISO.physical_real_section_density
#print axioms LinIsing.ISO.physical_real_section_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_real_section_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_reduced_analytic_off_zero"
#check @LinIsing.ISO.physical_reduced_analytic_off_zero
#print axioms LinIsing.ISO.physical_reduced_analytic_off_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_reduced_analytic_off_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_reduced_boundary"
#check @LinIsing.ISO.physical_reduced_boundary
#print axioms LinIsing.ISO.physical_reduced_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_reduced_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_reduced_dt"
#check @LinIsing.ISO.physical_reduced_dt
#print axioms LinIsing.ISO.physical_reduced_dt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_reduced_dt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_reduced_identification"
#check @LinIsing.ISO.physical_reduced_identification
#print axioms LinIsing.ISO.physical_reduced_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_reduced_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_regular_energy_traces"
#check @LinIsing.ISO.physical_regular_energy_traces
#print axioms LinIsing.ISO.physical_regular_energy_traces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_regular_energy_traces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_regular_graph_integral"
#check @LinIsing.ISO.physical_regular_graph_integral
#print axioms LinIsing.ISO.physical_regular_graph_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_regular_graph_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_regular_section_tube"
#check @LinIsing.ISO.physical_regular_section_tube
#print axioms LinIsing.ISO.physical_regular_section_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_regular_section_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_root_joint_analytic"
#check @LinIsing.ISO.physical_root_joint_analytic
#print axioms LinIsing.ISO.physical_root_joint_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_root_joint_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_separant"
#check @LinIsing.ISO.physical_separant
#print axioms LinIsing.ISO.physical_separant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_separant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_series_dt"
#check @LinIsing.ISO.physical_series_dt
#print axioms LinIsing.ISO.physical_series_dt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_series_dt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_series_germ"
#check @LinIsing.ISO.physical_series_germ
#print axioms LinIsing.ISO.physical_series_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_series_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_signed_jet_norm"
#check @LinIsing.ISO.physical_signed_jet_norm
#print axioms LinIsing.ISO.physical_signed_jet_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_signed_jet_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_analytic"
#check @LinIsing.ISO.physical_site_analytic
#print axioms LinIsing.ISO.physical_site_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_derivative_bound"
#check @LinIsing.ISO.physical_site_derivative_bound
#print axioms LinIsing.ISO.physical_site_derivative_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_derivative_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_disk_bound"
#check @LinIsing.ISO.physical_site_disk_bound
#print axioms LinIsing.ISO.physical_site_disk_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_disk_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_disk_density"
#check @LinIsing.ISO.physical_site_disk_density
#print axioms LinIsing.ISO.physical_site_disk_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_disk_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_disk_germs"
#check @LinIsing.ISO.physical_site_disk_germs
#print axioms LinIsing.ISO.physical_site_disk_germs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_disk_germs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_interchange"
#check @LinIsing.ISO.physical_site_interchange
#print axioms LinIsing.ISO.physical_site_interchange
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_interchange"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_max_bound"
#check @LinIsing.ISO.physical_site_max_bound
#print axioms LinIsing.ISO.physical_site_max_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_max_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_real_interchange"
#check @LinIsing.ISO.physical_site_real_interchange
#print axioms LinIsing.ISO.physical_site_real_interchange
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_real_interchange"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_sum_first_coordinate"
#check @LinIsing.ISO.physical_site_sum_first_coordinate
#print axioms LinIsing.ISO.physical_site_sum_first_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_sum_first_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_sum_second_coordinate"
#check @LinIsing.ISO.physical_site_sum_second_coordinate
#print axioms LinIsing.ISO.physical_site_sum_second_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_sum_second_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_tail"
#check @LinIsing.ISO.physical_site_tail
#print axioms LinIsing.ISO.physical_site_tail
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_tail"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_upperJet_continuous"
#check @LinIsing.ISO.physical_site_upperJet_continuous
#print axioms LinIsing.ISO.physical_site_upperJet_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_upperJet_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_tail_same_ray"
#check @LinIsing.ISO.physical_tail_same_ray
#print axioms LinIsing.ISO.physical_tail_same_ray
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_tail_same_ray"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_top_annulus_diverges"
#check @LinIsing.ISO.physical_top_annulus_diverges
#print axioms LinIsing.ISO.physical_top_annulus_diverges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_top_annulus_diverges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_top_pole_limit"
#check @LinIsing.ISO.physical_top_pole_limit
#print axioms LinIsing.ISO.physical_top_pole_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_top_pole_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_top_pole_radial_rates"
#check @LinIsing.ISO.physical_top_pole_radial_rates
#print axioms LinIsing.ISO.physical_top_pole_radial_rates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_top_pole_radial_rates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_top_pole_rates"
#check @LinIsing.ISO.physical_top_pole_rates
#print axioms LinIsing.ISO.physical_top_pole_rates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_top_pole_rates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_total_angle_integral"
#check @LinIsing.ISO.physical_total_angle_integral
#print axioms LinIsing.ISO.physical_total_angle_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_total_angle_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_transcendence_over_rational_functions"
#check @LinIsing.ISO.physical_transcendence_over_rational_functions
#print axioms LinIsing.ISO.physical_transcendence_over_rational_functions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_transcendence_over_rational_functions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_unit_root_arg"
#check @LinIsing.ISO.physical_unit_root_arg
#print axioms LinIsing.ISO.physical_unit_root_arg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_unit_root_arg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_upper_graph_analytic"
#check @LinIsing.ISO.physical_upper_graph_analytic
#print axioms LinIsing.ISO.physical_upper_graph_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_upper_graph_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_vandermonde_on_plane"
#check @LinIsing.ISO.physical_vandermonde_on_plane
#print axioms LinIsing.ISO.physical_vandermonde_on_plane
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_vandermonde_on_plane"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.planeVandermonde_nonneg"
#check @LinIsing.ISO.planeVandermonde_nonneg
#print axioms LinIsing.ISO.planeVandermonde_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.planeVandermonde_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.planeVandermonde_smul"
#check @LinIsing.ISO.planeVandermonde_smul
#print axioms LinIsing.ISO.planeVandermonde_smul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.planeVandermonde_smul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polar_vandermonde_integral"
#check @LinIsing.ISO.polar_vandermonde_integral
#print axioms LinIsing.ISO.polar_vandermonde_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polar_vandermonde_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.poleNumerator_analytic"
#check @LinIsing.ISO.poleNumerator_analytic
#print axioms LinIsing.ISO.poleNumerator_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.poleNumerator_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.poleNumerator_split"
#check @LinIsing.ISO.poleNumerator_split
#print axioms LinIsing.ISO.poleNumerator_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.poleNumerator_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.pole_in_double_disk_area"
#check @LinIsing.ISO.pole_in_double_disk_area
#print axioms LinIsing.ISO.pole_in_double_disk_area
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.pole_in_double_disk_area"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polynomial_curve_analytic"
#check @LinIsing.ISO.polynomial_curve_analytic
#print axioms LinIsing.ISO.polynomial_curve_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polynomial_curve_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polynomial_curve_derivative"
#check @LinIsing.ISO.polynomial_curve_derivative
#print axioms LinIsing.ISO.polynomial_curve_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polynomial_curve_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polynomial_evaluation_limit"
#check @LinIsing.ISO.polynomial_evaluation_limit
#print axioms LinIsing.ISO.polynomial_evaluation_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polynomial_evaluation_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polynomial_of_rational_germ"
#check @LinIsing.ISO.polynomial_of_rational_germ
#print axioms LinIsing.ISO.polynomial_of_rational_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polynomial_of_rational_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.polynomial_ray_bound"
#check @LinIsing.ISO.polynomial_ray_bound
#print axioms LinIsing.ISO.polynomial_ray_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.polynomial_ray_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.positive_collision_section_germ"
#check @LinIsing.ISO.positive_collision_section_germ
#print axioms LinIsing.ISO.positive_collision_section_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.positive_collision_section_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.positive_degree_partial"
#check @LinIsing.ISO.positive_degree_partial
#print axioms LinIsing.ISO.positive_degree_partial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.positive_degree_partial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.positive_region_geometry"
#check @LinIsing.ISO.positive_region_geometry
#print axioms LinIsing.ISO.positive_region_geometry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.positive_region_geometry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.positive_section_graph_analytic"
#check @LinIsing.ISO.positive_section_graph_analytic
#print axioms LinIsing.ISO.positive_section_graph_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.positive_section_graph_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.product_graph_stokes"
#check @LinIsing.ISO.product_graph_stokes
#print axioms LinIsing.ISO.product_graph_stokes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.product_graph_stokes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profileHomotopy_axis_period"
#check @LinIsing.ISO.profileHomotopy_axis_period
#print axioms LinIsing.ISO.profileHomotopy_axis_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profileHomotopy_axis_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profileHomotopy_distance"
#check @LinIsing.ISO.profileHomotopy_distance
#print axioms LinIsing.ISO.profileHomotopy_distance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profileHomotopy_distance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profileHomotopy_fderiv"
#check @LinIsing.ISO.profileHomotopy_fderiv
#print axioms LinIsing.ISO.profileHomotopy_fderiv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profileHomotopy_fderiv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profileHomotopy_physical"
#check @LinIsing.ISO.profileHomotopy_physical
#print axioms LinIsing.ISO.profileHomotopy_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profileHomotopy_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profileHomotopy_smooth"
#check @LinIsing.ISO.profileHomotopy_smooth
#print axioms LinIsing.ISO.profileHomotopy_smooth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profileHomotopy_smooth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profile_endpoint_rigid"
#check @LinIsing.ISO.profile_endpoint_rigid
#print axioms LinIsing.ISO.profile_endpoint_rigid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profile_endpoint_rigid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.profiles_agree_off_walls"
#check @LinIsing.ISO.profiles_agree_off_walls
#print axioms LinIsing.ISO.profiles_agree_off_walls
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.profiles_agree_off_walls"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rational_germ_iff_cleared"
#check @LinIsing.ISO.rational_germ_iff_cleared
#print axioms LinIsing.ISO.rational_germ_iff_cleared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rational_germ_iff_cleared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rational_germ_of_polynomial"
#check @LinIsing.ISO.rational_germ_of_polynomial
#print axioms LinIsing.ISO.rational_germ_of_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rational_germ_of_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rational_of_attached_evaluation"
#check @LinIsing.ISO.rational_of_attached_evaluation
#print axioms LinIsing.ISO.rational_of_attached_evaluation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rational_of_attached_evaluation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.raw_pair_squared"
#check @LinIsing.ISO.raw_pair_squared
#print axioms LinIsing.ISO.raw_pair_squared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.raw_pair_squared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.raw_site_integral_eq"
#check @LinIsing.ISO.raw_site_integral_eq
#print axioms LinIsing.ISO.raw_site_integral_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.raw_site_integral_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ray_bound_from_upper_extension"
#check @LinIsing.ISO.ray_bound_from_upper_extension
#print axioms LinIsing.ISO.ray_bound_from_upper_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ray_bound_from_upper_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ray_denominator_ratio"
#check @LinIsing.ISO.ray_denominator_ratio
#print axioms LinIsing.ISO.ray_denominator_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ray_denominator_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ray_relative_error"
#check @LinIsing.ISO.ray_relative_error
#print axioms LinIsing.ISO.ray_relative_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ray_relative_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.ray_taylor_coeff"
#check @LinIsing.ISO.ray_taylor_coeff
#print axioms LinIsing.ISO.ray_taylor_coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.ray_taylor_coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.realTangentEquiv"
#check @LinIsing.ISO.realTangentEquiv
#print axioms LinIsing.ISO.realTangentEquiv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.realTangentEquiv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.real_circle_root"
#check @LinIsing.ISO.real_circle_root
#print axioms LinIsing.ISO.real_circle_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.real_circle_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.real_double_gap"
#check @LinIsing.ISO.real_double_gap
#print axioms LinIsing.ISO.real_double_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.real_double_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.real_double_radius"
#check @LinIsing.ISO.real_double_radius
#print axioms LinIsing.ISO.real_double_radius
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.real_double_radius"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.real_site_expansion_raw"
#check @LinIsing.ISO.real_site_expansion_raw
#print axioms LinIsing.ISO.real_site_expansion_raw
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.real_site_expansion_raw"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.realize_finite_jet"
#check @LinIsing.ISO.realize_finite_jet
#print axioms LinIsing.ISO.realize_finite_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.realize_finite_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_analytic"
#check @LinIsing.ISO.reciprocal_analytic
#print axioms LinIsing.ISO.reciprocal_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_derivative"
#check @LinIsing.ISO.reciprocal_derivative
#print axioms LinIsing.ISO.reciprocal_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_gap_in_disk"
#check @LinIsing.ISO.reciprocal_gap_in_disk
#print axioms LinIsing.ISO.reciprocal_gap_in_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_gap_in_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_involutive"
#check @LinIsing.ISO.reciprocal_involutive
#print axioms LinIsing.ISO.reciprocal_involutive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_involutive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_jet_evaluation"
#check @LinIsing.ISO.reciprocal_jet_evaluation
#print axioms LinIsing.ISO.reciprocal_jet_evaluation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_jet_evaluation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reciprocal_relation_nonzero"
#check @LinIsing.ISO.reciprocal_relation_nonzero
#print axioms LinIsing.ISO.reciprocal_relation_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reciprocal_relation_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reflect_at_lower"
#check @LinIsing.ISO.reflect_at_lower
#print axioms LinIsing.ISO.reflect_at_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reflect_at_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reflect_at_upper"
#check @LinIsing.ISO.reflect_at_upper
#print axioms LinIsing.ISO.reflect_at_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reflect_at_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reflect_continuous_on_axis"
#check @LinIsing.ISO.reflect_continuous_on_axis
#print axioms LinIsing.ISO.reflect_continuous_on_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reflect_continuous_on_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.reflected_constrained_density"
#check @LinIsing.ISO.reflected_constrained_density
#print axioms LinIsing.ISO.reflected_constrained_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.reflected_constrained_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.regularChartRegion_excludes"
#check @LinIsing.ISO.regularChartRegion_excludes
#print axioms LinIsing.ISO.regularChartRegion_excludes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.regularChartRegion_excludes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.regularCutoff_properties"
#check @LinIsing.ISO.regularCutoff_properties
#print axioms LinIsing.ISO.regularCutoff_properties
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.regularCutoff_properties"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.regular_finite_head_disk"
#check @LinIsing.ISO.regular_finite_head_disk
#print axioms LinIsing.ISO.regular_finite_head_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.regular_finite_head_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.regular_partition_on_cube"
#check @LinIsing.ISO.regular_partition_on_cube
#print axioms LinIsing.ISO.regular_partition_on_cube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.regular_partition_on_cube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.relative_transfer_bound"
#check @LinIsing.ISO.relative_transfer_bound
#print axioms LinIsing.ISO.relative_transfer_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.relative_transfer_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.remove_unused_last"
#check @LinIsing.ISO.remove_unused_last
#print axioms LinIsing.ISO.remove_unused_last
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.remove_unused_last"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.repeated_separant_identity"
#check @LinIsing.ISO.repeated_separant_identity
#print axioms LinIsing.ISO.repeated_separant_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.repeated_separant_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.residue_circleMean"
#check @LinIsing.ISO.residue_circleMean
#print axioms LinIsing.ISO.residue_circleMean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.residue_circleMean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.resonant_upperRoot_power"
#check @LinIsing.ISO.resonant_upperRoot_power
#print axioms LinIsing.ISO.resonant_upperRoot_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.resonant_upperRoot_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rotated_top_integral"
#check @LinIsing.ISO.rotated_top_integral
#print axioms LinIsing.ISO.rotated_top_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rotated_top_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rotated_top_pole_lower"
#check @LinIsing.ISO.rotated_top_pole_lower
#print axioms LinIsing.ISO.rotated_top_pole_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rotated_top_pole_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.schwarz_reflect_zero_trace"
#check @LinIsing.ISO.schwarz_reflect_zero_trace
#print axioms LinIsing.ISO.schwarz_reflect_zero_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.schwarz_reflect_zero_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.second_derivative_phase"
#check @LinIsing.ISO.second_derivative_phase
#print axioms LinIsing.ISO.second_derivative_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.second_derivative_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.sectionBulk_axis_period"
#check @LinIsing.ISO.sectionBulk_axis_period
#print axioms LinIsing.ISO.sectionBulk_axis_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.sectionBulk_axis_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.section_bulk_int_periods"
#check @LinIsing.ISO.section_bulk_int_periods
#print axioms LinIsing.ISO.section_bulk_int_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.section_bulk_int_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.selected_energy_analytic"
#check @LinIsing.ISO.selected_energy_analytic
#print axioms LinIsing.ISO.selected_energy_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.selected_energy_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.selected_site_sum"
#check @LinIsing.ISO.selected_site_sum
#print axioms LinIsing.ISO.selected_site_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.selected_site_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.separant_collar_analytic"
#check @LinIsing.ISO.separant_collar_analytic
#print axioms LinIsing.ISO.separant_collar_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.separant_collar_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.series_transcendence_over_rational_functions"
#check @LinIsing.ISO.series_transcendence_over_rational_functions
#print axioms LinIsing.ISO.series_transcendence_over_rational_functions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.series_transcendence_over_rational_functions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.shared_face_tangent"
#check @LinIsing.ISO.shared_face_tangent
#print axioms LinIsing.ISO.shared_face_tangent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.shared_face_tangent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.sheetRoot_at_oscillator"
#check @LinIsing.ISO.sheetRoot_at_oscillator
#print axioms LinIsing.ISO.sheetRoot_at_oscillator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.sheetRoot_at_oscillator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.shell_weight_summable"
#check @LinIsing.ISO.shell_weight_summable
#print axioms LinIsing.ISO.shell_weight_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.shell_weight_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.shifted_homotopy_volume"
#check @LinIsing.ISO.shifted_homotopy_volume
#print axioms LinIsing.ISO.shifted_homotopy_volume
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.shifted_homotopy_volume"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.signed_approach"
#check @LinIsing.ISO.signed_approach
#print axioms LinIsing.ISO.signed_approach
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.signed_approach"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.signed_resonance_growth"
#check @LinIsing.ISO.signed_resonance_growth
#print axioms LinIsing.ISO.signed_resonance_growth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.signed_resonance_growth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.sine_half_difference"
#check @LinIsing.ISO.sine_half_difference
#print axioms LinIsing.ISO.sine_half_difference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.sine_half_difference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.sinh_half_sum"
#check @LinIsing.ISO.sinh_half_sum
#print axioms LinIsing.ISO.sinh_half_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.sinh_half_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteBase_continuous"
#check @LinIsing.ISO.siteBase_continuous
#print axioms LinIsing.ISO.siteBase_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteBase_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteBase_continuous_slit"
#check @LinIsing.ISO.siteBase_continuous_slit
#print axioms LinIsing.ISO.siteBase_continuous_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteBase_continuous_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteCoefficient_as_fourier"
#check @LinIsing.ISO.siteCoefficient_as_fourier
#print axioms LinIsing.ISO.siteCoefficient_as_fourier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteCoefficient_as_fourier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteCoefficient_eq_marginal"
#check @LinIsing.ISO.siteCoefficient_eq_marginal
#print axioms LinIsing.ISO.siteCoefficient_eq_marginal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteCoefficient_eq_marginal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteLiftDensity_analytic"
#check @LinIsing.ISO.siteLiftDensity_analytic
#print axioms LinIsing.ISO.siteLiftDensity_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteLiftDensity_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteLiftDensity_periodic"
#check @LinIsing.ISO.siteLiftDensity_periodic
#print axioms LinIsing.ISO.siteLiftDensity_periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteLiftDensity_periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteOuterDensity_analytic"
#check @LinIsing.ISO.siteOuterDensity_analytic
#print axioms LinIsing.ISO.siteOuterDensity_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteOuterDensity_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.siteOuter_unit"
#check @LinIsing.ISO.siteOuter_unit
#print axioms LinIsing.ISO.siteOuter_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.siteOuter_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_cauchy_envelope"
#check @LinIsing.ISO.site_cauchy_envelope
#print axioms LinIsing.ISO.site_cauchy_envelope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_cauchy_envelope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_centers_full_slope"
#check @LinIsing.ISO.site_centers_full_slope
#print axioms LinIsing.ISO.site_centers_full_slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_centers_full_slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_even_second"
#check @LinIsing.ISO.site_even_second
#print axioms LinIsing.ISO.site_even_second
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_even_second"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_factor_Gaussian"
#check @LinIsing.ISO.site_factor_Gaussian
#print axioms LinIsing.ISO.site_factor_Gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_factor_Gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_fourierCoefficient"
#check @LinIsing.ISO.site_fourierCoefficient
#print axioms LinIsing.ISO.site_fourierCoefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_fourierCoefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_gaussian_with_origin"
#check @LinIsing.ISO.site_gaussian_with_origin
#print axioms LinIsing.ISO.site_gaussian_with_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_gaussian_with_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_graph_physical"
#check @LinIsing.ISO.site_graph_physical
#print axioms LinIsing.ISO.site_graph_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_graph_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_particle_majorant_summable"
#check @LinIsing.ISO.site_particle_majorant_summable
#print axioms LinIsing.ISO.site_particle_majorant_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_particle_majorant_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_shell_card_succ"
#check @LinIsing.ISO.site_shell_card_succ
#print axioms LinIsing.ISO.site_shell_card_succ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_shell_card_succ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.site_shell_radius_factor"
#check @LinIsing.ISO.site_shell_radius_factor
#print axioms LinIsing.ISO.site_shell_radius_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.site_shell_radius_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_bulk_density"
#check @LinIsing.ISO.small_bulk_density
#print axioms LinIsing.ISO.small_bulk_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_bulk_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_full_energy_bound"
#check @LinIsing.ISO.small_full_energy_bound
#print axioms LinIsing.ISO.small_full_energy_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_full_energy_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_oneBody"
#check @LinIsing.ISO.small_oneBody
#print axioms LinIsing.ISO.small_oneBody
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_oneBody"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_pairSquared"
#check @LinIsing.ISO.small_pairSquared
#print axioms LinIsing.ISO.small_pairSquared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_pairSquared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_particle_bound"
#check @LinIsing.ISO.small_particle_bound
#print axioms LinIsing.ISO.small_particle_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_particle_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_physical_root"
#check @LinIsing.ISO.small_physical_root
#print axioms LinIsing.ISO.small_physical_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_physical_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smaller_orders_nonresonant"
#check @LinIsing.ISO.smaller_orders_nonresonant
#print axioms LinIsing.ISO.smaller_orders_nonresonant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smaller_orders_nonresonant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smoothContourProfile_uniform_deriv"
#check @LinIsing.ISO.smoothContourProfile_uniform_deriv
#print axioms LinIsing.ISO.smoothContourProfile_uniform_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smoothContourProfile_uniform_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smoothPeriodicProfile_deriv"
#check @LinIsing.ISO.smoothPeriodicProfile_deriv
#print axioms LinIsing.ISO.smoothPeriodicProfile_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smoothPeriodicProfile_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smoothPeriodicProfile_error"
#check @LinIsing.ISO.smoothPeriodicProfile_error
#print axioms LinIsing.ISO.smoothPeriodicProfile_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smoothPeriodicProfile_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smoothPeriodicProfile_smooth"
#check @LinIsing.ISO.smoothPeriodicProfile_smooth
#print axioms LinIsing.ISO.smoothPeriodicProfile_smooth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smoothPeriodicProfile_smooth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smooth_jacobian_bound"
#check @LinIsing.ISO.smooth_jacobian_bound
#print axioms LinIsing.ISO.smooth_jacobian_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smooth_jacobian_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.smooth_periodic_graph_stokes"
#check @LinIsing.ISO.smooth_periodic_graph_stokes
#print axioms LinIsing.ISO.smooth_periodic_graph_stokes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.smooth_periodic_graph_stokes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.spectator_pair_analytic"
#check @LinIsing.ISO.spectator_pair_analytic
#print axioms LinIsing.ISO.spectator_pair_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.spectator_pair_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.split_independent_evaluation"
#check @LinIsing.ISO.split_independent_evaluation
#print axioms LinIsing.ISO.split_independent_evaluation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.split_independent_evaluation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.stable_transfer_gap"
#check @LinIsing.ISO.stable_transfer_gap
#print axioms LinIsing.ISO.stable_transfer_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.stable_transfer_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.subcritical_profile_integrable"
#check @LinIsing.ISO.subcritical_profile_integrable
#print axioms LinIsing.ISO.subcritical_profile_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.subcritical_profile_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tailEnergy_analytic"
#check @LinIsing.ISO.tailEnergy_analytic
#print axioms LinIsing.ISO.tailEnergy_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tailEnergy_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tail_lattice_majorant_summable"
#check @LinIsing.ISO.tail_lattice_majorant_summable
#print axioms LinIsing.ISO.tail_lattice_majorant_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tail_lattice_majorant_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tangentPhaseSlope_deriv_zero"
#check @LinIsing.ISO.tangentPhaseSlope_deriv_zero
#print axioms LinIsing.ISO.tangentPhaseSlope_deriv_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tangentPhaseSlope_deriv_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tangentPlane_finrank"
#check @LinIsing.ISO.tangentPlane_finrank
#print axioms LinIsing.ISO.tangentPlane_finrank
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tangentPlane_finrank"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tangent_norm_sq_le"
#check @LinIsing.ISO.tangent_norm_sq_le
#print axioms LinIsing.ISO.tangent_norm_sq_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tangent_norm_sq_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.taylor_mixed_uniform"
#check @LinIsing.ISO.taylor_mixed_uniform
#print axioms LinIsing.ISO.taylor_mixed_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.taylor_mixed_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.temperature_chart_upper_limit"
#check @LinIsing.ISO.temperature_chart_upper_limit
#print axioms LinIsing.ISO.temperature_chart_upper_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.temperature_chart_upper_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.temperature_domain_open"
#check @LinIsing.ISO.temperature_domain_open
#print axioms LinIsing.ISO.temperature_domain_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.temperature_domain_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tilted_offset_germ"
#check @LinIsing.ISO.tilted_offset_germ
#print axioms LinIsing.ISO.tilted_offset_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tilted_offset_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.tilted_ray_upper"
#check @LinIsing.ISO.tilted_ray_upper
#print axioms LinIsing.ISO.tilted_ray_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.tilted_ray_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torusMean_annular"
#check @LinIsing.ISO.torusMean_annular
#print axioms LinIsing.ISO.torusMean_annular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torusMean_annular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torusMean_pi_shift"
#check @LinIsing.ISO.torusMean_pi_shift
#print axioms LinIsing.ISO.torusMean_pi_shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torusMean_pi_shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torusMean_snoc"
#check @LinIsing.ISO.torusMean_snoc
#print axioms LinIsing.ISO.torusMean_snoc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torusMean_snoc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torus_physical_residues"
#check @LinIsing.ISO.torus_physical_residues
#print axioms LinIsing.ISO.torus_physical_residues
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torus_physical_residues"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.totalAngleMarginal_continuous"
#check @LinIsing.ISO.totalAngleMarginal_continuous
#print axioms LinIsing.ISO.totalAngleMarginal_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.totalAngleMarginal_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.total_jet_derivative"
#check @LinIsing.ISO.total_jet_derivative
#print axioms LinIsing.ISO.total_jet_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.total_jet_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.trace_norm_annulus"
#check @LinIsing.ISO.trace_norm_annulus
#print axioms LinIsing.ISO.trace_norm_annulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.trace_norm_annulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.trace_zero_on_selected_ray"
#check @LinIsing.ISO.trace_zero_on_selected_ray
#print axioms LinIsing.ISO.trace_zero_on_selected_ray
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.trace_zero_on_selected_ray"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.transfer_log_energy_line"
#check @LinIsing.ISO.transfer_log_energy_line
#print axioms LinIsing.ISO.transfer_log_energy_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.transfer_log_energy_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.translated_pairs_analytic"
#check @LinIsing.ISO.translated_pairs_analytic
#print axioms LinIsing.ISO.translated_pairs_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.translated_pairs_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.true_grid_in_unit_neighborhood"
#check @LinIsing.ISO.true_grid_in_unit_neighborhood
#print axioms LinIsing.ISO.true_grid_in_unit_neighborhood
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.true_grid_in_unit_neighborhood"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.twice_pairCount_add"
#check @LinIsing.ISO.twice_pairCount_add
#print axioms LinIsing.ISO.twice_pairCount_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.twice_pairCount_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.two_sided_geometric"
#check @LinIsing.ISO.two_sided_geometric
#print axioms LinIsing.ISO.two_sided_geometric
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.two_sided_geometric"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.uniform_cutoff_integral_bound"
#check @LinIsing.ISO.uniform_cutoff_integral_bound
#print axioms LinIsing.ISO.uniform_cutoff_integral_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.uniform_cutoff_integral_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.uniform_graph_velocity"
#check @LinIsing.ISO.uniform_graph_velocity
#print axioms LinIsing.ISO.uniform_graph_velocity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.uniform_graph_velocity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.unit_pullback_growth"
#check @LinIsing.ISO.unit_pullback_growth
#print axioms LinIsing.ISO.unit_pullback_growth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.unit_pullback_growth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.unit_trace_chebyshev"
#check @LinIsing.ISO.unit_trace_chebyshev
#print axioms LinIsing.ISO.unit_trace_chebyshev
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.unit_trace_chebyshev"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.unrestricted_collar_trace"
#check @LinIsing.ISO.unrestricted_collar_trace
#print axioms LinIsing.ISO.unrestricted_collar_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.unrestricted_collar_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upperJet_from_germ"
#check @LinIsing.ISO.upperJet_from_germ
#print axioms LinIsing.ISO.upperJet_from_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upperJet_from_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upperJet_site_value"
#check @LinIsing.ISO.upperJet_site_value
#print axioms LinIsing.ISO.upperJet_site_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upperJet_site_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upperRoot_at_angle_exp"
#check @LinIsing.ISO.upperRoot_at_angle_exp
#print axioms LinIsing.ISO.upperRoot_at_angle_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upperRoot_at_angle_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upperRoot_eq_diskRoot_near_angle"
#check @LinIsing.ISO.upperRoot_eq_diskRoot_near_angle
#print axioms LinIsing.ISO.upperRoot_eq_diskRoot_near_angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upperRoot_eq_diskRoot_near_angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upperRoot_hasDerivAt_angle"
#check @LinIsing.ISO.upperRoot_hasDerivAt_angle
#print axioms LinIsing.ISO.upperRoot_hasDerivAt_angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upperRoot_hasDerivAt_angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_axis_identity"
#check @LinIsing.ISO.upper_axis_identity
#print axioms LinIsing.ISO.upper_axis_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_axis_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_disk_identification"
#check @LinIsing.ISO.upper_disk_identification
#print axioms LinIsing.ISO.upper_disk_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_disk_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_disk_siteJets"
#check @LinIsing.ISO.upper_disk_siteJets
#print axioms LinIsing.ISO.upper_disk_siteJets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_disk_siteJets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_local_equality"
#check @LinIsing.ISO.upper_local_equality
#print axioms LinIsing.ISO.upper_local_equality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_local_equality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_quadratic_coercive"
#check @LinIsing.ISO.upper_quadratic_coercive
#print axioms LinIsing.ISO.upper_quadratic_coercive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_quadratic_coercive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.upper_temperature_chart_germ"
#check @LinIsing.ISO.upper_temperature_chart_germ
#print axioms LinIsing.ISO.upper_temperature_chart_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.upper_temperature_chart_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.vandermonde_upper"
#check @LinIsing.ISO.vandermonde_upper
#print axioms LinIsing.ISO.vandermonde_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.vandermonde_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.vertical_imaginary_cubic"
#check @LinIsing.ISO.vertical_imaginary_cubic
#print axioms LinIsing.ISO.vertical_imaginary_cubic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.vertical_imaginary_cubic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.volume_approximation_ae_eventually"
#check @LinIsing.ISO.volume_approximation_ae_eventually
#print axioms LinIsing.ISO.volume_approximation_ae_eventually
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.volume_approximation_ae_eventually"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.wrapped_collision_implies_independent_constant"
#check @LinIsing.ISO.wrapped_collision_implies_independent_constant
#print axioms LinIsing.ISO.wrapped_collision_implies_independent_constant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.wrapped_collision_implies_independent_constant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.wrapped_constrained_mem"
#check @LinIsing.ISO.wrapped_constrained_mem
#print axioms LinIsing.ISO.wrapped_constrained_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.wrapped_constrained_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.zero_collar_returns"
#check @LinIsing.ISO.zero_collar_returns
#print axioms LinIsing.ISO.zero_collar_returns
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.zero_collar_returns"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.zero_field_pair_pure_phases"
#check @LinIsing.ISO.zero_field_pair_pure_phases
#print axioms LinIsing.ISO.zero_field_pair_pure_phases
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.zero_field_pair_pure_phases"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.zero_magnetization_square_limit"
#check @LinIsing.ISO.zero_magnetization_square_limit
#print axioms LinIsing.ISO.zero_magnetization_square_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.zero_magnetization_square_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.zero_upper_interval_returns"
#check @LinIsing.ISO.zero_upper_interval_returns
#print axioms LinIsing.ISO.zero_upper_interval_returns
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.zero_upper_interval_returns"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.kernel_cauchy"
#check @LinIsing.ManuscriptCauchy.kernel_cauchy
#print axioms LinIsing.ManuscriptCauchy.kernel_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.kernel_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.two_alternants"
#check @LinIsing.ManuscriptCauchy.two_alternants
#print axioms LinIsing.ManuscriptCauchy.two_alternants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.two_alternants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.two_family_cauchy"
#check @LinIsing.ManuscriptCauchy.two_family_cauchy
#print axioms LinIsing.ManuscriptCauchy.two_family_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.two_family_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.annular_angle_integral"
#check @LinIsing.ManuscriptContours.annular_angle_integral
#print axioms LinIsing.ManuscriptContours.annular_angle_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.annular_angle_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.annular_circle_average"
#check @LinIsing.ManuscriptContours.annular_circle_average
#print axioms LinIsing.ManuscriptContours.annular_circle_average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.annular_circle_average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptHadamard.row_hadamard"
#check @LinIsing.ManuscriptHadamard.row_hadamard
#print axioms LinIsing.ManuscriptHadamard.row_hadamard
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptHadamard.row_hadamard"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.analytic_log_submean"
#check @LinIsing.UISDC.CircleLogs.analytic_log_submean
#print axioms LinIsing.UISDC.CircleLogs.analytic_log_submean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.analytic_log_submean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.genuine_local_slope"
#check @LinIsing.UISDC.EnergyField.genuine_local_slope
#print axioms LinIsing.UISDC.EnergyField.genuine_local_slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.genuine_local_slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.negative_local_upper"
#check @LinIsing.UISDC.EnergyField.negative_local_upper
#print axioms LinIsing.UISDC.EnergyField.negative_local_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.negative_local_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.physical_box_covariance"
#check @LinIsing.UISDC.EnergyField.physical_box_covariance
#print axioms LinIsing.UISDC.EnergyField.physical_box_covariance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.physical_box_covariance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.plus_uniform_secant"
#check @LinIsing.UISDC.EnergyField.plus_uniform_secant
#print axioms LinIsing.UISDC.EnergyField.plus_uniform_secant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.plus_uniform_secant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.reflected_plus_order"
#check @LinIsing.UISDC.EnergyField.reflected_plus_order
#print axioms LinIsing.UISDC.EnergyField.reflected_plus_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.reflected_plus_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.signed_box_limit"
#check @LinIsing.UISDC.EnergyField.signed_box_limit
#print axioms LinIsing.UISDC.EnergyField.signed_box_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.signed_box_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.two_sided_from_flip"
#check @LinIsing.UISDC.EnergyField.two_sided_from_flip
#print axioms LinIsing.UISDC.EnergyField.two_sided_from_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.two_sided_from_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_published_site"
#check @LinIsing.UISDC.EqualRatio.diagonal_published_site
#print axioms LinIsing.UISDC.EqualRatio.diagonal_published_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_published_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.energy_response"
#check @LinIsing.UISDC.IsotropicResponse.energy_response
#print axioms LinIsing.UISDC.IsotropicResponse.energy_response
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.energy_response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.fixed_field_slope"
#check @LinIsing.UISDC.IsotropicResponse.fixed_field_slope
#print axioms LinIsing.UISDC.IsotropicResponse.fixed_field_slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.fixed_field_slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.isotropic_plane_series"
#check @LinIsing.UISDC.IsotropicResponse.isotropic_plane_series
#print axioms LinIsing.UISDC.IsotropicResponse.isotropic_plane_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.isotropic_plane_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.manuscript_from_sources"
#check @LinIsing.UISDC.IsotropicResponse.manuscript_from_sources
#print axioms LinIsing.UISDC.IsotropicResponse.manuscript_from_sources
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.manuscript_from_sources"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.physical_identifications"
#check @LinIsing.UISDC.IsotropicResponse.physical_identifications
#print axioms LinIsing.UISDC.IsotropicResponse.physical_identifications
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.physical_identifications"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.IsotropicResponse.site_expansion"
#check @LinIsing.UISDC.IsotropicResponse.site_expansion
#print axioms LinIsing.UISDC.IsotropicResponse.site_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.IsotropicResponse.site_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.unordered_plane_series"
#check @LinIsing.UISDC.RealPlane.unordered_plane_series
#print axioms LinIsing.UISDC.RealPlane.unordered_plane_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.unordered_plane_series"
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.main|LinIsing.ISO.physical_main"
#print LinIsing.ISO.PhysicalMainContract
example : LinIsing.ISO.PhysicalMainContract := @LinIsing.ISO.physical_main
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.lem:pair-bound|LinIsing.ISO.physical_pair_bound"
#print LinIsing.ISO.PairBoundContract
example : LinIsing.ISO.PairBoundContract := @LinIsing.ISO.physical_pair_bound
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.prop:site|LinIsing.ISO.physical_site_tail"
#print LinIsing.ISO.SiteTailContract
example : LinIsing.ISO.SiteTailContract := @LinIsing.ISO.physical_site_tail
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.prop:resonance|LinIsing.ISO.physical_first_resonance"
#print LinIsing.ISO.FirstResonanceContract
example : LinIsing.ISO.FirstResonanceContract := @LinIsing.ISO.physical_first_resonance
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.nb-reduced|LinIsing.ISO.physical_reduced_boundary"
#print LinIsing.ISO.ReducedBoundaryContract
example : LinIsing.ISO.ReducedBoundaryContract := @LinIsing.ISO.physical_reduced_boundary
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.nb-physical|LinIsing.ISO.physical_field_boundary"
#print LinIsing.ISO.PhysicalBoundaryContract
example : LinIsing.ISO.PhysicalBoundaryContract := @LinIsing.ISO.physical_field_boundary
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.dt-reduced|LinIsing.ISO.physical_reduced_dt"
#print LinIsing.ISO.ReducedDTContract
example : LinIsing.ISO.ReducedDTContract := @LinIsing.ISO.physical_reduced_dt
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.dt-physical|LinIsing.ISO.physical_field_dt"
#print LinIsing.ISO.PhysicalDTContract
example : LinIsing.ISO.PhysicalDTContract := @LinIsing.ISO.physical_field_dt
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.dt-series|LinIsing.ISO.physical_series_germ"
#print LinIsing.ISO.SeriesGermContract
example : LinIsing.ISO.SeriesGermContract := @LinIsing.ISO.physical_series_germ
run_cmd Lean.logInfo "PAPER_EXPECTED|ISO.separant|LinIsing.ISO.physical_separant"
#print LinIsing.ISO.SeparantContract
example : LinIsing.ISO.SeparantContract := @LinIsing.ISO.physical_separant
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_field_boundary"
#print LinIsing.ISO.physical_field_boundary
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_field_boundary"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_field_dt"
#print LinIsing.ISO.physical_field_dt
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_field_dt"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_first_resonance"
#print LinIsing.ISO.physical_first_resonance
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_first_resonance"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_main"
#print LinIsing.ISO.physical_main
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_main"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_pair_bound"
#print LinIsing.ISO.physical_pair_bound
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_pair_bound"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_reduced_boundary"
#print LinIsing.ISO.physical_reduced_boundary
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_reduced_boundary"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_reduced_dt"
#print LinIsing.ISO.physical_reduced_dt
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_reduced_dt"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_separant"
#print LinIsing.ISO.physical_separant
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_separant"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_series_germ"
#print LinIsing.ISO.physical_series_germ
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_series_germ"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.physical_site_tail"
#print LinIsing.ISO.physical_site_tail
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.physical_site_tail"

/-! Additional source-closed roots, types, axioms and selected full proofs. -/
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.AxisModel"
#check @LinIsing.ISO.Sharp.AxisModel
#print axioms LinIsing.ISO.Sharp.AxisModel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.AxisModel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.AxisModel.add"
#check @LinIsing.ISO.Sharp.AxisModel.add
#print axioms LinIsing.ISO.Sharp.AxisModel.add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.AxisModel.add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.AxisModel.analytic"
#check @LinIsing.ISO.Sharp.AxisModel.analytic
#print axioms LinIsing.ISO.Sharp.AxisModel.analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.AxisModel.analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.AxisModel.finSum"
#check @LinIsing.ISO.Sharp.AxisModel.finSum
#print axioms LinIsing.ISO.Sharp.AxisModel.finSum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.AxisModel.finSum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.D"
#check @LinIsing.ISO.Sharp.D
#print axioms LinIsing.ISO.Sharp.D
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.D"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.DH"
#check @LinIsing.ISO.Sharp.DH
#print axioms LinIsing.ISO.Sharp.DH
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.DH"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ExactFirst"
#check @LinIsing.ISO.Sharp.ExactFirst
#print axioms LinIsing.ISO.Sharp.ExactFirst
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ExactFirst"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Expansion"
#check @LinIsing.ISO.Sharp.Expansion
#print axioms LinIsing.ISO.Sharp.Expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.A5"
#check @LinIsing.ISO.Sharp.Five.A5
#print axioms LinIsing.ISO.Sharp.Five.A5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.A5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.BStar"
#check @LinIsing.ISO.Sharp.Five.BStar
#print axioms LinIsing.ISO.Sharp.Five.BStar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.BStar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.B_components"
#check @LinIsing.ISO.Sharp.Five.B_components
#print axioms LinIsing.ISO.Sharp.Five.B_components
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.B_components"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.B_exact"
#check @LinIsing.ISO.Sharp.Five.B_exact
#print axioms LinIsing.ISO.Sharp.Five.B_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.B_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.B_rounding"
#check @LinIsing.ISO.Sharp.Five.B_rounding
#print axioms LinIsing.ISO.Sharp.Five.B_rounding
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.B_rounding"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.G"
#check @LinIsing.ISO.Sharp.Five.G
#print axioms LinIsing.ISO.Sharp.Five.G
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.G"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.H"
#check @LinIsing.ISO.Sharp.Five.H
#print axioms LinIsing.ISO.Sharp.Five.H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.P5"
#check @LinIsing.ISO.Sharp.Five.P5
#print axioms LinIsing.ISO.Sharp.Five.P5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.P5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.R"
#check @LinIsing.ISO.Sharp.Five.R
#print axioms LinIsing.ISO.Sharp.Five.R
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.R"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.R_an"
#check @LinIsing.ISO.Sharp.Five.R_an
#print axioms LinIsing.ISO.Sharp.Five.R_an
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.R_an"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.R_step"
#check @LinIsing.ISO.Sharp.Five.R_step
#print axioms LinIsing.ISO.Sharp.Five.R_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.R_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.S15"
#check @LinIsing.ISO.Sharp.Five.S15
#print axioms LinIsing.ISO.Sharp.Five.S15
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.S15"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.S5"
#check @LinIsing.ISO.Sharp.Five.S5
#print axioms LinIsing.ISO.Sharp.Five.S5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.S5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.U"
#check @LinIsing.ISO.Sharp.Five.U
#print axioms LinIsing.ISO.Sharp.Five.U
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.U"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.V"
#check @LinIsing.ISO.Sharp.Five.V
#print axioms LinIsing.ISO.Sharp.Five.V
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.V"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.W"
#check @LinIsing.ISO.Sharp.Five.W
#print axioms LinIsing.ISO.Sharp.Five.W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.a"
#check @LinIsing.ISO.Sharp.Five.a
#print axioms LinIsing.ISO.Sharp.Five.a
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.a"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.actual"
#check @LinIsing.ISO.Sharp.Five.actual
#print axioms LinIsing.ISO.Sharp.Five.actual
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.actual"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.actual_eq"
#check @LinIsing.ISO.Sharp.Five.actual_eq
#print axioms LinIsing.ISO.Sharp.Five.actual_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.actual_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.all_upper_rays"
#check @LinIsing.ISO.Sharp.Five.all_upper_rays
#print axioms LinIsing.ISO.Sharp.Five.all_upper_rays
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.all_upper_rays"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.angle_bounds"
#check @LinIsing.ISO.Sharp.Five.angle_bounds
#print axioms LinIsing.ISO.Sharp.Five.angle_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.angle_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.angle_product"
#check @LinIsing.ISO.Sharp.Five.angle_product
#print axioms LinIsing.ISO.Sharp.Five.angle_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.angle_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.angle_sum"
#check @LinIsing.ISO.Sharp.Five.angle_sum
#print axioms LinIsing.ISO.Sharp.Five.angle_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.angle_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.appendixB"
#check @LinIsing.ISO.Sharp.Five.appendixB
#print axioms LinIsing.ISO.Sharp.Five.appendixB
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.appendixB"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.appendixB_both"
#check @LinIsing.ISO.Sharp.Five.appendixB_both
#print axioms LinIsing.ISO.Sharp.Five.appendixB_both
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.appendixB_both"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.attenuation"
#check @LinIsing.ISO.Sharp.Five.attenuation
#print axioms LinIsing.ISO.Sharp.Five.attenuation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.attenuation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.attenuation_42"
#check @LinIsing.ISO.Sharp.Five.attenuation_42
#print axioms LinIsing.ISO.Sharp.Five.attenuation_42
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.attenuation_42"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.avg"
#check @LinIsing.ISO.Sharp.Five.avg
#print axioms LinIsing.ISO.Sharp.Five.avg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.avg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.b"
#check @LinIsing.ISO.Sharp.Five.b
#print axioms LinIsing.ISO.Sharp.Five.b
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.b"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.b_inside"
#check @LinIsing.ISO.Sharp.Five.b_inside
#print axioms LinIsing.ISO.Sharp.Five.b_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.b_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.base_all"
#check @LinIsing.ISO.Sharp.Five.base_all
#print axioms LinIsing.ISO.Sharp.Five.base_all
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.base_all"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.both_series_jets"
#check @LinIsing.ISO.Sharp.Five.both_series_jets
#print axioms LinIsing.ISO.Sharp.Five.both_series_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.both_series_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.c5"
#check @LinIsing.ISO.Sharp.Five.c5
#print axioms LinIsing.ISO.Sharp.Five.c5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.c5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.centers"
#check @LinIsing.ISO.Sharp.Five.centers
#print axioms LinIsing.ISO.Sharp.Five.centers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.centers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.centers_iff"
#check @LinIsing.ISO.Sharp.Five.centers_iff
#print axioms LinIsing.ISO.Sharp.Five.centers_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.centers_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.change_side"
#check @LinIsing.ISO.Sharp.Five.change_side
#print axioms LinIsing.ISO.Sharp.Five.change_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.change_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.coeff"
#check @LinIsing.ISO.Sharp.Five.coeff
#print axioms LinIsing.ISO.Sharp.Five.coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.coefficient"
#check @LinIsing.ISO.Sharp.Five.coefficient
#print axioms LinIsing.ISO.Sharp.Five.coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.conj_two_aux"
#check @LinIsing.ISO.Sharp.Five.conj_two_aux
#print axioms LinIsing.ISO.Sharp.Five.conj_two_aux
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.conj_two_aux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.constant_R"
#check @LinIsing.ISO.Sharp.Five.constant_R
#print axioms LinIsing.ISO.Sharp.Five.constant_R
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.constant_R"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.cos3"
#check @LinIsing.ISO.Sharp.Five.cos3
#print axioms LinIsing.ISO.Sharp.Five.cos3
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.cos3"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.cos5"
#check @LinIsing.ISO.Sharp.Five.cos5
#print axioms LinIsing.ISO.Sharp.Five.cos5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.cos5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.cos_a"
#check @LinIsing.ISO.Sharp.Five.cos_a
#print axioms LinIsing.ISO.Sharp.Five.cos_a
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.cos_a"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.cos_b"
#check @LinIsing.ISO.Sharp.Five.cos_b
#print axioms LinIsing.ISO.Sharp.Five.cos_b
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.cos_b"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.cos_five"
#check @LinIsing.ISO.Sharp.Five.cos_five
#print axioms LinIsing.ISO.Sharp.Five.cos_five
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.cos_five"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.direct"
#check @LinIsing.ISO.Sharp.Five.direct
#print axioms LinIsing.ISO.Sharp.Five.direct
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.direct"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.endpoints"
#check @LinIsing.ISO.Sharp.Five.endpoints
#print axioms LinIsing.ISO.Sharp.Five.endpoints
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.endpoints"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.exp_cos_ext"
#check @LinIsing.ISO.Sharp.Five.exp_cos_ext
#print axioms LinIsing.ISO.Sharp.Five.exp_cos_ext
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.exp_cos_ext"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fifth"
#check @LinIsing.ISO.Sharp.Five.fifth
#print axioms LinIsing.ISO.Sharp.Five.fifth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fifth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fifthRef"
#check @LinIsing.ISO.Sharp.Five.fifthRef
#print axioms LinIsing.ISO.Sharp.Five.fifthRef
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fifthRef"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fifth_expansion"
#check @LinIsing.ISO.Sharp.Five.fifth_expansion
#print axioms LinIsing.ISO.Sharp.Five.fifth_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fifth_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fifth_jet"
#check @LinIsing.ISO.Sharp.Five.fifth_jet
#print axioms LinIsing.ISO.Sharp.Five.fifth_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fifth_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fifth_lower"
#check @LinIsing.ISO.Sharp.Five.fifth_lower
#print axioms LinIsing.ISO.Sharp.Five.fifth_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fifth_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.finite_reversion"
#check @LinIsing.ISO.Sharp.Five.finite_reversion
#print axioms LinIsing.ISO.Sharp.Five.finite_reversion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.finite_reversion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.first"
#check @LinIsing.ISO.Sharp.Five.first
#print axioms LinIsing.ISO.Sharp.Five.first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fourth_as_two"
#check @LinIsing.ISO.Sharp.Five.fourth_as_two
#print axioms LinIsing.ISO.Sharp.Five.fourth_as_two
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fourth_as_two"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fourth_parts"
#check @LinIsing.ISO.Sharp.Five.fourth_parts
#print axioms LinIsing.ISO.Sharp.Five.fourth_parts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fourth_parts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.full"
#check @LinIsing.ISO.Sharp.Five.full
#print axioms LinIsing.ISO.Sharp.Five.full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.fullRef"
#check @LinIsing.ISO.Sharp.Five.fullRef
#print axioms LinIsing.ISO.Sharp.Five.fullRef
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.fullRef"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.full_expansion"
#check @LinIsing.ISO.Sharp.Five.full_expansion
#print axioms LinIsing.ISO.Sharp.Five.full_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.full_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.full_jet"
#check @LinIsing.ISO.Sharp.Five.full_jet
#print axioms LinIsing.ISO.Sharp.Five.full_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.full_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.full_lower"
#check @LinIsing.ISO.Sharp.Five.full_lower
#print axioms LinIsing.ISO.Sharp.Five.full_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.full_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.gain"
#check @LinIsing.ISO.Sharp.Five.gain
#print axioms LinIsing.ISO.Sharp.Five.gain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.gain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.gain_range"
#check @LinIsing.ISO.Sharp.Five.gain_range
#print axioms LinIsing.ISO.Sharp.Five.gain_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.gain_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.gamma12"
#check @LinIsing.ISO.Sharp.Five.gamma12
#print axioms LinIsing.ISO.Sharp.Five.gamma12
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.gamma12"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.grid_cos"
#check @LinIsing.ISO.Sharp.Five.grid_cos
#print axioms LinIsing.ISO.Sharp.Five.grid_cos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.grid_cos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.grids"
#check @LinIsing.ISO.Sharp.Five.grids
#print axioms LinIsing.ISO.Sharp.Five.grids
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.grids"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.half_step"
#check @LinIsing.ISO.Sharp.Five.half_step
#print axioms LinIsing.ISO.Sharp.Five.half_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.half_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.k5"
#check @LinIsing.ISO.Sharp.Five.k5
#print axioms LinIsing.ISO.Sharp.Five.k5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.k5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.lagrange"
#check @LinIsing.ISO.Sharp.Five.lagrange
#print axioms LinIsing.ISO.Sharp.Five.lagrange
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.lagrange"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.lagrange_R"
#check @LinIsing.ISO.Sharp.Five.lagrange_R
#print axioms LinIsing.ISO.Sharp.Five.lagrange_R
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.lagrange_R"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.lowerHalf"
#check @LinIsing.ISO.Sharp.Five.lowerHalf
#print axioms LinIsing.ISO.Sharp.Five.lowerHalf
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.lowerHalf"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.lower_open"
#check @LinIsing.ISO.Sharp.Five.lower_open
#print axioms LinIsing.ISO.Sharp.Five.lower_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.lower_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.mid"
#check @LinIsing.ISO.Sharp.Five.mid
#print axioms LinIsing.ISO.Sharp.Five.mid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.mid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.mid_range"
#check @LinIsing.ISO.Sharp.Five.mid_range
#print axioms LinIsing.ISO.Sharp.Five.mid_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.mid_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.model_exact"
#check @LinIsing.ISO.Sharp.Five.model_exact
#print axioms LinIsing.ISO.Sharp.Five.model_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.model_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.model_jet"
#check @LinIsing.ISO.Sharp.Five.model_jet
#print axioms LinIsing.ISO.Sharp.Five.model_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.model_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.multiplicity"
#check @LinIsing.ISO.Sharp.Five.multiplicity
#print axioms LinIsing.ISO.Sharp.Five.multiplicity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.multiplicity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.multiplier"
#check @LinIsing.ISO.Sharp.Five.multiplier
#print axioms LinIsing.ISO.Sharp.Five.multiplier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.multiplier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.nickel_angles"
#check @LinIsing.ISO.Sharp.Five.nickel_angles
#print axioms LinIsing.ISO.Sharp.Five.nickel_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.nickel_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.nickel_four"
#check @LinIsing.ISO.Sharp.Five.nickel_four
#print axioms LinIsing.ISO.Sharp.Five.nickel_four
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.nickel_four"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.no_endpoint_any"
#check @LinIsing.ISO.Sharp.Five.no_endpoint_any
#print axioms LinIsing.ISO.Sharp.Five.no_endpoint_any
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.no_endpoint_any"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.no_three"
#check @LinIsing.ISO.Sharp.Five.no_three
#print axioms LinIsing.ISO.Sharp.Five.no_three
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.no_three"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.normalized"
#check @LinIsing.ISO.Sharp.Five.normalized
#print axioms LinIsing.ISO.Sharp.Five.normalized
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.normalized"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.offset"
#check @LinIsing.ISO.Sharp.Five.offset
#print axioms LinIsing.ISO.Sharp.Five.offset
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.offset"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.offset_bounds"
#check @LinIsing.ISO.Sharp.Five.offset_bounds
#print axioms LinIsing.ISO.Sharp.Five.offset_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.offset_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.offset_half"
#check @LinIsing.ISO.Sharp.Five.offset_half
#print axioms LinIsing.ISO.Sharp.Five.offset_half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.offset_half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.offset_sin"
#check @LinIsing.ISO.Sharp.Five.offset_sin
#print axioms LinIsing.ISO.Sharp.Five.offset_sin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.offset_sin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.optimal_width"
#check @LinIsing.ISO.Sharp.Five.optimal_width
#print axioms LinIsing.ISO.Sharp.Five.optimal_width
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.optimal_width"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.osc"
#check @LinIsing.ISO.Sharp.Five.osc
#print axioms LinIsing.ISO.Sharp.Five.osc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.osc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.physical_radial"
#check @LinIsing.ISO.Sharp.Five.physical_radial
#print axioms LinIsing.ISO.Sharp.Five.physical_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.physical_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.polar_point"
#check @LinIsing.ISO.Sharp.Five.polar_point
#print axioms LinIsing.ISO.Sharp.Five.polar_point
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.polar_point"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.pole_jet"
#check @LinIsing.ISO.Sharp.Five.pole_jet
#print axioms LinIsing.ISO.Sharp.Five.pole_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.pole_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.prod_z"
#check @LinIsing.ISO.Sharp.Five.prod_z
#print axioms LinIsing.ISO.Sharp.Five.prod_z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.prod_z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radialCoeff"
#check @LinIsing.ISO.Sharp.Five.radialCoeff
#print axioms LinIsing.ISO.Sharp.Five.radialCoeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radialCoeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radialFifth"
#check @LinIsing.ISO.Sharp.Five.radialFifth
#print axioms LinIsing.ISO.Sharp.Five.radialFifth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radialFifth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radialFull"
#check @LinIsing.ISO.Sharp.Five.radialFull
#print axioms LinIsing.ISO.Sharp.Five.radialFull
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radialFull"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radialGerms"
#check @LinIsing.ISO.Sharp.Five.radialGerms
#print axioms LinIsing.ISO.Sharp.Five.radialGerms
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radialGerms"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radialPhysical"
#check @LinIsing.ISO.Sharp.Five.radialPhysical
#print axioms LinIsing.ISO.Sharp.Five.radialPhysical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radialPhysical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radial_changes"
#check @LinIsing.ISO.Sharp.Five.radial_changes
#print axioms LinIsing.ISO.Sharp.Five.radial_changes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radial_changes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radial_each"
#check @LinIsing.ISO.Sharp.Five.radial_each
#print axioms LinIsing.ISO.Sharp.Five.radial_each
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radial_each"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radial_factor"
#check @LinIsing.ISO.Sharp.Five.radial_factor
#print axioms LinIsing.ISO.Sharp.Five.radial_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radial_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radial_ident"
#check @LinIsing.ISO.Sharp.Five.radial_ident
#print axioms LinIsing.ISO.Sharp.Five.radial_ident
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radial_ident"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radicand"
#check @LinIsing.ISO.Sharp.Five.radicand
#print axioms LinIsing.ISO.Sharp.Five.radicand
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radicand"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radicand_im"
#check @LinIsing.ISO.Sharp.Five.radicand_im
#print axioms LinIsing.ISO.Sharp.Five.radicand_im
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radicand_im"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radicand_norm"
#check @LinIsing.ISO.Sharp.Five.radicand_norm
#print axioms LinIsing.ISO.Sharp.Five.radicand_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radicand_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radicand_re"
#check @LinIsing.ISO.Sharp.Five.radicand_re
#print axioms LinIsing.ISO.Sharp.Five.radicand_re
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radicand_re"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radius"
#check @LinIsing.ISO.Sharp.Five.radius
#print axioms LinIsing.ISO.Sharp.Five.radius
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radius"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.radius_range"
#check @LinIsing.ISO.Sharp.Five.radius_range
#print axioms LinIsing.ISO.Sharp.Five.radius_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.radius_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.realExpansion"
#check @LinIsing.ISO.Sharp.Five.realExpansion
#print axioms LinIsing.ISO.Sharp.Five.realExpansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.realExpansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.real_of_germ"
#check @LinIsing.ISO.Sharp.Five.real_of_germ
#print axioms LinIsing.ISO.Sharp.Five.real_of_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.real_of_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.reflected"
#check @LinIsing.ISO.Sharp.Five.reflected
#print axioms LinIsing.ISO.Sharp.Five.reflected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.reflected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.reflected_half"
#check @LinIsing.ISO.Sharp.Five.reflected_half
#print axioms LinIsing.ISO.Sharp.Five.reflected_half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.reflected_half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.reflected_slit"
#check @LinIsing.ISO.Sharp.Five.reflected_slit
#print axioms LinIsing.ISO.Sharp.Five.reflected_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.reflected_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.repeated_response"
#check @LinIsing.ISO.Sharp.Five.repeated_response
#print axioms LinIsing.ISO.Sharp.Five.repeated_response
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.repeated_response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.response"
#check @LinIsing.ISO.Sharp.Five.response
#print axioms LinIsing.ISO.Sharp.Five.response
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.rightRay"
#check @LinIsing.ISO.Sharp.Five.rightRay
#print axioms LinIsing.ISO.Sharp.Five.rightRay
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.rightRay"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.right_slit"
#check @LinIsing.ISO.Sharp.Five.right_slit
#print axioms LinIsing.ISO.Sharp.Five.right_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.right_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.right_tendsto"
#check @LinIsing.ISO.Sharp.Five.right_tendsto
#print axioms LinIsing.ISO.Sharp.Five.right_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.right_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.sRadial"
#check @LinIsing.ISO.Sharp.Five.sRadial
#print axioms LinIsing.ISO.Sharp.Five.sRadial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.sRadial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.sStar"
#check @LinIsing.ISO.Sharp.Five.sStar
#print axioms LinIsing.ISO.Sharp.Five.sStar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.sStar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_an"
#check @LinIsing.ISO.Sharp.Five.s_an
#print axioms LinIsing.ISO.Sharp.Five.s_an
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_an"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_analytic"
#check @LinIsing.ISO.Sharp.Five.s_analytic
#print axioms LinIsing.ISO.Sharp.Five.s_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_deriv"
#check @LinIsing.ISO.Sharp.Five.s_deriv
#print axioms LinIsing.ISO.Sharp.Five.s_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_derivative"
#check @LinIsing.ISO.Sharp.Five.s_derivative
#print axioms LinIsing.ISO.Sharp.Five.s_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_tanh"
#check @LinIsing.ISO.Sharp.Five.s_tanh
#print axioms LinIsing.ISO.Sharp.Five.s_tanh
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_tanh"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.s_zero"
#check @LinIsing.ISO.Sharp.Five.s_zero
#print axioms LinIsing.ISO.Sharp.Five.s_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.s_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.singularTerm"
#check @LinIsing.ISO.Sharp.Five.singularTerm
#print axioms LinIsing.ISO.Sharp.Five.singularTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.singularTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.slope_jet"
#check @LinIsing.ISO.Sharp.Five.slope_jet
#print axioms LinIsing.ISO.Sharp.Five.slope_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.slope_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_diff"
#check @LinIsing.ISO.Sharp.Five.star_diff
#print axioms LinIsing.ISO.Sharp.Five.star_diff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_diff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_energy"
#check @LinIsing.ISO.Sharp.Five.star_energy
#print axioms LinIsing.ISO.Sharp.Five.star_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_fourth"
#check @LinIsing.ISO.Sharp.Five.star_fourth
#print axioms LinIsing.ISO.Sharp.Five.star_fourth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_fourth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_im"
#check @LinIsing.ISO.Sharp.Five.star_im
#print axioms LinIsing.ISO.Sharp.Five.star_im
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_im"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_ne"
#check @LinIsing.ISO.Sharp.Five.star_ne
#print axioms LinIsing.ISO.Sharp.Five.star_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_norm"
#check @LinIsing.ISO.Sharp.Five.star_norm
#print axioms LinIsing.ISO.Sharp.Five.star_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_off"
#check @LinIsing.ISO.Sharp.Five.star_off
#print axioms LinIsing.ISO.Sharp.Five.star_off
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_off"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_re"
#check @LinIsing.ISO.Sharp.Five.star_re
#print axioms LinIsing.ISO.Sharp.Five.star_re
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_re"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.star_square"
#check @LinIsing.ISO.Sharp.Five.star_square
#print axioms LinIsing.ISO.Sharp.Five.star_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.star_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.swapped"
#check @LinIsing.ISO.Sharp.Five.swapped
#print axioms LinIsing.ISO.Sharp.Five.swapped
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.swapped"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.taylor_one"
#check @LinIsing.ISO.Sharp.Five.taylor_one
#print axioms LinIsing.ISO.Sharp.Five.taylor_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.taylor_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.toS"
#check @LinIsing.ISO.Sharp.Five.toS
#print axioms LinIsing.ISO.Sharp.Five.toS
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.toS"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.toS_zero"
#check @LinIsing.ISO.Sharp.Five.toS_zero
#print axioms LinIsing.ISO.Sharp.Five.toS_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.toS_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.to_angle"
#check @LinIsing.ISO.Sharp.Five.to_angle
#print axioms LinIsing.ISO.Sharp.Five.to_angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.to_angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.transfer_lower"
#check @LinIsing.ISO.Sharp.Five.transfer_lower
#print axioms LinIsing.ISO.Sharp.Five.transfer_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.transfer_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.v_an"
#check @LinIsing.ISO.Sharp.Five.v_an
#print axioms LinIsing.ISO.Sharp.Five.v_an
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.v_an"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wChart"
#check @LinIsing.ISO.Sharp.Five.wChart
#print axioms LinIsing.ISO.Sharp.Five.wChart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wChart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wEnergy"
#check @LinIsing.ISO.Sharp.Five.wEnergy
#print axioms LinIsing.ISO.Sharp.Five.wEnergy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wEnergy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_analytic"
#check @LinIsing.ISO.Sharp.Five.w_analytic
#print axioms LinIsing.ISO.Sharp.Five.w_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_derivative"
#check @LinIsing.ISO.Sharp.Five.w_derivative
#print axioms LinIsing.ISO.Sharp.Five.w_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_identity"
#check @LinIsing.ISO.Sharp.Five.w_identity
#print axioms LinIsing.ISO.Sharp.Five.w_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_identity_lower"
#check @LinIsing.ISO.Sharp.Five.w_identity_lower
#print axioms LinIsing.ISO.Sharp.Five.w_identity_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_identity_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_lower"
#check @LinIsing.ISO.Sharp.Five.w_lower
#print axioms LinIsing.ISO.Sharp.Five.w_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_reflect"
#check @LinIsing.ISO.Sharp.Five.w_reflect
#print axioms LinIsing.ISO.Sharp.Five.w_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_tendsto"
#check @LinIsing.ISO.Sharp.Five.w_tendsto
#print axioms LinIsing.ISO.Sharp.Five.w_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_transfer"
#check @LinIsing.ISO.Sharp.Five.w_transfer
#print axioms LinIsing.ISO.Sharp.Five.w_transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_upper"
#check @LinIsing.ISO.Sharp.Five.w_upper
#print axioms LinIsing.ISO.Sharp.Five.w_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.w_zero"
#check @LinIsing.ISO.Sharp.Five.w_zero
#print axioms LinIsing.ISO.Sharp.Five.w_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.w_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.weight_jet"
#check @LinIsing.ISO.Sharp.Five.weight_jet
#print axioms LinIsing.ISO.Sharp.Five.weight_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.weight_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.weight_split"
#check @LinIsing.ISO.Sharp.Five.weight_split
#print axioms LinIsing.ISO.Sharp.Five.weight_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.weight_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.weighted"
#check @LinIsing.ISO.Sharp.Five.weighted
#print axioms LinIsing.ISO.Sharp.Five.weighted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.weighted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wi"
#check @LinIsing.ISO.Sharp.Five.wi
#print axioms LinIsing.ISO.Sharp.Five.wi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wi_range"
#check @LinIsing.ISO.Sharp.Five.wi_range
#print axioms LinIsing.ISO.Sharp.Five.wi_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wi_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.window_identity"
#check @LinIsing.ISO.Sharp.Five.window_identity
#print axioms LinIsing.ISO.Sharp.Five.window_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.window_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wr"
#check @LinIsing.ISO.Sharp.Five.wr
#print axioms LinIsing.ISO.Sharp.Five.wr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.wr_range"
#check @LinIsing.ISO.Sharp.Five.wr_range
#print axioms LinIsing.ISO.Sharp.Five.wr_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.wr_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.μ5"
#check @LinIsing.ISO.Sharp.Five.μ5
#print axioms LinIsing.ISO.Sharp.Five.μ5
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.μ5"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.ξ"
#check @LinIsing.ISO.Sharp.Five.ξ
#print axioms LinIsing.ISO.Sharp.Five.ξ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.ξ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.ξ_change"
#check @LinIsing.ISO.Sharp.Five.ξ_change
#print axioms LinIsing.ISO.Sharp.Five.ξ_change
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.ξ_change"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ"
#check @LinIsing.ISO.Sharp.Five.φ
#print axioms LinIsing.ISO.Sharp.Five.φ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_analytic"
#check @LinIsing.ISO.Sharp.Five.φ_analytic
#print axioms LinIsing.ISO.Sharp.Five.φ_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_deriv"
#check @LinIsing.ISO.Sharp.Five.φ_deriv
#print axioms LinIsing.ISO.Sharp.Five.φ_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_ne"
#check @LinIsing.ISO.Sharp.Five.φ_ne
#print axioms LinIsing.ISO.Sharp.Five.φ_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_negative"
#check @LinIsing.ISO.Sharp.Five.φ_negative
#print axioms LinIsing.ISO.Sharp.Five.φ_negative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_negative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_tendsto"
#check @LinIsing.ISO.Sharp.Five.φ_tendsto
#print axioms LinIsing.ISO.Sharp.Five.φ_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.Five.φ_zero"
#check @LinIsing.ISO.Sharp.Five.φ_zero
#print axioms LinIsing.ISO.Sharp.Five.φ_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.Five.φ_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.FiveParticleAndFull"
#check @LinIsing.ISO.Sharp.FiveParticleAndFull
#print axioms LinIsing.ISO.Sharp.FiveParticleAndFull
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.FiveParticleAndFull"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.H"
#check @LinIsing.ISO.Sharp.H
#print axioms LinIsing.ISO.Sharp.H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.HasModel"
#check @LinIsing.ISO.Sharp.HasModel
#print axioms LinIsing.ISO.Sharp.HasModel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.HasModel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.HasTrace"
#check @LinIsing.ISO.Sharp.HasTrace
#print axioms LinIsing.ISO.Sharp.HasTrace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.HasTrace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.HasTrace.sum"
#check @LinIsing.ISO.Sharp.HasTrace.sum
#print axioms LinIsing.ISO.Sharp.HasTrace.sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.HasTrace.sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.J"
#check @LinIsing.ISO.Sharp.J
#print axioms LinIsing.ISO.Sharp.J
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.J"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.J_gaussian"
#check @LinIsing.ISO.Sharp.J_gaussian
#print axioms LinIsing.ISO.Sharp.J_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.J_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.J_positive"
#check @LinIsing.ISO.Sharp.J_positive
#print axioms LinIsing.ISO.Sharp.J_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.J_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.J_value"
#check @LinIsing.ISO.Sharp.J_value
#print axioms LinIsing.ISO.Sharp.J_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.J_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm"
#check @LinIsing.ISO.Sharp.LogGerm
#print axioms LinIsing.ISO.Sharp.LogGerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.analytic"
#check @LinIsing.ISO.Sharp.LogGerm.analytic
#print axioms LinIsing.ISO.Sharp.LogGerm.analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.congr"
#check @LinIsing.ISO.Sharp.LogGerm.congr
#print axioms LinIsing.ISO.Sharp.LogGerm.congr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.congr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.expansion"
#check @LinIsing.ISO.Sharp.LogGerm.expansion
#print axioms LinIsing.ISO.Sharp.LogGerm.expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.lower"
#check @LinIsing.ISO.Sharp.LogGerm.lower
#print axioms LinIsing.ISO.Sharp.LogGerm.lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.of_exact"
#check @LinIsing.ISO.Sharp.LogGerm.of_exact
#print axioms LinIsing.ISO.Sharp.LogGerm.of_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.of_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.top"
#check @LinIsing.ISO.Sharp.LogGerm.top
#print axioms LinIsing.ISO.Sharp.LogGerm.top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.LogGerm.transform"
#check @LinIsing.ISO.Sharp.LogGerm.transform
#print axioms LinIsing.ISO.Sharp.LogGerm.transform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.LogGerm.transform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.NoEndpoint"
#check @LinIsing.ISO.Sharp.NoEndpoint
#print axioms LinIsing.ISO.Sharp.NoEndpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.NoEndpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.P"
#check @LinIsing.ISO.Sharp.P
#print axioms LinIsing.ISO.Sharp.P
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.P"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.T"
#check @LinIsing.ISO.Sharp.T
#print axioms LinIsing.ISO.Sharp.T
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.T"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.T_pos"
#check @LinIsing.ISO.Sharp.T_pos
#print axioms LinIsing.ISO.Sharp.T_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.T_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.TaylorPart"
#check @LinIsing.ISO.Sharp.TaylorPart
#print axioms LinIsing.ISO.Sharp.TaylorPart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.TaylorPart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.amplitude"
#check @LinIsing.ISO.Sharp.amplitude
#print axioms LinIsing.ISO.Sharp.amplitude
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.amplitude"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.amplitude_pos"
#check @LinIsing.ISO.Sharp.amplitude_pos
#print axioms LinIsing.ISO.Sharp.amplitude_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.amplitude_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.axisRegular"
#check @LinIsing.ISO.Sharp.axisRegular
#print axioms LinIsing.ISO.Sharp.axisRegular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.axisRegular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.axisUnit"
#check @LinIsing.ISO.Sharp.axisUnit
#print axioms LinIsing.ISO.Sharp.axisUnit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.axisUnit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.axis_particle"
#check @LinIsing.ISO.Sharp.axis_particle
#print axioms LinIsing.ISO.Sharp.axis_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.axis_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.base"
#check @LinIsing.ISO.Sharp.base
#print axioms LinIsing.ISO.Sharp.base
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.base"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.base_pos"
#check @LinIsing.ISO.Sharp.base_pos
#print axioms LinIsing.ISO.Sharp.base_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.base_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.cast_axis"
#check @LinIsing.ISO.Sharp.cast_axis
#print axioms LinIsing.ISO.Sharp.cast_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.cast_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.center"
#check @LinIsing.ISO.Sharp.center
#print axioms LinIsing.ISO.Sharp.center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.center_mass"
#check @LinIsing.ISO.Sharp.center_mass
#print axioms LinIsing.ISO.Sharp.center_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.center_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.chart_model"
#check @LinIsing.ISO.Sharp.chart_model
#print axioms LinIsing.ISO.Sharp.chart_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.chart_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.constant"
#check @LinIsing.ISO.Sharp.constant
#print axioms LinIsing.ISO.Sharp.constant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.constant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.constant_odd"
#check @LinIsing.ISO.Sharp.constant_odd
#print axioms LinIsing.ISO.Sharp.constant_odd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.constant_odd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.constant_pos"
#check @LinIsing.ISO.Sharp.constant_pos
#print axioms LinIsing.ISO.Sharp.constant_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.constant_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.degree_log_bound"
#check @LinIsing.ISO.Sharp.degree_log_bound
#print axioms LinIsing.ISO.Sharp.degree_log_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.degree_log_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.evenIntegral"
#check @LinIsing.ISO.Sharp.evenIntegral
#print axioms LinIsing.ISO.Sharp.evenIntegral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.evenIntegral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.even_integral"
#check @LinIsing.ISO.Sharp.even_integral
#print axioms LinIsing.ISO.Sharp.even_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.even_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.even_mu"
#check @LinIsing.ISO.Sharp.even_mu
#print axioms LinIsing.ISO.Sharp.even_mu
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.even_mu"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.exact_first"
#check @LinIsing.ISO.Sharp.exact_first
#print axioms LinIsing.ISO.Sharp.exact_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.exact_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.extension_limit"
#check @LinIsing.ISO.Sharp.extension_limit
#print axioms LinIsing.ISO.Sharp.extension_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.extension_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.finite_chain_limits"
#check @LinIsing.ISO.Sharp.finite_chain_limits
#print axioms LinIsing.ISO.Sharp.finite_chain_limits
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.finite_chain_limits"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.first_ge_two"
#check @LinIsing.ISO.Sharp.first_ge_two
#print axioms LinIsing.ISO.Sharp.first_ge_two
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.first_ge_two"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.five_particle_and_full"
#check @LinIsing.ISO.Sharp.five_particle_and_full
#print axioms LinIsing.ISO.Sharp.five_particle_and_full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.five_particle_and_full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.full_limit"
#check @LinIsing.ISO.Sharp.full_limit
#print axioms LinIsing.ISO.Sharp.full_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.full_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.full_minus_first"
#check @LinIsing.ISO.Sharp.full_minus_first
#print axioms LinIsing.ISO.Sharp.full_minus_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.full_minus_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.half_model"
#check @LinIsing.ISO.Sharp.half_model
#print axioms LinIsing.ISO.Sharp.half_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.half_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.higher_k"
#check @LinIsing.ISO.Sharp.higher_k
#print axioms LinIsing.ISO.Sharp.higher_k
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.higher_k"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.i_square_power"
#check @LinIsing.ISO.Sharp.i_square_power
#print axioms LinIsing.ISO.Sharp.i_square_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.i_square_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.independent_eq"
#check @LinIsing.ISO.Sharp.independent_eq
#print axioms LinIsing.ISO.Sharp.independent_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.independent_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.independent_mass"
#check @LinIsing.ISO.Sharp.independent_mass
#print axioms LinIsing.ISO.Sharp.independent_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.independent_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.jetUnit"
#check @LinIsing.ISO.Sharp.jetUnit
#print axioms LinIsing.ISO.Sharp.jetUnit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.jetUnit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.k_odd"
#check @LinIsing.ISO.Sharp.k_odd
#print axioms LinIsing.ISO.Sharp.k_odd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.k_odd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.leading"
#check @LinIsing.ISO.Sharp.leading
#print axioms LinIsing.ISO.Sharp.leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.leading_jet"
#check @LinIsing.ISO.Sharp.leading_jet
#print axioms LinIsing.ISO.Sharp.leading_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.leading_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.limit_bound"
#check @LinIsing.ISO.Sharp.limit_bound
#print axioms LinIsing.ISO.Sharp.limit_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.limit_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.limitsAt"
#check @LinIsing.ISO.Sharp.limitsAt
#print axioms LinIsing.ISO.Sharp.limitsAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.limitsAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.limitsAt.sum"
#check @LinIsing.ISO.Sharp.limitsAt.sum
#print axioms LinIsing.ISO.Sharp.limitsAt.sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.limitsAt.sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.log_lower"
#check @LinIsing.ISO.Sharp.log_lower
#print axioms LinIsing.ISO.Sharp.log_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.log_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.log_top"
#check @LinIsing.ISO.Sharp.log_top
#print axioms LinIsing.ISO.Sharp.log_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.log_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.log_transfer"
#check @LinIsing.ISO.Sharp.log_transfer
#print axioms LinIsing.ISO.Sharp.log_transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.log_transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.lower_jet"
#check @LinIsing.ISO.Sharp.lower_jet
#print axioms LinIsing.ISO.Sharp.lower_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.lower_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.model_lower"
#check @LinIsing.ISO.Sharp.model_lower
#print axioms LinIsing.ISO.Sharp.model_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.model_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.model_top"
#check @LinIsing.ISO.Sharp.model_top
#print axioms LinIsing.ISO.Sharp.model_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.model_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.monomial_lower"
#check @LinIsing.ISO.Sharp.monomial_lower
#print axioms LinIsing.ISO.Sharp.monomial_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.monomial_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.mu"
#check @LinIsing.ISO.Sharp.mu
#print axioms LinIsing.ISO.Sharp.mu
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.mu"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.nearby_full_trace"
#check @LinIsing.ISO.Sharp.nearby_full_trace
#print axioms LinIsing.ISO.Sharp.nearby_full_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.nearby_full_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.nearby_particle_trace"
#check @LinIsing.ISO.Sharp.nearby_particle_trace
#print axioms LinIsing.ISO.Sharp.nearby_particle_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.nearby_particle_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.norm_slit"
#check @LinIsing.ISO.Sharp.norm_slit
#print axioms LinIsing.ISO.Sharp.norm_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.norm_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.odd_full_germ"
#check @LinIsing.ISO.Sharp.odd_full_germ
#print axioms LinIsing.ISO.Sharp.odd_full_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.odd_full_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.odd_model"
#check @LinIsing.ISO.Sharp.odd_model
#print axioms LinIsing.ISO.Sharp.odd_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.odd_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.odd_mu"
#check @LinIsing.ISO.Sharp.odd_mu
#print axioms LinIsing.ISO.Sharp.odd_mu
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.odd_mu"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.odd_particle_germ"
#check @LinIsing.ISO.Sharp.odd_particle_germ
#print axioms LinIsing.ISO.Sharp.odd_particle_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.odd_particle_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ordinary_mass"
#check @LinIsing.ISO.Sharp.ordinary_mass
#print axioms LinIsing.ISO.Sharp.ordinary_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ordinary_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.other_limit"
#check @LinIsing.ISO.Sharp.other_limit
#print axioms LinIsing.ISO.Sharp.other_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.other_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.particle_model"
#check @LinIsing.ISO.Sharp.particle_model
#print axioms LinIsing.ISO.Sharp.particle_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.particle_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.phase"
#check @LinIsing.ISO.Sharp.phase
#print axioms LinIsing.ISO.Sharp.phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.phase_center"
#check @LinIsing.ISO.Sharp.phase_center
#print axioms LinIsing.ISO.Sharp.phase_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.phase_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.phase_identity"
#check @LinIsing.ISO.Sharp.phase_identity
#print axioms LinIsing.ISO.Sharp.phase_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.phase_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.physicalSide"
#check @LinIsing.ISO.Sharp.physicalSide
#print axioms LinIsing.ISO.Sharp.physicalSide
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.physicalSide"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.physical_model"
#check @LinIsing.ISO.Sharp.physical_model
#print axioms LinIsing.ISO.Sharp.physical_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.physical_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.piece_limit"
#check @LinIsing.ISO.Sharp.piece_limit
#print axioms LinIsing.ISO.Sharp.piece_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.piece_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.positive_mass"
#check @LinIsing.ISO.Sharp.positive_mass
#print axioms LinIsing.ISO.Sharp.positive_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.positive_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.power_den"
#check @LinIsing.ISO.Sharp.power_den
#print axioms LinIsing.ISO.Sharp.power_den
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.power_den"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.power_log_zero"
#check @LinIsing.ISO.Sharp.power_log_zero
#print axioms LinIsing.ISO.Sharp.power_log_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.power_log_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.proposition6"
#check @LinIsing.ISO.Sharp.proposition6
#print axioms LinIsing.ISO.Sharp.proposition6
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.proposition6"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.proposition6_uniform"
#check @LinIsing.ISO.Sharp.proposition6_uniform
#print axioms LinIsing.ISO.Sharp.proposition6_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.proposition6_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ratio"
#check @LinIsing.ISO.Sharp.ratio
#print axioms LinIsing.ISO.Sharp.ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ray_even_limit"
#check @LinIsing.ISO.Sharp.ray_even_limit
#print axioms LinIsing.ISO.Sharp.ray_even_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ray_even_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ray_jet"
#check @LinIsing.ISO.Sharp.ray_jet
#print axioms LinIsing.ISO.Sharp.ray_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ray_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.ray_odd_limit"
#check @LinIsing.ISO.Sharp.ray_odd_limit
#print axioms LinIsing.ISO.Sharp.ray_odd_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.ray_odd_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regularPart"
#check @LinIsing.ISO.Sharp.regularPart
#print axioms LinIsing.ISO.Sharp.regularPart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regularPart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regular_analytic"
#check @LinIsing.ISO.Sharp.regular_analytic
#print axioms LinIsing.ISO.Sharp.regular_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regular_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regular_analytic_at"
#check @LinIsing.ISO.Sharp.regular_analytic_at
#print axioms LinIsing.ISO.Sharp.regular_analytic_at
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regular_analytic_at"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regular_bound"
#check @LinIsing.ISO.Sharp.regular_bound
#print axioms LinIsing.ISO.Sharp.regular_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regular_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regular_formula"
#check @LinIsing.ISO.Sharp.regular_formula
#print axioms LinIsing.ISO.Sharp.regular_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regular_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.regular_lower"
#check @LinIsing.ISO.Sharp.regular_lower
#print axioms LinIsing.ISO.Sharp.regular_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.regular_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.revised_isotropic"
#check @LinIsing.ISO.Sharp.revised_isotropic
#print axioms LinIsing.ISO.Sharp.revised_isotropic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.revised_isotropic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.scale"
#check @LinIsing.ISO.Sharp.scale
#print axioms LinIsing.ISO.Sharp.scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.scale_pos"
#check @LinIsing.ISO.Sharp.scale_pos
#print axioms LinIsing.ISO.Sharp.scale_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.scale_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.shape"
#check @LinIsing.ISO.Sharp.shape
#print axioms LinIsing.ISO.Sharp.shape
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.shape"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.shapeFn"
#check @LinIsing.ISO.Sharp.shapeFn
#print axioms LinIsing.ISO.Sharp.shapeFn
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.shapeFn"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.shape_analytic"
#check @LinIsing.ISO.Sharp.shape_analytic
#print axioms LinIsing.ISO.Sharp.shape_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.shape_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.shift_upper"
#check @LinIsing.ISO.Sharp.shift_upper
#print axioms LinIsing.ISO.Sharp.shift_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.shift_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.side_trace"
#check @LinIsing.ISO.Sharp.side_trace
#print axioms LinIsing.ISO.Sharp.side_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.side_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.sine_mass"
#check @LinIsing.ISO.Sharp.sine_mass
#print axioms LinIsing.ISO.Sharp.sine_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.sine_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.skip_finite"
#check @LinIsing.ISO.Sharp.skip_finite
#print axioms LinIsing.ISO.Sharp.skip_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.skip_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.surface_normalization"
#check @LinIsing.ISO.Sharp.surface_normalization
#print axioms LinIsing.ISO.Sharp.surface_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.surface_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.top_positive"
#check @LinIsing.ISO.Sharp.top_positive
#print axioms LinIsing.ISO.Sharp.top_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.top_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.top_transfer"
#check @LinIsing.ISO.Sharp.top_transfer
#print axioms LinIsing.ISO.Sharp.top_transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.top_transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.transfer_model"
#check @LinIsing.ISO.Sharp.transfer_model
#print axioms LinIsing.ISO.Sharp.transfer_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.transfer_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.upperValue"
#check @LinIsing.ISO.Sharp.upperValue
#print axioms LinIsing.ISO.Sharp.upperValue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.upperValue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.upperValue_interior"
#check @LinIsing.ISO.Sharp.upperValue_interior
#print axioms LinIsing.ISO.Sharp.upperValue_interior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.upperValue_interior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.upper_log_bound"
#check @LinIsing.ISO.Sharp.upper_log_bound
#print axioms LinIsing.ISO.Sharp.upper_log_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.upper_log_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.upper_neBot"
#check @LinIsing.ISO.Sharp.upper_neBot
#print axioms LinIsing.ISO.Sharp.upper_neBot
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.upper_neBot"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.upper_slit"
#check @LinIsing.ISO.Sharp.upper_slit
#print axioms LinIsing.ISO.Sharp.upper_slit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.upper_slit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.vertical_center"
#check @LinIsing.ISO.Sharp.vertical_center
#print axioms LinIsing.ISO.Sharp.vertical_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.vertical_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.vertical_decomposition"
#check @LinIsing.ISO.Sharp.vertical_decomposition
#print axioms LinIsing.ISO.Sharp.vertical_decomposition
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.vertical_decomposition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.vertical_remainder"
#check @LinIsing.ISO.Sharp.vertical_remainder
#print axioms LinIsing.ISO.Sharp.vertical_remainder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.vertical_remainder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.weight"
#check @LinIsing.ISO.Sharp.weight
#print axioms LinIsing.ISO.Sharp.weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.weight_mass"
#check @LinIsing.ISO.Sharp.weight_mass
#print axioms LinIsing.ISO.Sharp.weight_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.weight_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.Sharp.z_log"
#check @LinIsing.ISO.Sharp.z_log
#print axioms LinIsing.ISO.Sharp.z_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.Sharp.z_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action"
#check @LinIsing.UISDC.RealSpin.CAR.Action
#print axioms LinIsing.UISDC.RealSpin.CAR.Action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.commuting"
#check @LinIsing.UISDC.RealSpin.CAR.Action.commuting
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.commuting
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.commuting"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.eigen"
#check @LinIsing.UISDC.RealSpin.CAR.Action.eigen
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.inv"
#check @LinIsing.UISDC.RealSpin.CAR.Action.inv
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.normalize"
#check @LinIsing.UISDC.RealSpin.CAR.Action.normalize
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.normalize
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.normalize"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.product"
#check @LinIsing.UISDC.RealSpin.CAR.Action.product
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.raise"
#check @LinIsing.UISDC.RealSpin.CAR.Action.raise
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.raise
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.raise"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.raise_word"
#check @LinIsing.UISDC.RealSpin.CAR.Action.raise_word
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.raise_word
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.raise_word"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.read_eigen"
#check @LinIsing.UISDC.RealSpin.CAR.Action.read_eigen
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.read_eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.read_eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.reference"
#check @LinIsing.UISDC.RealSpin.CAR.Action.reference
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.reference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.reference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.scale"
#check @LinIsing.UISDC.RealSpin.CAR.Action.scale
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.spectral_sum"
#check @LinIsing.UISDC.RealSpin.CAR.Action.spectral_sum
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.spectral_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.spectral_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.trace"
#check @LinIsing.UISDC.RealSpin.CAR.Action.trace
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Action.vacuum_eq"
#check @LinIsing.UISDC.RealSpin.CAR.Action.vacuum_eq
#print axioms LinIsing.UISDC.RealSpin.CAR.Action.vacuum_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Action.vacuum_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Op"
#check @LinIsing.UISDC.RealSpin.CAR.Op
#print axioms LinIsing.UISDC.RealSpin.CAR.Op
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Op"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Reverser"
#check @LinIsing.UISDC.RealSpin.CAR.Reverser
#print axioms LinIsing.UISDC.RealSpin.CAR.Reverser
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Reverser"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Reverser.adj"
#check @LinIsing.UISDC.RealSpin.CAR.Reverser.adj
#print axioms LinIsing.UISDC.RealSpin.CAR.Reverser.adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Reverser.adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Reverser.blocks"
#check @LinIsing.UISDC.RealSpin.CAR.Reverser.blocks
#print axioms LinIsing.UISDC.RealSpin.CAR.Reverser.blocks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Reverser.blocks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Reverser.trans"
#check @LinIsing.UISDC.RealSpin.CAR.Reverser.trans
#print axioms LinIsing.UISDC.RealSpin.CAR.Reverser.trans
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Reverser.trans"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.Reverser.vac"
#check @LinIsing.UISDC.RealSpin.CAR.Reverser.vac
#print axioms LinIsing.UISDC.RealSpin.CAR.Reverser.vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.Reverser.vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System"
#check @LinIsing.UISDC.RealSpin.CAR.System
#print axioms LinIsing.UISDC.RealSpin.CAR.System
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.adj"
#check @LinIsing.UISDC.RealSpin.CAR.System.adj
#print axioms LinIsing.UISDC.RealSpin.CAR.System.adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.adj_vac_comm"
#check @LinIsing.UISDC.RealSpin.CAR.System.adj_vac_comm
#print axioms LinIsing.UISDC.RealSpin.CAR.System.adj_vac_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.adj_vac_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.block_act"
#check @LinIsing.UISDC.RealSpin.CAR.System.block_act
#print axioms LinIsing.UISDC.RealSpin.CAR.System.block_act
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.block_act"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.block_comm"
#check @LinIsing.UISDC.RealSpin.CAR.System.block_comm
#print axioms LinIsing.UISDC.RealSpin.CAR.System.block_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.block_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.block_idem"
#check @LinIsing.UISDC.RealSpin.CAR.System.block_idem
#print axioms LinIsing.UISDC.RealSpin.CAR.System.block_idem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.block_idem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.block_vac"
#check @LinIsing.UISDC.RealSpin.CAR.System.block_vac
#print axioms LinIsing.UISDC.RealSpin.CAR.System.block_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.block_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.first_full"
#check @LinIsing.UISDC.RealSpin.CAR.System.first_full
#print axioms LinIsing.UISDC.RealSpin.CAR.System.first_full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.first_full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.first_vac"
#check @LinIsing.UISDC.RealSpin.CAR.System.first_vac
#print axioms LinIsing.UISDC.RealSpin.CAR.System.first_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.first_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.fixes"
#check @LinIsing.UISDC.RealSpin.CAR.System.fixes
#print axioms LinIsing.UISDC.RealSpin.CAR.System.fixes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.fixes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.kill"
#check @LinIsing.UISDC.RealSpin.CAR.System.kill
#print axioms LinIsing.UISDC.RealSpin.CAR.System.kill
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.kill"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.kill_adj"
#check @LinIsing.UISDC.RealSpin.CAR.System.kill_adj
#print axioms LinIsing.UISDC.RealSpin.CAR.System.kill_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.kill_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.last_full"
#check @LinIsing.UISDC.RealSpin.CAR.System.last_full
#print axioms LinIsing.UISDC.RealSpin.CAR.System.last_full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.last_full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.localCAR"
#check @LinIsing.UISDC.RealSpin.CAR.System.localCAR
#print axioms LinIsing.UISDC.RealSpin.CAR.System.localCAR
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.localCAR"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.localδ"
#check @LinIsing.UISDC.RealSpin.CAR.System.localδ
#print axioms LinIsing.UISDC.RealSpin.CAR.System.localδ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.localδ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.mixed"
#check @LinIsing.UISDC.RealSpin.CAR.System.mixed
#print axioms LinIsing.UISDC.RealSpin.CAR.System.mixed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.mixed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.nilp"
#check @LinIsing.UISDC.RealSpin.CAR.System.nilp
#print axioms LinIsing.UISDC.RealSpin.CAR.System.nilp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.nilp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.resolution"
#check @LinIsing.UISDC.RealSpin.CAR.System.resolution
#print axioms LinIsing.UISDC.RealSpin.CAR.System.resolution
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.resolution"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.skew"
#check @LinIsing.UISDC.RealSpin.CAR.System.skew
#print axioms LinIsing.UISDC.RealSpin.CAR.System.skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.split"
#check @LinIsing.UISDC.RealSpin.CAR.System.split
#print axioms LinIsing.UISDC.RealSpin.CAR.System.split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.sub_vac"
#check @LinIsing.UISDC.RealSpin.CAR.System.sub_vac
#print axioms LinIsing.UISDC.RealSpin.CAR.System.sub_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.sub_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.tr_cons"
#check @LinIsing.UISDC.RealSpin.CAR.System.tr_cons
#print axioms LinIsing.UISDC.RealSpin.CAR.System.tr_cons
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.tr_cons"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.tr_sector"
#check @LinIsing.UISDC.RealSpin.CAR.System.tr_sector
#print axioms LinIsing.UISDC.RealSpin.CAR.System.tr_sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.tr_sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.tr_vac"
#check @LinIsing.UISDC.RealSpin.CAR.System.tr_vac
#print axioms LinIsing.UISDC.RealSpin.CAR.System.tr_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.tr_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.unit_tr"
#check @LinIsing.UISDC.RealSpin.CAR.System.unit_tr
#print axioms LinIsing.UISDC.RealSpin.CAR.System.unit_tr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.unit_tr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.vac_comm"
#check @LinIsing.UISDC.RealSpin.CAR.System.vac_comm
#print axioms LinIsing.UISDC.RealSpin.CAR.System.vac_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.vac_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.vac_idem"
#check @LinIsing.UISDC.RealSpin.CAR.System.vac_idem
#print axioms LinIsing.UISDC.RealSpin.CAR.System.vac_idem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.vac_idem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.System.vac_self"
#check @LinIsing.UISDC.RealSpin.CAR.System.vac_self
#print axioms LinIsing.UISDC.RealSpin.CAR.System.vac_self
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.System.vac_self"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.action_mk"
#check @LinIsing.UISDC.RealSpin.CAR.action_mk
#print axioms LinIsing.UISDC.RealSpin.CAR.action_mk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.action_mk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.adjoint"
#check @LinIsing.UISDC.RealSpin.CAR.adjoint
#print axioms LinIsing.UISDC.RealSpin.CAR.adjoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.adjoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.back"
#check @LinIsing.UISDC.RealSpin.CAR.back
#print axioms LinIsing.UISDC.RealSpin.CAR.back
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.back"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.back_adjoint"
#check @LinIsing.UISDC.RealSpin.CAR.back_adjoint
#print axioms LinIsing.UISDC.RealSpin.CAR.back_adjoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.back_adjoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.back_succ"
#check @LinIsing.UISDC.RealSpin.CAR.back_succ
#print axioms LinIsing.UISDC.RealSpin.CAR.back_succ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.back_succ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.block"
#check @LinIsing.UISDC.RealSpin.CAR.block
#print axioms LinIsing.UISDC.RealSpin.CAR.block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.block_self"
#check @LinIsing.UISDC.RealSpin.CAR.block_self
#print axioms LinIsing.UISDC.RealSpin.CAR.block_self
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.block_self"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.bogoliubov"
#check @LinIsing.UISDC.RealSpin.CAR.bogoliubov
#print axioms LinIsing.UISDC.RealSpin.CAR.bogoliubov
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.bogoliubov"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.coeff"
#check @LinIsing.UISDC.RealSpin.CAR.coeff
#print axioms LinIsing.UISDC.RealSpin.CAR.coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.coeff_modes"
#check @LinIsing.UISDC.RealSpin.CAR.coeff_modes
#print axioms LinIsing.UISDC.RealSpin.CAR.coeff_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.coeff_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.coeff_norm"
#check @LinIsing.UISDC.RealSpin.CAR.coeff_norm
#print axioms LinIsing.UISDC.RealSpin.CAR.coeff_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.coeff_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.expansion"
#check @LinIsing.UISDC.RealSpin.CAR.expansion
#print axioms LinIsing.UISDC.RealSpin.CAR.expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.fixed_by_vac"
#check @LinIsing.UISDC.RealSpin.CAR.fixed_by_vac
#print axioms LinIsing.UISDC.RealSpin.CAR.fixed_by_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.fixed_by_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.front"
#check @LinIsing.UISDC.RealSpin.CAR.front
#print axioms LinIsing.UISDC.RealSpin.CAR.front
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.front"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.front_succ"
#check @LinIsing.UISDC.RealSpin.CAR.front_succ
#print axioms LinIsing.UISDC.RealSpin.CAR.front_succ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.front_succ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.mixed_rank_one"
#check @LinIsing.UISDC.RealSpin.CAR.mixed_rank_one
#print axioms LinIsing.UISDC.RealSpin.CAR.mixed_rank_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.mixed_rank_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.move_back"
#check @LinIsing.UISDC.RealSpin.CAR.move_back
#print axioms LinIsing.UISDC.RealSpin.CAR.move_back
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.move_back"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.move_left"
#check @LinIsing.UISDC.RealSpin.CAR.move_left
#print axioms LinIsing.UISDC.RealSpin.CAR.move_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.move_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.overlap"
#check @LinIsing.UISDC.RealSpin.CAR.overlap
#print axioms LinIsing.UISDC.RealSpin.CAR.overlap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.overlap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.overlap_det"
#check @LinIsing.UISDC.RealSpin.CAR.overlap_det
#print axioms LinIsing.UISDC.RealSpin.CAR.overlap_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.overlap_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.parity_trace"
#check @LinIsing.UISDC.RealSpin.CAR.parity_trace
#print axioms LinIsing.UISDC.RealSpin.CAR.parity_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.parity_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.parity_vacuum"
#check @LinIsing.UISDC.RealSpin.CAR.parity_vacuum
#print axioms LinIsing.UISDC.RealSpin.CAR.parity_vacuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.parity_vacuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.rank_one_sandwich"
#check @LinIsing.UISDC.RealSpin.CAR.rank_one_sandwich
#print axioms LinIsing.UISDC.RealSpin.CAR.rank_one_sandwich
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.rank_one_sandwich"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.replace_on_left"
#check @LinIsing.UISDC.RealSpin.CAR.replace_on_left
#print axioms LinIsing.UISDC.RealSpin.CAR.replace_on_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.replace_on_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.rotate"
#check @LinIsing.UISDC.RealSpin.CAR.rotate
#print axioms LinIsing.UISDC.RealSpin.CAR.rotate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.rotate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.rotate_adjoint"
#check @LinIsing.UISDC.RealSpin.CAR.rotate_adjoint
#print axioms LinIsing.UISDC.RealSpin.CAR.rotate_adjoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.rotate_adjoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.rotate_cross"
#check @LinIsing.UISDC.RealSpin.CAR.rotate_cross
#print axioms LinIsing.UISDC.RealSpin.CAR.rotate_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.rotate_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.rotate_odd"
#check @LinIsing.UISDC.RealSpin.CAR.rotate_odd
#print axioms LinIsing.UISDC.RealSpin.CAR.rotate_odd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.rotate_odd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.sector"
#check @LinIsing.UISDC.RealSpin.CAR.sector
#print axioms LinIsing.UISDC.RealSpin.CAR.sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.selfadjoint_action"
#check @LinIsing.UISDC.RealSpin.CAR.selfadjoint_action
#print axioms LinIsing.UISDC.RealSpin.CAR.selfadjoint_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.selfadjoint_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.skip_succ"
#check @LinIsing.UISDC.RealSpin.CAR.skip_succ
#print axioms LinIsing.UISDC.RealSpin.CAR.skip_succ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.skip_succ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.solve_cross"
#check @LinIsing.UISDC.RealSpin.CAR.solve_cross
#print axioms LinIsing.UISDC.RealSpin.CAR.solve_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.solve_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.tr_complement"
#check @LinIsing.UISDC.RealSpin.CAR.tr_complement
#print axioms LinIsing.UISDC.RealSpin.CAR.tr_complement
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.tr_complement"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.trace_contract"
#check @LinIsing.UISDC.RealSpin.CAR.trace_contract
#print axioms LinIsing.UISDC.RealSpin.CAR.trace_contract
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.trace_contract"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.trace_contract_exact"
#check @LinIsing.UISDC.RealSpin.CAR.trace_contract_exact
#print axioms LinIsing.UISDC.RealSpin.CAR.trace_contract_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.trace_contract_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.trace_product"
#check @LinIsing.UISDC.RealSpin.CAR.trace_product
#print axioms LinIsing.UISDC.RealSpin.CAR.trace_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.trace_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.trace_square"
#check @LinIsing.UISDC.RealSpin.CAR.trace_square
#print axioms LinIsing.UISDC.RealSpin.CAR.trace_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.trace_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.trace_step"
#check @LinIsing.UISDC.RealSpin.CAR.trace_step
#print axioms LinIsing.UISDC.RealSpin.CAR.trace_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.trace_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.vacuum"
#check @LinIsing.UISDC.RealSpin.CAR.vacuum
#print axioms LinIsing.UISDC.RealSpin.CAR.vacuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.vacuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.vacuum_cons"
#check @LinIsing.UISDC.RealSpin.CAR.vacuum_cons
#print axioms LinIsing.UISDC.RealSpin.CAR.vacuum_cons
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.vacuum_cons"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.vacuum_nil"
#check @LinIsing.UISDC.RealSpin.CAR.vacuum_nil
#print axioms LinIsing.UISDC.RealSpin.CAR.vacuum_nil
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.vacuum_nil"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.weights"
#check @LinIsing.UISDC.RealSpin.CAR.weights
#print axioms LinIsing.UISDC.RealSpin.CAR.weights
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.weights"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.word"
#check @LinIsing.UISDC.RealSpin.CAR.word
#print axioms LinIsing.UISDC.RealSpin.CAR.word
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.word"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.word_adjoint_commute"
#check @LinIsing.UISDC.RealSpin.CAR.word_adjoint_commute
#print axioms LinIsing.UISDC.RealSpin.CAR.word_adjoint_commute
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.word_adjoint_commute"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.word_commute"
#check @LinIsing.UISDC.RealSpin.CAR.word_commute
#print axioms LinIsing.UISDC.RealSpin.CAR.word_commute
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.word_commute"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.word_cons"
#check @LinIsing.UISDC.RealSpin.CAR.word_cons
#print axioms LinIsing.UISDC.RealSpin.CAR.word_cons
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.word_cons"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.CAR.word_nil"
#check @LinIsing.UISDC.RealSpin.CAR.word_nil
#print axioms LinIsing.UISDC.RealSpin.CAR.word_nil
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.CAR.word_nil"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.coeff"
#check @LinIsing.UISDC.RealSpin.Cauchy.coeff
#print axioms LinIsing.UISDC.RealSpin.Cauchy.coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.coeff_row"
#check @LinIsing.UISDC.RealSpin.Cauchy.coeff_row
#print axioms LinIsing.UISDC.RealSpin.Cauchy.coeff_row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.coeff_row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.cross"
#check @LinIsing.UISDC.RealSpin.Cauchy.cross
#print axioms LinIsing.UISDC.RealSpin.Cauchy.cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.crossRev"
#check @LinIsing.UISDC.RealSpin.Cauchy.crossRev
#print axioms LinIsing.UISDC.RealSpin.Cauchy.crossRev
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.crossRev"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.crossRev_step"
#check @LinIsing.UISDC.RealSpin.Cauchy.crossRev_step
#print axioms LinIsing.UISDC.RealSpin.Cauchy.crossRev_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.crossRev_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.cross_nonzero"
#check @LinIsing.UISDC.RealSpin.Cauchy.cross_nonzero
#print axioms LinIsing.UISDC.RealSpin.Cauchy.cross_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.cross_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.cross_self"
#check @LinIsing.UISDC.RealSpin.Cauchy.cross_self
#print axioms LinIsing.UISDC.RealSpin.Cauchy.cross_self
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.cross_self"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.cross_step"
#check @LinIsing.UISDC.RealSpin.Cauchy.cross_step
#print axioms LinIsing.UISDC.RealSpin.Cauchy.cross_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.cross_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.cross_swap"
#check @LinIsing.UISDC.RealSpin.Cauchy.cross_swap
#print axioms LinIsing.UISDC.RealSpin.Cauchy.cross_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.cross_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.den"
#check @LinIsing.UISDC.RealSpin.Cauchy.den
#print axioms LinIsing.UISDC.RealSpin.Cauchy.den
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.den"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.diag"
#check @LinIsing.UISDC.RealSpin.Cauchy.diag
#print axioms LinIsing.UISDC.RealSpin.Cauchy.diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.down"
#check @LinIsing.UISDC.RealSpin.Cauchy.down
#print axioms LinIsing.UISDC.RealSpin.Cauchy.down
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.down"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.formula"
#check @LinIsing.UISDC.RealSpin.Cauchy.formula
#print axioms LinIsing.UISDC.RealSpin.Cauchy.formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.interp"
#check @LinIsing.UISDC.RealSpin.Cauchy.interp
#print axioms LinIsing.UISDC.RealSpin.Cauchy.interp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.interp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.inv_pivot"
#check @LinIsing.UISDC.RealSpin.Cauchy.inv_pivot
#print axioms LinIsing.UISDC.RealSpin.Cauchy.inv_pivot
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.inv_pivot"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.inverse_row"
#check @LinIsing.UISDC.RealSpin.Cauchy.inverse_row
#print axioms LinIsing.UISDC.RealSpin.Cauchy.inverse_row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.inverse_row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.mat"
#check @LinIsing.UISDC.RealSpin.Cauchy.mat
#print axioms LinIsing.UISDC.RealSpin.Cauchy.mat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.mat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node"
#check @LinIsing.UISDC.RealSpin.Cauchy.node
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node_ne"
#check @LinIsing.UISDC.RealSpin.Cauchy.node_ne
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node_ratio"
#check @LinIsing.UISDC.RealSpin.Cauchy.node_ratio
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node_slope"
#check @LinIsing.UISDC.RealSpin.Cauchy.node_slope
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node_slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node_slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node_test"
#check @LinIsing.UISDC.RealSpin.Cauchy.node_test
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node_test
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node_test"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.node_unique"
#check @LinIsing.UISDC.RealSpin.Cauchy.node_unique
#print axioms LinIsing.UISDC.RealSpin.Cauchy.node_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.node_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.nonsingular"
#check @LinIsing.UISDC.RealSpin.Cauchy.nonsingular
#print axioms LinIsing.UISDC.RealSpin.Cauchy.nonsingular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.nonsingular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.paired_pivot"
#check @LinIsing.UISDC.RealSpin.Cauchy.paired_pivot
#print axioms LinIsing.UISDC.RealSpin.Cauchy.paired_pivot
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.paired_pivot"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.pairs"
#check @LinIsing.UISDC.RealSpin.Cauchy.pairs
#print axioms LinIsing.UISDC.RealSpin.Cauchy.pairs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.pairs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.pairs_ne"
#check @LinIsing.UISDC.RealSpin.Cauchy.pairs_ne
#print axioms LinIsing.UISDC.RealSpin.Cauchy.pairs_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.pairs_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.polarize"
#check @LinIsing.UISDC.RealSpin.Cauchy.polarize
#print axioms LinIsing.UISDC.RealSpin.Cauchy.polarize
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.polarize"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.ratio"
#check @LinIsing.UISDC.RealSpin.Cauchy.ratio
#print axioms LinIsing.UISDC.RealSpin.Cauchy.ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.reciprocal"
#check @LinIsing.UISDC.RealSpin.Cauchy.reciprocal
#print axioms LinIsing.UISDC.RealSpin.Cauchy.reciprocal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.reciprocal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.rev"
#check @LinIsing.UISDC.RealSpin.Cauchy.rev
#print axioms LinIsing.UISDC.RealSpin.Cauchy.rev
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.rev"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.scaled"
#check @LinIsing.UISDC.RealSpin.Cauchy.scaled
#print axioms LinIsing.UISDC.RealSpin.Cauchy.scaled
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.scaled"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.slope"
#check @LinIsing.UISDC.RealSpin.Cauchy.slope
#print axioms LinIsing.UISDC.RealSpin.Cauchy.slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.step"
#check @LinIsing.UISDC.RealSpin.Cauchy.step
#print axioms LinIsing.UISDC.RealSpin.Cauchy.step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.step'"
#check @LinIsing.UISDC.RealSpin.Cauchy.step'
#print axioms LinIsing.UISDC.RealSpin.Cauchy.step'
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.step'"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.up"
#check @LinIsing.UISDC.RealSpin.Cauchy.up
#print axioms LinIsing.UISDC.RealSpin.Cauchy.up
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.up"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.value"
#check @LinIsing.UISDC.RealSpin.Cauchy.value
#print axioms LinIsing.UISDC.RealSpin.Cauchy.value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Cauchy.value_slope"
#check @LinIsing.UISDC.RealSpin.Cauchy.value_slope
#print axioms LinIsing.UISDC.RealSpin.Cauchy.value_slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Cauchy.value_slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.A"
#check @LinIsing.UISDC.RealSpin.Curve.A
#print axioms LinIsing.UISDC.RealSpin.Curve.A
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.A"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.AB"
#check @LinIsing.UISDC.RealSpin.Curve.AB
#print axioms LinIsing.UISDC.RealSpin.Curve.AB
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.AB"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.A_pos"
#check @LinIsing.UISDC.RealSpin.Curve.A_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.A_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.A_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.B"
#check @LinIsing.UISDC.RealSpin.Curve.B
#print axioms LinIsing.UISDC.RealSpin.Curve.B
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.B"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.B_pos"
#check @LinIsing.UISDC.RealSpin.Curve.B_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.B_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.B_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.C"
#check @LinIsing.UISDC.RealSpin.Curve.C
#print axioms LinIsing.UISDC.RealSpin.Curve.C
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.C"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.CD"
#check @LinIsing.UISDC.RealSpin.Curve.CD
#print axioms LinIsing.UISDC.RealSpin.Curve.CD
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.CD"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.C_pos"
#check @LinIsing.UISDC.RealSpin.Curve.C_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.C_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.C_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.D"
#check @LinIsing.UISDC.RealSpin.Curve.D
#print axioms LinIsing.UISDC.RealSpin.Curve.D
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.D"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.D_pos"
#check @LinIsing.UISDC.RealSpin.Curve.D_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.D_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.D_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E"
#check @LinIsing.UISDC.RealSpin.Curve.E
#print axioms LinIsing.UISDC.RealSpin.Curve.E
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_align"
#check @LinIsing.UISDC.RealSpin.Curve.E_align
#print axioms LinIsing.UISDC.RealSpin.Curve.E_align
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_align"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_conj_align"
#check @LinIsing.UISDC.RealSpin.Curve.E_conj_align
#print axioms LinIsing.UISDC.RealSpin.Curve.E_conj_align
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_conj_align"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_exp"
#check @LinIsing.UISDC.RealSpin.Curve.E_exp
#print axioms LinIsing.UISDC.RealSpin.Curve.E_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_sq"
#check @LinIsing.UISDC.RealSpin.Curve.E_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.E_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_star"
#check @LinIsing.UISDC.RealSpin.Curve.E_star
#print axioms LinIsing.UISDC.RealSpin.Curve.E_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.E_unit"
#check @LinIsing.UISDC.RealSpin.Curve.E_unit
#print axioms LinIsing.UISDC.RealSpin.Curve.E_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.E_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.F"
#check @LinIsing.UISDC.RealSpin.Curve.F
#print axioms LinIsing.UISDC.RealSpin.Curve.F
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.F"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan"
#check @LinIsing.UISDC.RealSpin.Curve.Fan
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.A"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.A
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.A
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.A"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.AA_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.AA_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.AA_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.AA_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.AB"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.AB
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.AB
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.AB"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.A_split"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.A_split
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.A_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.A_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.B"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.B
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.B
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.B"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.CC"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.CC
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.CC
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.CC"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.DC"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.DC
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.DC
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.DC"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.K_rest"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.K_rest
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.K_rest
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.K_rest"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.K_switch"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.K_switch
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.K_switch
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.K_switch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Kcancel"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Kcancel
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Kcancel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Kcancel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Kp"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Kp
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Kp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Kp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Kp_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Kp_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Kp_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Kp_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Kt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Kt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Kt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Kt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Kt_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Kt_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Kt_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Kt_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Ktail"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Ktail
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Ktail
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Ktail"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PA_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PA_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PA_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PA_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP_cross"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP_diag"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP_diag
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP_diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP_diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PP_split"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PP_split
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PP_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PP_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PQ"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PQ
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.PQ_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.PQ_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.PQ_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.PQ_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.P_split"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.P_split
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.P_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.P_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.QQ"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.QQ
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.QQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.QQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.QQ_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.QQ_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.QQ_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.QQ_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Rs"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Rs
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Rs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Rs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Rt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Rt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Rt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Rt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.W"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.W
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.W_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.W_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.W_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.W_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.W_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.W_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.W_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.W_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.W_sqrt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.W_sqrt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.W_sqrt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.W_sqrt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.W_switch"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.W_switch
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.W_switch
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.W_switch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Ws"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Ws
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Ws
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Ws"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Ws_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Ws_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Ws_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Ws_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Wt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Wt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Wt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Wt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Wt_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Wt_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Wt_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Wt_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Wtail"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Wtail
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Wtail
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Wtail"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_0"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_0
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_0
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_0"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_E"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_E
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_E
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_E"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_nonzero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_nonzero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.X_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.X_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.X_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.X_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Y"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Y
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Y
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Y"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Y_nonzero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Y_nonzero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Y_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Y_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.Y_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.Y_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.Y_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.Y_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ai"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ai
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ai
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ai"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ainj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ainj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ainj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ainj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.amp"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.amp
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.amp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.amp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.amp_mul"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.amp_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.amp_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.amp_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.amp_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.amp_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.amp_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.amp_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.amplitude_neg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.amplitude_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.amplitude_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.amplitude_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.aneg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.aneg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.aneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.aneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.angleA_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.angleA_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.angleA_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.angleA_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.angle_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.angle_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.angle_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.angle_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.anti"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.anti
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.anti
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.anti"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.anti_mul"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.anti_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.anti_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.anti_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.baseWeight"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.baseWeight
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.baseWeight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.baseWeight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.binj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.binj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.binj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.binj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.block"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.block
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.block_entry"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.block_entry
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.block_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.block_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.block_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.block_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.block_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.block_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.both_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.both_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.both_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.both_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.c_exact"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.c_exact
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.c_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.c_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.col"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.col
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.col
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.col"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.col_support"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.col_support
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.col_support
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.col_support"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.collective"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.collective
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.collective
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.collective"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.collective_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.collective_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.collective_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.collective_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.common"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.common
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.common
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.common"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.corr_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.corr_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.corr_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.corr_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.correct_parity"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.correct_parity
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.correct_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.correct_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.corrected_row"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.corrected_row
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.corrected_row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.corrected_row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.cosA"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.cosA
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.cosA
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.cosA"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.cosP"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.cosP
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.cosP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.cosP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.cos_l"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.cos_l
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.cos_l
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.cos_l"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.cos_r"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.cos_r
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.cos_r
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.cos_r"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.cos_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.cos_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.cos_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.cos_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.dMat"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.dMat
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.dMat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.dMat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.dMat_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.dMat_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.dMat_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.dMat_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.d_exact"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.d_exact
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.d_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.d_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.det_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.det_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.det_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.det_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.diag_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.diag_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.diag_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.diag_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.diag_side"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.diag_side
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.diag_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.diag_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.diagonalI"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.diagonalI
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.diagonalI
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.diagonalI"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.diagonalP"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.diagonalP
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.diagonalP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.diagonalP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.dispersion"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.dispersion
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.dispersion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.dispersion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.eta_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.eta_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.eta_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.eta_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.even_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.even_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.even_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.even_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.extend"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.extend
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.extend
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.extend"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.fourth_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.fourth_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.fourth_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.fourth_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.fs"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.fs
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.fs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.fs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.fs_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.fs_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.fs_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.fs_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.fs_sq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.fs_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.fs_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.fs_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ft"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ft
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ft
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ft"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ft_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ft_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ft_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ft_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ft_sq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ft_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ft_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ft_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ha"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ha
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ha
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ha"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.half"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.half
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.hp"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.hp
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.hp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.hp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.imag"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.imag
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.imag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.imag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.interior"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.interior
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.interior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.interior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.inv_cos_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.inv_cos_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.inv_cos_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.inv_cos_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.kernel_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.kernel_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.kernel_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.kernel_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.l"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.l
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.l
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.l"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.leg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.leg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.leg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.leg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.linj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.linj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.linj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.linj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.lneg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.lneg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.lneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.lneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.log_corr_formula"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.log_corr_formula
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.log_corr_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.log_corr_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.lr_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.lr_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.lr_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.lr_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.lzero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.lzero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.lzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.lzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mix_coeff"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mix_coeff
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mix_coeff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mix_coeff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mix_half_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mix_half_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mix_half_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mix_half_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mixedRest"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mixedRest
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mixedRest
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mixedRest"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mixed_extract"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mixed_extract
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mixed_extract
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mixed_extract"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mixing_identity"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mixing_identity
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mixing_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mixing_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.mixing_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.mixing_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.mixing_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.mixing_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.neg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.neg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.node_formula"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.node_formula
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.node_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.node_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.node_transformed"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.node_transformed
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.node_transformed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.node_transformed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.nonsingular"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.nonsingular
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.nonsingular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.nonsingular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.normalized_det"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.normalized_det
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.normalized_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.normalized_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.odd_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.odd_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.odd_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.odd_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.pX"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.pX
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.pX
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.pX"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.pair_cross"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.pair_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.pair_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.pair_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.physB"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.physB
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.physB
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.physB"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.physB_det"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.physB_det
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.physB_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.physB_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.pi"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.pi
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.point_pref"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.point_pref
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.point_pref
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.point_pref"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.points"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.points
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.points
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.points"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.positiveTerm"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.positiveTerm
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.positiveTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.positiveTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.pref_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.pref_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.pref_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.pref_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.prefactor"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.prefactor
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.prefactor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.prefactor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.prod_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.prod_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.prod_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.prod_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.prod_rx"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.prod_rx
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.prod_rx
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.prod_rx"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.r"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.r
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.r
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.r"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.raProd_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.raProd_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.raProd_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.raProd_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_function"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_function
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_function
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_function"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_mem"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_mem
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_rev"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_rev
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_rev
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_rev"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ra_small"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ra_small
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ra_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ra_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ratio_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ratio_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ratio_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ratio_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.reduced"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.reduced
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.reduced
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.reduced"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_mul"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.reduced_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.reduced_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.reduced_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.reduced_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_small"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.reduced_small
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.reduced_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.reduced_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.refB"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.refB
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.refB
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.refB"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.refB_det"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.refB_det
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.refB_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.refB_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.reference"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.reference
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.reference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.reference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rest"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rest
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rest
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rest"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.restProd"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.restProd
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.restProd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.restProd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rest_card"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rest_card
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rest_card
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rest_card"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rest_even"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rest_even
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rest_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rest_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rest_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rest_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rest_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rest_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rest_rt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rest_rt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rest_rt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rest_rt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.revQ_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.revQ_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.revQ_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.revQ_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rev_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rev_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rev_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rev_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rev_rx"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rev_rx
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rev_rx
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rev_rx"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rev_signed"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rev_signed
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rev_signed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rev_signed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rev_true"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rev_true
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rev_true
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rev_true"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rinj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rinj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rinj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rinj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rneg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rneg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotL"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotL
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotL
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotL"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotR"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotR
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotR
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotR"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotateBlocks"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotateBlocks
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotateBlocks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotateBlocks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotate_det"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotate_det
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotate_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotate_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotate_expand"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotate_expand
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotate_expand
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotate_expand"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rotationDet"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rotationDet
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rotationDet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rotationDet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.row"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.row
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.row_mul"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.row_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.row_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.row_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.row_support"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.row_support
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.row_support
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.row_support"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rp"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rp
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rp_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rp_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rp_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rp_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rp_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rp_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rp_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rp_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rp_rev"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rp_rev
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rp_rev
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rp_rev"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rp_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rp_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rp_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rp_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rpr"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rpr
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rpr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rpr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt_function"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt_function
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt_function
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt_function"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt_rp"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt_rp
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt_rp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt_rp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt_small"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt_small
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rt_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rt_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rt_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rt_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rx"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rx
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rx
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rx"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rx_common"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rx_common
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rx_common
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rx_common"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rx_inj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rx_inj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rx_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rx_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rx_ry_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rx_ry_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rx_ry_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rx_ry_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rx_zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rx_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rx_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rx_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ry"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ry
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.ry_inj"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.ry_inj
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.ry_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.ry_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.rzero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.rzero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.rzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.rzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.scale_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.scale_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.scale_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.scale_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.scale_mul"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.scale_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.scale_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.scale_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.scale_pos"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.scale_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.scale_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.scale_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.scale_switch"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.scale_switch
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.scale_switch
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.scale_switch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.selfRest"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.selfRest
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.selfRest
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.selfRest"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.self_extract"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.self_extract
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.self_extract
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.self_extract"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.side_pair"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.side_pair
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.side_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.side_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.side_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.side_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.side_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.side_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.signedTerm"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.signedTerm
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.signedTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.signedTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.signed_low"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.signed_low
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.signed_low
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.signed_low"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.skew"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.skew
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.skew_eq"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.skew_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.skew_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.skew_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.split_prod"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.split_prod
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.split_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.split_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.split_sum"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.split_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.split_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.split_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.summand"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.summand
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.summand
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.summand"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.summand_neg"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.summand_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.summand_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.summand_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.theta_ne"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.theta_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.theta_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.theta_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.two_pref"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.two_pref
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.two_pref
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.two_pref"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.vacuumScale"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.vacuumScale
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.vacuumScale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.vacuumScale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.vacuum_switch"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.vacuum_switch
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.vacuum_switch
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.vacuum_switch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.wave_off"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.wave_off
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.wave_off
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.wave_off"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.wave_on"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.wave_on
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.wave_on
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.wave_on"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.weight_off"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.weight_off
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.weight_off
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.weight_off"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.weight_on"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.weight_on
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.weight_on
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.weight_on"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.weighted_scale"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.weighted_scale
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.weighted_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.weighted_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.wt_positive"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.wt_positive
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.wt_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.wt_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.z"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.z
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.z_inv"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.z_inv
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.z_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.z_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.zero"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.zero
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Fan.zero_product"
#check @LinIsing.UISDC.RealSpin.Curve.Fan.zero_product
#print axioms LinIsing.UISDC.RealSpin.Curve.Fan.zero_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Fan.zero_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.G"
#check @LinIsing.UISDC.RealSpin.Curve.G
#print axioms LinIsing.UISDC.RealSpin.Curve.G
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.G"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.H"
#check @LinIsing.UISDC.RealSpin.Curve.H
#print axioms LinIsing.UISDC.RealSpin.Curve.H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.J"
#check @LinIsing.UISDC.RealSpin.Curve.J
#print axioms LinIsing.UISDC.RealSpin.Curve.J
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.J"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.L"
#check @LinIsing.UISDC.RealSpin.Curve.L
#print axioms LinIsing.UISDC.RealSpin.Curve.L
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.L"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.LR"
#check @LinIsing.UISDC.RealSpin.Curve.LR
#print axioms LinIsing.UISDC.RealSpin.Curve.LR
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.LR"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.L_factor"
#check @LinIsing.UISDC.RealSpin.Curve.L_factor
#print axioms LinIsing.UISDC.RealSpin.Curve.L_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.L_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Ldiff"
#check @LinIsing.UISDC.RealSpin.Curve.Ldiff
#print axioms LinIsing.UISDC.RealSpin.Curve.Ldiff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Ldiff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.R"
#check @LinIsing.UISDC.RealSpin.Curve.R
#print axioms LinIsing.UISDC.RealSpin.Curve.R
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.R"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.R_cont"
#check @LinIsing.UISDC.RealSpin.Curve.R_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.R_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.R_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.R_deriv"
#check @LinIsing.UISDC.RealSpin.Curve.R_deriv
#print axioms LinIsing.UISDC.RealSpin.Curve.R_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.R_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.R_ends"
#check @LinIsing.UISDC.RealSpin.Curve.R_ends
#print axioms LinIsing.UISDC.RealSpin.Curve.R_ends
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.R_ends"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.R_factor"
#check @LinIsing.UISDC.RealSpin.Curve.R_factor
#print axioms LinIsing.UISDC.RealSpin.Curve.R_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.R_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Rdiff"
#check @LinIsing.UISDC.RealSpin.Curve.Rdiff
#print axioms LinIsing.UISDC.RealSpin.Curve.Rdiff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Rdiff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U"
#check @LinIsing.UISDC.RealSpin.Curve.U
#print axioms LinIsing.UISDC.RealSpin.Curve.U
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.UV_unit"
#check @LinIsing.UISDC.RealSpin.Curve.UV_unit
#print axioms LinIsing.UISDC.RealSpin.Curve.UV_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.UV_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U_congr"
#check @LinIsing.UISDC.RealSpin.Curve.U_congr
#print axioms LinIsing.UISDC.RealSpin.Curve.U_congr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U_congr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U_endpoint"
#check @LinIsing.UISDC.RealSpin.Curve.U_endpoint
#print axioms LinIsing.UISDC.RealSpin.Curve.U_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U_neg"
#check @LinIsing.UISDC.RealSpin.Curve.U_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.U_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U_pos"
#check @LinIsing.UISDC.RealSpin.Curve.U_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.U_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.U_sq"
#check @LinIsing.UISDC.RealSpin.Curve.U_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.U_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.U_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.V"
#check @LinIsing.UISDC.RealSpin.Curve.V
#print axioms LinIsing.UISDC.RealSpin.Curve.V
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.V"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.V_sq"
#check @LinIsing.UISDC.RealSpin.Curve.V_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.V_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.V_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Vc"
#check @LinIsing.UISDC.RealSpin.Curve.Vc
#print axioms LinIsing.UISDC.RealSpin.Curve.Vc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Vc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.Vs"
#check @LinIsing.UISDC.RealSpin.Curve.Vs
#print axioms LinIsing.UISDC.RealSpin.Curve.Vs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.Vs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.W_cont"
#check @LinIsing.UISDC.RealSpin.Curve.W_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.W_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.W_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.W_eq"
#check @LinIsing.UISDC.RealSpin.Curve.W_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.W_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.W_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.aAngle"
#check @LinIsing.UISDC.RealSpin.Curve.aAngle
#print axioms LinIsing.UISDC.RealSpin.Curve.aAngle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.aAngle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.a_inj"
#check @LinIsing.UISDC.RealSpin.Curve.a_inj
#print axioms LinIsing.UISDC.RealSpin.Curve.a_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.a_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.a_pair"
#check @LinIsing.UISDC.RealSpin.Curve.a_pair
#print axioms LinIsing.UISDC.RealSpin.Curve.a_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.a_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.a_pow"
#check @LinIsing.UISDC.RealSpin.Curve.a_pow
#print axioms LinIsing.UISDC.RealSpin.Curve.a_pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.a_pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.all_widths"
#check @LinIsing.UISDC.RealSpin.Curve.all_widths
#print axioms LinIsing.UISDC.RealSpin.Curve.all_widths
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.all_widths"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.alpha"
#check @LinIsing.UISDC.RealSpin.Curve.alpha
#print axioms LinIsing.UISDC.RealSpin.Curve.alpha
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.alpha"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.alpha_nonreal"
#check @LinIsing.UISDC.RealSpin.Curve.alpha_nonreal
#print axioms LinIsing.UISDC.RealSpin.Curve.alpha_nonreal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.alpha_nonreal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.alpha_unit"
#check @LinIsing.UISDC.RealSpin.Curve.alpha_unit
#print axioms LinIsing.UISDC.RealSpin.Curve.alpha_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.alpha_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.angle"
#check @LinIsing.UISDC.RealSpin.Curve.angle
#print axioms LinIsing.UISDC.RealSpin.Curve.angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.angle_inj"
#check @LinIsing.UISDC.RealSpin.Curve.angle_inj
#print axioms LinIsing.UISDC.RealSpin.Curve.angle_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.angle_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.angle_pow"
#check @LinIsing.UISDC.RealSpin.Curve.angle_pow
#print axioms LinIsing.UISDC.RealSpin.Curve.angle_pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.angle_pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.antiGrid"
#check @LinIsing.UISDC.RealSpin.Curve.antiGrid
#print axioms LinIsing.UISDC.RealSpin.Curve.antiGrid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.antiGrid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.antiIndex"
#check @LinIsing.UISDC.RealSpin.Curve.antiIndex
#print axioms LinIsing.UISDC.RealSpin.Curve.antiIndex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.antiIndex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.anti_grid"
#check @LinIsing.UISDC.RealSpin.Curve.anti_grid
#print axioms LinIsing.UISDC.RealSpin.Curve.anti_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.anti_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.anti_small"
#check @LinIsing.UISDC.RealSpin.Curve.anti_small
#print axioms LinIsing.UISDC.RealSpin.Curve.anti_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.anti_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.axes_mass"
#check @LinIsing.UISDC.RealSpin.Curve.axes_mass
#print axioms LinIsing.UISDC.RealSpin.Curve.axes_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.axes_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.axis_high"
#check @LinIsing.UISDC.RealSpin.Curve.axis_high
#print axioms LinIsing.UISDC.RealSpin.Curve.axis_high
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.axis_high"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.axis_low"
#check @LinIsing.UISDC.RealSpin.Curve.axis_low
#print axioms LinIsing.UISDC.RealSpin.Curve.axis_low
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.axis_low"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.basis_entry"
#check @LinIsing.UISDC.RealSpin.Curve.basis_entry
#print axioms LinIsing.UISDC.RealSpin.Curve.basis_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.basis_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.beta_eq"
#check @LinIsing.UISDC.RealSpin.Curve.beta_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.beta_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.beta_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.beta_pos"
#check @LinIsing.UISDC.RealSpin.Curve.beta_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.beta_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.beta_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.bottom"
#check @LinIsing.UISDC.RealSpin.Curve.bottom
#print axioms LinIsing.UISDC.RealSpin.Curve.bottom
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.bottom"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.bottom_pos"
#check @LinIsing.UISDC.RealSpin.Curve.bottom_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.bottom_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.bottom_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.c"
#check @LinIsing.UISDC.RealSpin.Curve.c
#print axioms LinIsing.UISDC.RealSpin.Curve.c
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.c"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cReal"
#check @LinIsing.UISDC.RealSpin.Curve.cReal
#print axioms LinIsing.UISDC.RealSpin.Curve.cReal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cReal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.c_pi"
#check @LinIsing.UISDC.RealSpin.Curve.c_pi
#print axioms LinIsing.UISDC.RealSpin.Curve.c_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.c_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.c_real"
#check @LinIsing.UISDC.RealSpin.Curve.c_real
#print axioms LinIsing.UISDC.RealSpin.Curve.c_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.c_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.c_sq"
#check @LinIsing.UISDC.RealSpin.Curve.c_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.c_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.c_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.c_zero"
#check @LinIsing.UISDC.RealSpin.Curve.c_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.c_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.c_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cblock"
#check @LinIsing.UISDC.RealSpin.Curve.cblock
#print axioms LinIsing.UISDC.RealSpin.Curve.cblock
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cblock"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.corr"
#check @LinIsing.UISDC.RealSpin.Curve.corr
#print axioms LinIsing.UISDC.RealSpin.Curve.corr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.corr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.corr_fourth"
#check @LinIsing.UISDC.RealSpin.Curve.corr_fourth
#print axioms LinIsing.UISDC.RealSpin.Curve.corr_fourth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.corr_fourth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.corr_limit"
#check @LinIsing.UISDC.RealSpin.Curve.corr_limit
#print axioms LinIsing.UISDC.RealSpin.Curve.corr_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.corr_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cos_collision"
#check @LinIsing.UISDC.RealSpin.Curve.cos_collision
#print axioms LinIsing.UISDC.RealSpin.Curve.cos_collision
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cos_collision"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cos_opposite"
#check @LinIsing.UISDC.RealSpin.Curve.cos_opposite
#print axioms LinIsing.UISDC.RealSpin.Curve.cos_opposite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cos_opposite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.creal_eq"
#check @LinIsing.UISDC.RealSpin.Curve.creal_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.creal_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.creal_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cross_base"
#check @LinIsing.UISDC.RealSpin.Curve.cross_base
#print axioms LinIsing.UISDC.RealSpin.Curve.cross_base
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cross_base"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cross_pos"
#check @LinIsing.UISDC.RealSpin.Curve.cross_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.cross_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cross_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ctermF"
#check @LinIsing.UISDC.RealSpin.Curve.ctermF
#print axioms LinIsing.UISDC.RealSpin.Curve.ctermF
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ctermF"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ctermJ"
#check @LinIsing.UISDC.RealSpin.Curve.ctermJ
#print axioms LinIsing.UISDC.RealSpin.Curve.ctermJ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ctermJ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cylinder_readout"
#check @LinIsing.UISDC.RealSpin.Curve.cylinder_readout
#print axioms LinIsing.UISDC.RealSpin.Curve.cylinder_readout
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cylinder_readout"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.cylinder_spectrum"
#check @LinIsing.UISDC.RealSpin.Curve.cylinder_spectrum
#print axioms LinIsing.UISDC.RealSpin.Curve.cylinder_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.cylinder_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.dReal"
#check @LinIsing.UISDC.RealSpin.Curve.dReal
#print axioms LinIsing.UISDC.RealSpin.Curve.dReal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.dReal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.d_real"
#check @LinIsing.UISDC.RealSpin.Curve.d_real
#print axioms LinIsing.UISDC.RealSpin.Curve.d_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.d_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.d_ref"
#check @LinIsing.UISDC.RealSpin.Curve.d_ref
#print axioms LinIsing.UISDC.RealSpin.Curve.d_ref
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.d_ref"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.dblock"
#check @LinIsing.UISDC.RealSpin.Curve.dblock
#print axioms LinIsing.UISDC.RealSpin.Curve.dblock
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.dblock"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.density"
#check @LinIsing.UISDC.RealSpin.Curve.density
#print axioms LinIsing.UISDC.RealSpin.Curve.density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.diag_ne"
#check @LinIsing.UISDC.RealSpin.Curve.diag_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.diag_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.diag_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.diagonal_term"
#check @LinIsing.UISDC.RealSpin.Curve.diagonal_term
#print axioms LinIsing.UISDC.RealSpin.Curve.diagonal_term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.diagonal_term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.difference"
#check @LinIsing.UISDC.RealSpin.Curve.difference
#print axioms LinIsing.UISDC.RealSpin.Curve.difference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.difference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.dreal_eq"
#check @LinIsing.UISDC.RealSpin.Curve.dreal_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.dreal_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.dreal_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.dterm"
#check @LinIsing.UISDC.RealSpin.Curve.dterm
#print axioms LinIsing.UISDC.RealSpin.Curve.dterm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.dterm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ell"
#check @LinIsing.UISDC.RealSpin.Curve.ell
#print axioms LinIsing.UISDC.RealSpin.Curve.ell
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ell"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ell_pos"
#check @LinIsing.UISDC.RealSpin.Curve.ell_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.ell_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ell_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endFactor"
#check @LinIsing.UISDC.RealSpin.Curve.endFactor
#print axioms LinIsing.UISDC.RealSpin.Curve.endFactor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endFactor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endFactor_neg"
#check @LinIsing.UISDC.RealSpin.Curve.endFactor_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.endFactor_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endFactor_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endRad"
#check @LinIsing.UISDC.RealSpin.Curve.endRad
#print axioms LinIsing.UISDC.RealSpin.Curve.endRad
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endRad"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endSign"
#check @LinIsing.UISDC.RealSpin.Curve.endSign
#print axioms LinIsing.UISDC.RealSpin.Curve.endSign
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endSign"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.end_congr"
#check @LinIsing.UISDC.RealSpin.Curve.end_congr
#print axioms LinIsing.UISDC.RealSpin.Curve.end_congr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.end_congr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.end_mul"
#check @LinIsing.UISDC.RealSpin.Curve.end_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.end_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.end_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.end_pos"
#check @LinIsing.UISDC.RealSpin.Curve.end_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.end_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.end_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.end_pref"
#check @LinIsing.UISDC.RealSpin.Curve.end_pref
#print axioms LinIsing.UISDC.RealSpin.Curve.end_pref
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.end_pref"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endpoint_mul"
#check @LinIsing.UISDC.RealSpin.Curve.endpoint_mul
#print axioms LinIsing.UISDC.RealSpin.Curve.endpoint_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endpoint_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endpoints"
#check @LinIsing.UISDC.RealSpin.Curve.endpoints
#print axioms LinIsing.UISDC.RealSpin.Curve.endpoints
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endpoints"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endpoints_ne"
#check @LinIsing.UISDC.RealSpin.Curve.endpoints_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.endpoints_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endpoints_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.endpoints_prefix"
#check @LinIsing.UISDC.RealSpin.Curve.endpoints_prefix
#print axioms LinIsing.UISDC.RealSpin.Curve.endpoints_prefix
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.endpoints_prefix"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.eta"
#check @LinIsing.UISDC.RealSpin.Curve.eta
#print axioms LinIsing.UISDC.RealSpin.Curve.eta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.eta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.eta_exp"
#check @LinIsing.UISDC.RealSpin.Curve.eta_exp
#print axioms LinIsing.UISDC.RealSpin.Curve.eta_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.eta_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.eta_limit"
#check @LinIsing.UISDC.RealSpin.Curve.eta_limit
#print axioms LinIsing.UISDC.RealSpin.Curve.eta_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.eta_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.evenFan"
#check @LinIsing.UISDC.RealSpin.Curve.evenFan
#print axioms LinIsing.UISDC.RealSpin.Curve.evenFan
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.evenFan"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.f"
#check @LinIsing.UISDC.RealSpin.Curve.f
#print axioms LinIsing.UISDC.RealSpin.Curve.f
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.f"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.factor_end"
#check @LinIsing.UISDC.RealSpin.Curve.factor_end
#print axioms LinIsing.UISDC.RealSpin.Curve.factor_end
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.factor_end"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.fan"
#check @LinIsing.UISDC.RealSpin.Curve.fan
#print axioms LinIsing.UISDC.RealSpin.Curve.fan
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.fan"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.first_limit"
#check @LinIsing.UISDC.RealSpin.Curve.first_limit
#print axioms LinIsing.UISDC.RealSpin.Curve.first_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.first_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.fourier"
#check @LinIsing.UISDC.RealSpin.Curve.fourier
#print axioms LinIsing.UISDC.RealSpin.Curve.fourier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.fourier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.frame"
#check @LinIsing.UISDC.RealSpin.Curve.frame
#print axioms LinIsing.UISDC.RealSpin.Curve.frame
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.frame"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.g"
#check @LinIsing.UISDC.RealSpin.Curve.g
#print axioms LinIsing.UISDC.RealSpin.Curve.g
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.g"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gPrime"
#check @LinIsing.UISDC.RealSpin.Curve.gPrime
#print axioms LinIsing.UISDC.RealSpin.Curve.gPrime
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gPrime"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gPrime_cont"
#check @LinIsing.UISDC.RealSpin.Curve.gPrime_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.gPrime_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gPrime_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gamma_cont"
#check @LinIsing.UISDC.RealSpin.Curve.gamma_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.gamma_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gamma_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gamma_delta"
#check @LinIsing.UISDC.RealSpin.Curve.gamma_delta
#print axioms LinIsing.UISDC.RealSpin.Curve.gamma_delta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gamma_delta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gamma_deriv"
#check @LinIsing.UISDC.RealSpin.Curve.gamma_deriv
#print axioms LinIsing.UISDC.RealSpin.Curve.gamma_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gamma_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gamma_ends"
#check @LinIsing.UISDC.RealSpin.Curve.gamma_ends
#print axioms LinIsing.UISDC.RealSpin.Curve.gamma_ends
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gamma_ends"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gap"
#check @LinIsing.UISDC.RealSpin.Curve.gap
#print axioms LinIsing.UISDC.RealSpin.Curve.gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gap_eq"
#check @LinIsing.UISDC.RealSpin.Curve.gap_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.gap_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gap_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gap_mass"
#check @LinIsing.UISDC.RealSpin.Curve.gap_mass
#print axioms LinIsing.UISDC.RealSpin.Curve.gap_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gap_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.gap_pos"
#check @LinIsing.UISDC.RealSpin.Curve.gap_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.gap_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.gap_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.halfBasis"
#check @LinIsing.UISDC.RealSpin.Curve.halfBasis
#print axioms LinIsing.UISDC.RealSpin.Curve.halfBasis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.halfBasis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.halfBasis_sq"
#check @LinIsing.UISDC.RealSpin.Curve.halfBasis_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.halfBasis_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.halfBasis_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.half_cos"
#check @LinIsing.UISDC.RealSpin.Curve.half_cos
#print axioms LinIsing.UISDC.RealSpin.Curve.half_cos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.half_cos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.hb_neg"
#check @LinIsing.UISDC.RealSpin.Curve.hb_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.hb_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.hb_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.kappa"
#check @LinIsing.UISDC.RealSpin.Curve.kappa
#print axioms LinIsing.UISDC.RealSpin.Curve.kappa
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.kappa"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.kappa_pos"
#check @LinIsing.UISDC.RealSpin.Curve.kappa_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.kappa_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.kappa_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.lambda_ratio"
#check @LinIsing.UISDC.RealSpin.Curve.lambda_ratio
#print axioms LinIsing.UISDC.RealSpin.Curve.lambda_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.lambda_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.leg_cont"
#check @LinIsing.UISDC.RealSpin.Curve.leg_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.leg_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.leg_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.leg_delta"
#check @LinIsing.UISDC.RealSpin.Curve.leg_delta
#print axioms LinIsing.UISDC.RealSpin.Curve.leg_delta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.leg_delta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.leg_sq"
#check @LinIsing.UISDC.RealSpin.Curve.leg_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.leg_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.leg_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.len_even"
#check @LinIsing.UISDC.RealSpin.Curve.len_even
#print axioms LinIsing.UISDC.RealSpin.Curve.len_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.len_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.logLeg"
#check @LinIsing.UISDC.RealSpin.Curve.logLeg
#print axioms LinIsing.UISDC.RealSpin.Curve.logLeg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.logLeg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.logLegD"
#check @LinIsing.UISDC.RealSpin.Curve.logLegD
#print axioms LinIsing.UISDC.RealSpin.Curve.logLegD
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.logLegD"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.logPair"
#check @LinIsing.UISDC.RealSpin.Curve.logPair
#print axioms LinIsing.UISDC.RealSpin.Curve.logPair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.logPair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.logPairD"
#check @LinIsing.UISDC.RealSpin.Curve.logPairD
#print axioms LinIsing.UISDC.RealSpin.Curve.logPairD
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.logPairD"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.logPairM"
#check @LinIsing.UISDC.RealSpin.Curve.logPairM
#print axioms LinIsing.UISDC.RealSpin.Curve.logPairM
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.logPairM"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_corr"
#check @LinIsing.UISDC.RealSpin.Curve.log_corr
#print axioms LinIsing.UISDC.RealSpin.Curve.log_corr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_corr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_cross"
#check @LinIsing.UISDC.RealSpin.Curve.log_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.log_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_leg_deriv"
#check @LinIsing.UISDC.RealSpin.Curve.log_leg_deriv
#print axioms LinIsing.UISDC.RealSpin.Curve.log_leg_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_leg_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_pair_deriv"
#check @LinIsing.UISDC.RealSpin.Curve.log_pair_deriv
#print axioms LinIsing.UISDC.RealSpin.Curve.log_pair_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_pair_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_radii"
#check @LinIsing.UISDC.RealSpin.Curve.log_radii
#print axioms LinIsing.UISDC.RealSpin.Curve.log_radii
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_radii"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_reverse"
#check @LinIsing.UISDC.RealSpin.Curve.log_reverse
#print axioms LinIsing.UISDC.RealSpin.Curve.log_reverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_reverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.log_transfer"
#check @LinIsing.UISDC.RealSpin.Curve.log_transfer
#print axioms LinIsing.UISDC.RealSpin.Curve.log_transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.log_transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.low_rad"
#check @LinIsing.UISDC.RealSpin.Curve.low_rad
#print axioms LinIsing.UISDC.RealSpin.Curve.low_rad
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.low_rad"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mass"
#check @LinIsing.UISDC.RealSpin.Curve.mass
#print axioms LinIsing.UISDC.RealSpin.Curve.mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mass_formula"
#check @LinIsing.UISDC.RealSpin.Curve.mass_formula
#print axioms LinIsing.UISDC.RealSpin.Curve.mass_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mass_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mass_ne"
#check @LinIsing.UISDC.RealSpin.Curve.mass_ne
#print axioms LinIsing.UISDC.RealSpin.Curve.mass_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mass_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mass_sq"
#check @LinIsing.UISDC.RealSpin.Curve.mass_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.mass_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mass_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mass_u"
#check @LinIsing.UISDC.RealSpin.Curve.mass_u
#print axioms LinIsing.UISDC.RealSpin.Curve.mass_u
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mass_u"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.matrixPair"
#check @LinIsing.UISDC.RealSpin.Curve.matrixPair
#print axioms LinIsing.UISDC.RealSpin.Curve.matrixPair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.matrixPair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.minus"
#check @LinIsing.UISDC.RealSpin.Curve.minus
#print axioms LinIsing.UISDC.RealSpin.Curve.minus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.minus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.minus_cross"
#check @LinIsing.UISDC.RealSpin.Curve.minus_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.minus_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.minus_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mixed_cont"
#check @LinIsing.UISDC.RealSpin.Curve.mixed_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.mixed_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mixed_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mixed_deriv"
#check @LinIsing.UISDC.RealSpin.Curve.mixed_deriv
#print axioms LinIsing.UISDC.RealSpin.Curve.mixed_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mixed_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.mult"
#check @LinIsing.UISDC.RealSpin.Curve.mult
#print axioms LinIsing.UISDC.RealSpin.Curve.mult
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.mult"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.no_pole"
#check @LinIsing.UISDC.RealSpin.Curve.no_pole
#print axioms LinIsing.UISDC.RealSpin.Curve.no_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.no_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pAngle"
#check @LinIsing.UISDC.RealSpin.Curve.pAngle
#print axioms LinIsing.UISDC.RealSpin.Curve.pAngle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pAngle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.p_inj"
#check @LinIsing.UISDC.RealSpin.Curve.p_inj
#print axioms LinIsing.UISDC.RealSpin.Curve.p_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.p_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.p_left"
#check @LinIsing.UISDC.RealSpin.Curve.p_left
#print axioms LinIsing.UISDC.RealSpin.Curve.p_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.p_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.p_pow"
#check @LinIsing.UISDC.RealSpin.Curve.p_pow
#print axioms LinIsing.UISDC.RealSpin.Curve.p_pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.p_pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.p_right"
#check @LinIsing.UISDC.RealSpin.Curve.p_right
#print axioms LinIsing.UISDC.RealSpin.Curve.p_right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.p_right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pair"
#check @LinIsing.UISDC.RealSpin.Curve.pair
#print axioms LinIsing.UISDC.RealSpin.Curve.pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pair_delta"
#check @LinIsing.UISDC.RealSpin.Curve.pair_delta
#print axioms LinIsing.UISDC.RealSpin.Curve.pair_delta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pair_delta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pair_kernel"
#check @LinIsing.UISDC.RealSpin.Curve.pair_kernel
#print axioms LinIsing.UISDC.RealSpin.Curve.pair_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pair_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pair_zero"
#check @LinIsing.UISDC.RealSpin.Curve.pair_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.pair_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pair_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.parity"
#check @LinIsing.UISDC.RealSpin.Curve.parity
#print axioms LinIsing.UISDC.RealSpin.Curve.parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.perGrid"
#check @LinIsing.UISDC.RealSpin.Curve.perGrid
#print axioms LinIsing.UISDC.RealSpin.Curve.perGrid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.perGrid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.periodic_grid"
#check @LinIsing.UISDC.RealSpin.Curve.periodic_grid
#print axioms LinIsing.UISDC.RealSpin.Curve.periodic_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.periodic_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase"
#check @LinIsing.UISDC.RealSpin.Curve.phase
#print axioms LinIsing.UISDC.RealSpin.Curve.phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_as_exp"
#check @LinIsing.UISDC.RealSpin.Curve.phase_as_exp
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_as_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_as_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_congr"
#check @LinIsing.UISDC.RealSpin.Curve.phase_congr
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_congr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_congr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_neg_pi"
#check @LinIsing.UISDC.RealSpin.Curve.phase_neg_pi
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_neg_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_neg_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_one"
#check @LinIsing.UISDC.RealSpin.Curve.phase_one
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_sep"
#check @LinIsing.UISDC.RealSpin.Curve.phase_sep
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_sep
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_sep"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_star"
#check @LinIsing.UISDC.RealSpin.Curve.phase_star
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_term"
#check @LinIsing.UISDC.RealSpin.Curve.phase_term
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.phase_unit"
#check @LinIsing.UISDC.RealSpin.Curve.phase_unit
#print axioms LinIsing.UISDC.RealSpin.Curve.phase_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.phase_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.physBlock"
#check @LinIsing.UISDC.RealSpin.Curve.physBlock
#print axioms LinIsing.UISDC.RealSpin.Curve.physBlock
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.physBlock"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.physBlock_left"
#check @LinIsing.UISDC.RealSpin.Curve.physBlock_left
#print axioms LinIsing.UISDC.RealSpin.Curve.physBlock_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.physBlock_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.physBlock_right"
#check @LinIsing.UISDC.RealSpin.Curve.physBlock_right
#print axioms LinIsing.UISDC.RealSpin.Curve.physBlock_right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.physBlock_right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.plus"
#check @LinIsing.UISDC.RealSpin.Curve.plus
#print axioms LinIsing.UISDC.RealSpin.Curve.plus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.plus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.plus_cross"
#check @LinIsing.UISDC.RealSpin.Curve.plus_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.plus_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.plus_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.plus_minus"
#check @LinIsing.UISDC.RealSpin.Curve.plus_minus
#print axioms LinIsing.UISDC.RealSpin.Curve.plus_minus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.plus_minus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.point"
#check @LinIsing.UISDC.RealSpin.Curve.point
#print axioms LinIsing.UISDC.RealSpin.Curve.point
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.point"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.point_law"
#check @LinIsing.UISDC.RealSpin.Curve.point_law
#print axioms LinIsing.UISDC.RealSpin.Curve.point_law
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.point_law"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.point_pos"
#check @LinIsing.UISDC.RealSpin.Curve.point_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.point_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.point_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole"
#check @LinIsing.UISDC.RealSpin.Curve.pole
#print axioms LinIsing.UISDC.RealSpin.Curve.pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole_bottom"
#check @LinIsing.UISDC.RealSpin.Curve.pole_bottom
#print axioms LinIsing.UISDC.RealSpin.Curve.pole_bottom
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole_bottom"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole_end"
#check @LinIsing.UISDC.RealSpin.Curve.pole_end
#print axioms LinIsing.UISDC.RealSpin.Curve.pole_end
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole_end"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole_positive"
#check @LinIsing.UISDC.RealSpin.Curve.pole_positive
#print axioms LinIsing.UISDC.RealSpin.Curve.pole_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole_small"
#check @LinIsing.UISDC.RealSpin.Curve.pole_small
#print axioms LinIsing.UISDC.RealSpin.Curve.pole_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pole_top"
#check @LinIsing.UISDC.RealSpin.Curve.pole_top
#print axioms LinIsing.UISDC.RealSpin.Curve.pole_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pole_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.posIndex"
#check @LinIsing.UISDC.RealSpin.Curve.posIndex
#print axioms LinIsing.UISDC.RealSpin.Curve.posIndex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.posIndex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pref"
#check @LinIsing.UISDC.RealSpin.Curve.pref
#print axioms LinIsing.UISDC.RealSpin.Curve.pref
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pref"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.pref_pair"
#check @LinIsing.UISDC.RealSpin.Curve.pref_pair
#print axioms LinIsing.UISDC.RealSpin.Curve.pref_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.pref_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.prefix_fourth"
#check @LinIsing.UISDC.RealSpin.Curve.prefix_fourth
#print axioms LinIsing.UISDC.RealSpin.Curve.prefix_fourth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.prefix_fourth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.prefix_pos"
#check @LinIsing.UISDC.RealSpin.Curve.prefix_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.prefix_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.prefix_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rPrime"
#check @LinIsing.UISDC.RealSpin.Curve.rPrime
#print axioms LinIsing.UISDC.RealSpin.Curve.rPrime
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rPrime"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rPrime_cont"
#check @LinIsing.UISDC.RealSpin.Curve.rPrime_cont
#print axioms LinIsing.UISDC.RealSpin.Curve.rPrime_cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rPrime_cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad"
#check @LinIsing.UISDC.RealSpin.Curve.rad
#print axioms LinIsing.UISDC.RealSpin.Curve.rad
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_cross"
#check @LinIsing.UISDC.RealSpin.Curve.rad_cross
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_eq_of_cos_eq"
#check @LinIsing.UISDC.RealSpin.Curve.rad_eq_of_cos_eq
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_eq_of_cos_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_eq_of_cos_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_neg"
#check @LinIsing.UISDC.RealSpin.Curve.rad_neg
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_pi"
#check @LinIsing.UISDC.RealSpin.Curve.rad_pi
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_pos"
#check @LinIsing.UISDC.RealSpin.Curve.rad_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_sep"
#check @LinIsing.UISDC.RealSpin.Curve.rad_sep
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_sep
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_sep"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_small"
#check @LinIsing.UISDC.RealSpin.Curve.rad_small
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rad_zero"
#check @LinIsing.UISDC.RealSpin.Curve.rad_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.rad_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rad_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.radialSet"
#check @LinIsing.UISDC.RealSpin.Curve.radialSet
#print axioms LinIsing.UISDC.RealSpin.Curve.radialSet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.radialSet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.radial_H"
#check @LinIsing.UISDC.RealSpin.Curve.radial_H
#print axioms LinIsing.UISDC.RealSpin.Curve.radial_H
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.radial_H"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.radial_W"
#check @LinIsing.UISDC.RealSpin.Curve.radial_W
#print axioms LinIsing.UISDC.RealSpin.Curve.radial_W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.radial_W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.radial_mem"
#check @LinIsing.UISDC.RealSpin.Curve.radial_mem
#print axioms LinIsing.UISDC.RealSpin.Curve.radial_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.radial_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.radial_pole"
#check @LinIsing.UISDC.RealSpin.Curve.radial_pole
#print axioms LinIsing.UISDC.RealSpin.Curve.radial_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.radial_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ratio_gt"
#check @LinIsing.UISDC.RealSpin.Curve.ratio_gt
#print axioms LinIsing.UISDC.RealSpin.Curve.ratio_gt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ratio_gt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.reciprocal_amplitude"
#check @LinIsing.UISDC.RealSpin.Curve.reciprocal_amplitude
#print axioms LinIsing.UISDC.RealSpin.Curve.reciprocal_amplitude
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.reciprocal_amplitude"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.refBlock"
#check @LinIsing.UISDC.RealSpin.Curve.refBlock
#print axioms LinIsing.UISDC.RealSpin.Curve.refBlock
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.refBlock"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.refMat"
#check @LinIsing.UISDC.RealSpin.Curve.refMat
#print axioms LinIsing.UISDC.RealSpin.Curve.refMat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.refMat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.refReal"
#check @LinIsing.UISDC.RealSpin.Curve.refReal
#print axioms LinIsing.UISDC.RealSpin.Curve.refReal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.refReal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ref_abs_det"
#check @LinIsing.UISDC.RealSpin.Curve.ref_abs_det
#print axioms LinIsing.UISDC.RealSpin.Curve.ref_abs_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ref_abs_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ref_entry"
#check @LinIsing.UISDC.RealSpin.Curve.ref_entry
#print axioms LinIsing.UISDC.RealSpin.Curve.ref_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ref_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ref_nonzero"
#check @LinIsing.UISDC.RealSpin.Curve.ref_nonzero
#print axioms LinIsing.UISDC.RealSpin.Curve.ref_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ref_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ref_opposite"
#check @LinIsing.UISDC.RealSpin.Curve.ref_opposite
#print axioms LinIsing.UISDC.RealSpin.Curve.ref_opposite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ref_opposite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.ref_orthogonal"
#check @LinIsing.UISDC.RealSpin.Curve.ref_orthogonal
#print axioms LinIsing.UISDC.RealSpin.Curve.ref_orthogonal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.ref_orthogonal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.reflect_alpha"
#check @LinIsing.UISDC.RealSpin.Curve.reflect_alpha
#print axioms LinIsing.UISDC.RealSpin.Curve.reflect_alpha
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.reflect_alpha"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.reva_pos"
#check @LinIsing.UISDC.RealSpin.Curve.reva_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.reva_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.reva_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rotate"
#check @LinIsing.UISDC.RealSpin.Curve.rotate
#print axioms LinIsing.UISDC.RealSpin.Curve.rotate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rotate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.rotate_star"
#check @LinIsing.UISDC.RealSpin.Curve.rotate_star
#print axioms LinIsing.UISDC.RealSpin.Curve.rotate_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.rotate_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.s"
#check @LinIsing.UISDC.RealSpin.Curve.s
#print axioms LinIsing.UISDC.RealSpin.Curve.s
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.s"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.s_pi"
#check @LinIsing.UISDC.RealSpin.Curve.s_pi
#print axioms LinIsing.UISDC.RealSpin.Curve.s_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.s_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.s_sq"
#check @LinIsing.UISDC.RealSpin.Curve.s_sq
#print axioms LinIsing.UISDC.RealSpin.Curve.s_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.s_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.s_zero"
#check @LinIsing.UISDC.RealSpin.Curve.s_zero
#print axioms LinIsing.UISDC.RealSpin.Curve.s_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.s_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.sc"
#check @LinIsing.UISDC.RealSpin.Curve.sc
#print axioms LinIsing.UISDC.RealSpin.Curve.sc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.sc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.scaleRatio"
#check @LinIsing.UISDC.RealSpin.Curve.scaleRatio
#print axioms LinIsing.UISDC.RealSpin.Curve.scaleRatio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.scaleRatio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.shell"
#check @LinIsing.UISDC.RealSpin.Curve.shell
#print axioms LinIsing.UISDC.RealSpin.Curve.shell
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.shell"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.sign_axis"
#check @LinIsing.UISDC.RealSpin.Curve.sign_axis
#print axioms LinIsing.UISDC.RealSpin.Curve.sign_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.sign_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.signedWave"
#check @LinIsing.UISDC.RealSpin.Curve.signedWave
#print axioms LinIsing.UISDC.RealSpin.Curve.signedWave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.signedWave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.signed_spectrum"
#check @LinIsing.UISDC.RealSpin.Curve.signed_spectrum
#print axioms LinIsing.UISDC.RealSpin.Curve.signed_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.signed_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.slope"
#check @LinIsing.UISDC.RealSpin.Curve.slope
#print axioms LinIsing.UISDC.RealSpin.Curve.slope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.slope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.splitEquiv"
#check @LinIsing.UISDC.RealSpin.Curve.splitEquiv
#print axioms LinIsing.UISDC.RealSpin.Curve.splitEquiv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.splitEquiv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.split_delta"
#check @LinIsing.UISDC.RealSpin.Curve.split_delta
#print axioms LinIsing.UISDC.RealSpin.Curve.split_delta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.split_delta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.split_left"
#check @LinIsing.UISDC.RealSpin.Curve.split_left
#print axioms LinIsing.UISDC.RealSpin.Curve.split_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.split_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.split_right"
#check @LinIsing.UISDC.RealSpin.Curve.split_right
#print axioms LinIsing.UISDC.RealSpin.Curve.split_right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.split_right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.toggle_sum"
#check @LinIsing.UISDC.RealSpin.Curve.toggle_sum
#print axioms LinIsing.UISDC.RealSpin.Curve.toggle_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.toggle_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.top"
#check @LinIsing.UISDC.RealSpin.Curve.top
#print axioms LinIsing.UISDC.RealSpin.Curve.top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.top_inv"
#check @LinIsing.UISDC.RealSpin.Curve.top_inv
#print axioms LinIsing.UISDC.RealSpin.Curve.top_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.top_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.top_pos"
#check @LinIsing.UISDC.RealSpin.Curve.top_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.top_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.top_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.transfer_limit"
#check @LinIsing.UISDC.RealSpin.Curve.transfer_limit
#print axioms LinIsing.UISDC.RealSpin.Curve.transfer_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.transfer_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueH"
#check @LinIsing.UISDC.RealSpin.Curve.trueH
#print axioms LinIsing.UISDC.RealSpin.Curve.trueH
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueH"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueH_pos"
#check @LinIsing.UISDC.RealSpin.Curve.trueH_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.trueH_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueH_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueMass"
#check @LinIsing.UISDC.RealSpin.Curve.trueMass
#print axioms LinIsing.UISDC.RealSpin.Curve.trueMass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueMass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueR"
#check @LinIsing.UISDC.RealSpin.Curve.trueR
#print axioms LinIsing.UISDC.RealSpin.Curve.trueR
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueR"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueR_lt"
#check @LinIsing.UISDC.RealSpin.Curve.trueR_lt
#print axioms LinIsing.UISDC.RealSpin.Curve.trueR_lt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueR_lt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueR_pos"
#check @LinIsing.UISDC.RealSpin.Curve.trueR_pos
#print axioms LinIsing.UISDC.RealSpin.Curve.trueR_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueR_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.trueW"
#check @LinIsing.UISDC.RealSpin.Curve.trueW
#print axioms LinIsing.UISDC.RealSpin.Curve.trueW
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.trueW"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.turn"
#check @LinIsing.UISDC.RealSpin.Curve.turn
#print axioms LinIsing.UISDC.RealSpin.Curve.turn
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.turn"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.turn_square"
#check @LinIsing.UISDC.RealSpin.Curve.turn_square
#print axioms LinIsing.UISDC.RealSpin.Curve.turn_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.turn_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.turn_star"
#check @LinIsing.UISDC.RealSpin.Curve.turn_star
#print axioms LinIsing.UISDC.RealSpin.Curve.turn_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.turn_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.turn_unit"
#check @LinIsing.UISDC.RealSpin.Curve.turn_unit
#print axioms LinIsing.UISDC.RealSpin.Curve.turn_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.turn_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.u_factor"
#check @LinIsing.UISDC.RealSpin.Curve.u_factor
#print axioms LinIsing.UISDC.RealSpin.Curve.u_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.u_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.unitary"
#check @LinIsing.UISDC.RealSpin.Curve.unitary
#print axioms LinIsing.UISDC.RealSpin.Curve.unitary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.unitary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.vacuum_cancel"
#check @LinIsing.UISDC.RealSpin.Curve.vacuum_cancel
#print axioms LinIsing.UISDC.RealSpin.Curve.vacuum_cancel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.vacuum_cancel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.waveTerm"
#check @LinIsing.UISDC.RealSpin.Curve.waveTerm
#print axioms LinIsing.UISDC.RealSpin.Curve.waveTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.waveTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.weightTerm"
#check @LinIsing.UISDC.RealSpin.Curve.weightTerm
#print axioms LinIsing.UISDC.RealSpin.Curve.weightTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.weightTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Curve.wick_grid"
#check @LinIsing.UISDC.RealSpin.Curve.wick_grid
#print axioms LinIsing.UISDC.RealSpin.Curve.wick_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Curve.wick_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.all_pairs"
#check @LinIsing.UISDC.RealSpin.Edges.all_pairs
#print axioms LinIsing.UISDC.RealSpin.Edges.all_pairs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.all_pairs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.anchors"
#check @LinIsing.UISDC.RealSpin.Edges.anchors
#print axioms LinIsing.UISDC.RealSpin.Edges.anchors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.anchors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.atPlus"
#check @LinIsing.UISDC.RealSpin.Edges.atPlus
#print axioms LinIsing.UISDC.RealSpin.Edges.atPlus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.atPlus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.atPlus_anti"
#check @LinIsing.UISDC.RealSpin.Edges.atPlus_anti
#print axioms LinIsing.UISDC.RealSpin.Edges.atPlus_anti
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.atPlus_anti"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.atPlus_eq"
#check @LinIsing.UISDC.RealSpin.Edges.atPlus_eq
#print axioms LinIsing.UISDC.RealSpin.Edges.atPlus_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.atPlus_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.atPlus_tendsto"
#check @LinIsing.UISDC.RealSpin.Edges.atPlus_tendsto
#print axioms LinIsing.UISDC.RealSpin.Edges.atPlus_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.atPlus_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.avg_dir"
#check @LinIsing.UISDC.RealSpin.Edges.avg_dir
#print axioms LinIsing.UISDC.RealSpin.Edges.avg_dir
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.avg_dir"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.avg_twoAt"
#check @LinIsing.UISDC.RealSpin.Edges.avg_twoAt
#print axioms LinIsing.UISDC.RealSpin.Edges.avg_twoAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.avg_twoAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.bond"
#check @LinIsing.UISDC.RealSpin.Edges.bond
#print axioms LinIsing.UISDC.RealSpin.Edges.bond
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.bond"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.bond_pos"
#check @LinIsing.UISDC.RealSpin.Edges.bond_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.bond_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.bond_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.cast_eq_small"
#check @LinIsing.UISDC.RealSpin.Edges.cast_eq_small
#print axioms LinIsing.UISDC.RealSpin.Edges.cast_eq_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.cast_eq_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.collar"
#check @LinIsing.UISDC.RealSpin.Edges.collar
#print axioms LinIsing.UISDC.RealSpin.Edges.collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.collar_in_window"
#check @LinIsing.UISDC.RealSpin.Edges.collar_in_window
#print axioms LinIsing.UISDC.RealSpin.Edges.collar_in_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.collar_in_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.collar_next"
#check @LinIsing.UISDC.RealSpin.Edges.collar_next
#print axioms LinIsing.UISDC.RealSpin.Edges.collar_next
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.collar_next"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.comparison_at_increased"
#check @LinIsing.UISDC.RealSpin.Edges.comparison_at_increased
#print axioms LinIsing.UISDC.RealSpin.Edges.comparison_at_increased
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.comparison_at_increased"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.cutIneq"
#check @LinIsing.UISDC.RealSpin.Edges.cutIneq
#print axioms LinIsing.UISDC.RealSpin.Edges.cutIneq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.cutIneq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.cut_bound"
#check @LinIsing.UISDC.RealSpin.Edges.cut_bound
#print axioms LinIsing.UISDC.RealSpin.Edges.cut_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.cut_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.cut_limit"
#check @LinIsing.UISDC.RealSpin.Edges.cut_limit
#print axioms LinIsing.UISDC.RealSpin.Edges.cut_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.cut_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.deleted_pos"
#check @LinIsing.UISDC.RealSpin.Edges.deleted_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.deleted_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.deleted_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.density"
#check @LinIsing.UISDC.RealSpin.Edges.density
#print axioms LinIsing.UISDC.RealSpin.Edges.density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.density_limit"
#check @LinIsing.UISDC.RealSpin.Edges.density_limit
#print axioms LinIsing.UISDC.RealSpin.Edges.density_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.density_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.density_window"
#check @LinIsing.UISDC.RealSpin.Edges.density_window
#print axioms LinIsing.UISDC.RealSpin.Edges.density_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.density_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.dir"
#check @LinIsing.UISDC.RealSpin.Edges.dir
#print axioms LinIsing.UISDC.RealSpin.Edges.dir
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.dir"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.dir_pos"
#check @LinIsing.UISDC.RealSpin.Edges.dir_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.dir_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.dir_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.direction"
#check @LinIsing.UISDC.RealSpin.Edges.direction
#print axioms LinIsing.UISDC.RealSpin.Edges.direction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.direction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.east"
#check @LinIsing.UISDC.RealSpin.Edges.east
#print axioms LinIsing.UISDC.RealSpin.Edges.east
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.east"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.east_anchors"
#check @LinIsing.UISDC.RealSpin.Edges.east_anchors
#print axioms LinIsing.UISDC.RealSpin.Edges.east_anchors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.east_anchors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.edge_eq"
#check @LinIsing.UISDC.RealSpin.Edges.edge_eq
#print axioms LinIsing.UISDC.RealSpin.Edges.edge_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.edge_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.erase_bond"
#check @LinIsing.UISDC.RealSpin.Edges.erase_bond
#print axioms LinIsing.UISDC.RealSpin.Edges.erase_bond
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.erase_bond"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.eventual_collar"
#check @LinIsing.UISDC.RealSpin.Edges.eventual_collar
#print axioms LinIsing.UISDC.RealSpin.Edges.eventual_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.eventual_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.extra_pos"
#check @LinIsing.UISDC.RealSpin.Edges.extra_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.extra_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.extra_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.fee"
#check @LinIsing.UISDC.RealSpin.Edges.fee
#print axioms LinIsing.UISDC.RealSpin.Edges.fee
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.fee"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.fixed"
#check @LinIsing.UISDC.RealSpin.Edges.fixed
#print axioms LinIsing.UISDC.RealSpin.Edges.fixed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.fixed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.fixed_eq"
#check @LinIsing.UISDC.RealSpin.Edges.fixed_eq
#print axioms LinIsing.UISDC.RealSpin.Edges.fixed_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.fixed_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.free"
#check @LinIsing.UISDC.RealSpin.Edges.free
#print axioms LinIsing.UISDC.RealSpin.Edges.free
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.free"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.freePart"
#check @LinIsing.UISDC.RealSpin.Edges.freePart
#print axioms LinIsing.UISDC.RealSpin.Edges.freePart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.freePart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.freePart_pos"
#check @LinIsing.UISDC.RealSpin.Edges.freePart_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.freePart_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.freePart_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.freePart_pull"
#check @LinIsing.UISDC.RealSpin.Edges.freePart_pull
#print axioms LinIsing.UISDC.RealSpin.Edges.freePart_pull
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.freePart_pull"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.free_pos"
#check @LinIsing.UISDC.RealSpin.Edges.free_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.free_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.free_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.free_weight"
#check @LinIsing.UISDC.RealSpin.Edges.free_weight
#print axioms LinIsing.UISDC.RealSpin.Edges.free_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.free_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.incl"
#check @LinIsing.UISDC.RealSpin.Edges.incl
#print axioms LinIsing.UISDC.RealSpin.Edges.incl
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.incl"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.increased"
#check @LinIsing.UISDC.RealSpin.Edges.increased
#print axioms LinIsing.UISDC.RealSpin.Edges.increased
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.increased"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.increased_periodic"
#check @LinIsing.UISDC.RealSpin.Edges.increased_periodic
#print axioms LinIsing.UISDC.RealSpin.Edges.increased_periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.increased_periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.inj_window"
#check @LinIsing.UISDC.RealSpin.Edges.inj_window
#print axioms LinIsing.UISDC.RealSpin.Edges.inj_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.inj_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.inner"
#check @LinIsing.UISDC.RealSpin.Edges.inner
#print axioms LinIsing.UISDC.RealSpin.Edges.inner
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.inner"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.inside"
#check @LinIsing.UISDC.RealSpin.Edges.inside
#print axioms LinIsing.UISDC.RealSpin.Edges.inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.inside_collar"
#check @LinIsing.UISDC.RealSpin.Edges.inside_collar
#print axioms LinIsing.UISDC.RealSpin.Edges.inside_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.inside_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.mem_anchors"
#check @LinIsing.UISDC.RealSpin.Edges.mem_anchors
#print axioms LinIsing.UISDC.RealSpin.Edges.mem_anchors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.mem_anchors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.multiply_twoAt"
#check @LinIsing.UISDC.RealSpin.Edges.multiply_twoAt
#print axioms LinIsing.UISDC.RealSpin.Edges.multiply_twoAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.multiply_twoAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.north"
#check @LinIsing.UISDC.RealSpin.Edges.north
#print axioms LinIsing.UISDC.RealSpin.Edges.north
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.north"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.north_anchors"
#check @LinIsing.UISDC.RealSpin.Edges.north_anchors
#print axioms LinIsing.UISDC.RealSpin.Edges.north_anchors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.north_anchors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.omitted"
#check @LinIsing.UISDC.RealSpin.Edges.omitted
#print axioms LinIsing.UISDC.RealSpin.Edges.omitted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.omitted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.outside_anti"
#check @LinIsing.UISDC.RealSpin.Edges.outside_anti
#print axioms LinIsing.UISDC.RealSpin.Edges.outside_anti
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.outside_anti"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.outside_card"
#check @LinIsing.UISDC.RealSpin.Edges.outside_card
#print axioms LinIsing.UISDC.RealSpin.Edges.outside_card
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.outside_card"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pair_le_atPlus"
#check @LinIsing.UISDC.RealSpin.Edges.pair_le_atPlus
#print axioms LinIsing.UISDC.RealSpin.Edges.pair_le_atPlus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pair_le_atPlus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pair_le_one"
#check @LinIsing.UISDC.RealSpin.Edges.pair_le_one
#print axioms LinIsing.UISDC.RealSpin.Edges.pair_le_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pair_le_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pair_neg"
#check @LinIsing.UISDC.RealSpin.Edges.pair_neg
#print axioms LinIsing.UISDC.RealSpin.Edges.pair_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pair_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pass_cut"
#check @LinIsing.UISDC.RealSpin.Edges.pass_cut
#print axioms LinIsing.UISDC.RealSpin.Edges.pass_cut
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pass_cut"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.paste_value"
#check @LinIsing.UISDC.RealSpin.Edges.paste_value
#print axioms LinIsing.UISDC.RealSpin.Edges.paste_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.paste_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.periodic"
#check @LinIsing.UISDC.RealSpin.Edges.periodic
#print axioms LinIsing.UISDC.RealSpin.Edges.periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.periodic_bounds"
#check @LinIsing.UISDC.RealSpin.Edges.periodic_bounds
#print axioms LinIsing.UISDC.RealSpin.Edges.periodic_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.periodic_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.periodic_eq"
#check @LinIsing.UISDC.RealSpin.Edges.periodic_eq
#print axioms LinIsing.UISDC.RealSpin.Edges.periodic_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.periodic_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.periodic_pos"
#check @LinIsing.UISDC.RealSpin.Edges.periodic_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.periodic_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.periodic_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.periodic_twoAt"
#check @LinIsing.UISDC.RealSpin.Edges.periodic_twoAt
#print axioms LinIsing.UISDC.RealSpin.Edges.periodic_twoAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.periodic_twoAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pinned_dir"
#check @LinIsing.UISDC.RealSpin.Edges.pinned_dir
#print axioms LinIsing.UISDC.RealSpin.Edges.pinned_dir
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pinned_dir"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pinned_observable"
#check @LinIsing.UISDC.RealSpin.Edges.pinned_observable
#print axioms LinIsing.UISDC.RealSpin.Edges.pinned_observable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pinned_observable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pinned_periodic"
#check @LinIsing.UISDC.RealSpin.Edges.pinned_periodic
#print axioms LinIsing.UISDC.RealSpin.Edges.pinned_periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pinned_periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pinned_twoAt"
#check @LinIsing.UISDC.RealSpin.Edges.pinned_twoAt
#print axioms LinIsing.UISDC.RealSpin.Edges.pinned_twoAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pinned_twoAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.plane_le_plus"
#check @LinIsing.UISDC.RealSpin.Edges.plane_le_plus
#print axioms LinIsing.UISDC.RealSpin.Edges.plane_le_plus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.plane_le_plus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.plane_neg"
#check @LinIsing.UISDC.RealSpin.Edges.plane_neg
#print axioms LinIsing.UISDC.RealSpin.Edges.plane_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.plane_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.plusPart"
#check @LinIsing.UISDC.RealSpin.Edges.plusPart
#print axioms LinIsing.UISDC.RealSpin.Edges.plusPart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.plusPart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.plus_eq"
#check @LinIsing.UISDC.RealSpin.Edges.plus_eq
#print axioms LinIsing.UISDC.RealSpin.Edges.plus_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.plus_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.positive_cut"
#check @LinIsing.UISDC.RealSpin.Edges.positive_cut
#print axioms LinIsing.UISDC.RealSpin.Edges.positive_cut
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.positive_cut"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.pull_spin"
#check @LinIsing.UISDC.RealSpin.Edges.pull_spin
#print axioms LinIsing.UISDC.RealSpin.Edges.pull_spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.pull_spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.reduce"
#check @LinIsing.UISDC.RealSpin.Edges.reduce
#print axioms LinIsing.UISDC.RealSpin.Edges.reduce
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.reduce"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.strength"
#check @LinIsing.UISDC.RealSpin.Edges.strength
#print axioms LinIsing.UISDC.RealSpin.Edges.strength
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.strength"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.surround"
#check @LinIsing.UISDC.RealSpin.Edges.surround
#print axioms LinIsing.UISDC.RealSpin.Edges.surround
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.surround"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.tShift"
#check @LinIsing.UISDC.RealSpin.Edges.tShift
#print axioms LinIsing.UISDC.RealSpin.Edges.tShift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.tShift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.torus_pressure"
#check @LinIsing.UISDC.RealSpin.Edges.torus_pressure
#print axioms LinIsing.UISDC.RealSpin.Edges.torus_pressure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.torus_pressure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.total_lower"
#check @LinIsing.UISDC.RealSpin.Edges.total_lower
#print axioms LinIsing.UISDC.RealSpin.Edges.total_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.total_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.translate_dir"
#check @LinIsing.UISDC.RealSpin.Edges.translate_dir
#print axioms LinIsing.UISDC.RealSpin.Edges.translate_dir
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.translate_dir"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.translate_periodic"
#check @LinIsing.UISDC.RealSpin.Edges.translate_periodic
#print axioms LinIsing.UISDC.RealSpin.Edges.translate_periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.translate_periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.twoAt"
#check @LinIsing.UISDC.RealSpin.Edges.twoAt
#print axioms LinIsing.UISDC.RealSpin.Edges.twoAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.twoAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.twoAt_pm"
#check @LinIsing.UISDC.RealSpin.Edges.twoAt_pm
#print axioms LinIsing.UISDC.RealSpin.Edges.twoAt_pm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.twoAt_pm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.twoAt_pos"
#check @LinIsing.UISDC.RealSpin.Edges.twoAt_pos
#print axioms LinIsing.UISDC.RealSpin.Edges.twoAt_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.twoAt_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.window"
#check @LinIsing.UISDC.RealSpin.Edges.window
#print axioms LinIsing.UISDC.RealSpin.Edges.window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Edges.Λ"
#check @LinIsing.UISDC.RealSpin.Edges.Λ
#print axioms LinIsing.UISDC.RealSpin.Edges.Λ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Edges.Λ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Dispersion"
#check @LinIsing.UISDC.RealSpin.FormFactor.Dispersion
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Dispersion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Dispersion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.norm"
#check @LinIsing.UISDC.RealSpin.FormFactor.Dispersion.norm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Dispersion.norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.rel"
#check @LinIsing.UISDC.RealSpin.FormFactor.Dispersion.rel
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Dispersion.rel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.rel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.wt"
#check @LinIsing.UISDC.RealSpin.FormFactor.Dispersion.wt
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Dispersion.wt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Dispersion.wt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.K"
#check @LinIsing.UISDC.RealSpin.FormFactor.K
#print axioms LinIsing.UISDC.RealSpin.FormFactor.K
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.K"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Point"
#check @LinIsing.UISDC.RealSpin.FormFactor.Point
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Point
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Point"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Q"
#check @LinIsing.UISDC.RealSpin.FormFactor.Q
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Q
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Q"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.condense"
#check @LinIsing.UISDC.RealSpin.FormFactor.condense
#print axioms LinIsing.UISDC.RealSpin.FormFactor.condense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.condense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.den"
#check @LinIsing.UISDC.RealSpin.FormFactor.den
#print axioms LinIsing.UISDC.RealSpin.FormFactor.den
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.den"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.diff"
#check @LinIsing.UISDC.RealSpin.FormFactor.diff
#print axioms LinIsing.UISDC.RealSpin.FormFactor.diff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.diff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.diff_antisymm"
#check @LinIsing.UISDC.RealSpin.FormFactor.diff_antisymm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.diff_antisymm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.diff_antisymm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.four"
#check @LinIsing.UISDC.RealSpin.FormFactor.four
#print axioms LinIsing.UISDC.RealSpin.FormFactor.four
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.four"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.kernel"
#check @LinIsing.UISDC.RealSpin.FormFactor.kernel
#print axioms LinIsing.UISDC.RealSpin.FormFactor.kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.kernel_antisymm"
#check @LinIsing.UISDC.RealSpin.FormFactor.kernel_antisymm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.kernel_antisymm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.kernel_antisymm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.mixing"
#check @LinIsing.UISDC.RealSpin.FormFactor.mixing
#print axioms LinIsing.UISDC.RealSpin.FormFactor.mixing
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.mixing"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.mixing_eq"
#check @LinIsing.UISDC.RealSpin.FormFactor.mixing_eq
#print axioms LinIsing.UISDC.RealSpin.FormFactor.mixing_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.mixing_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.mixing_skew"
#check @LinIsing.UISDC.RealSpin.FormFactor.mixing_skew
#print axioms LinIsing.UISDC.RealSpin.FormFactor.mixing_skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.mixing_skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.norm_omega"
#check @LinIsing.UISDC.RealSpin.FormFactor.norm_omega
#print axioms LinIsing.UISDC.RealSpin.FormFactor.norm_omega
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.norm_omega"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.omega"
#check @LinIsing.UISDC.RealSpin.FormFactor.omega
#print axioms LinIsing.UISDC.RealSpin.FormFactor.omega
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.omega"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.omega_sq"
#check @LinIsing.UISDC.RealSpin.FormFactor.omega_sq
#print axioms LinIsing.UISDC.RealSpin.FormFactor.omega_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.omega_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.pair_norm"
#check @LinIsing.UISDC.RealSpin.FormFactor.pair_norm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.pair_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.pair_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.paired"
#check @LinIsing.UISDC.RealSpin.FormFactor.paired
#print axioms LinIsing.UISDC.RealSpin.FormFactor.paired
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.paired"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.prod_norm"
#check @LinIsing.UISDC.RealSpin.FormFactor.prod_norm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.prod_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.prod_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.signed_weight"
#check @LinIsing.UISDC.RealSpin.FormFactor.signed_weight
#print axioms LinIsing.UISDC.RealSpin.FormFactor.signed_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.signed_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.six"
#check @LinIsing.UISDC.RealSpin.FormFactor.six
#print axioms LinIsing.UISDC.RealSpin.FormFactor.six
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.six"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.spectral"
#check @LinIsing.UISDC.RealSpin.FormFactor.spectral
#print axioms LinIsing.UISDC.RealSpin.FormFactor.spectral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.spectral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.vandermonde"
#check @LinIsing.UISDC.RealSpin.FormFactor.vandermonde
#print axioms LinIsing.UISDC.RealSpin.FormFactor.vandermonde
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.vandermonde"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.vertex"
#check @LinIsing.UISDC.RealSpin.FormFactor.vertex
#print axioms LinIsing.UISDC.RealSpin.FormFactor.vertex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.vertex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.vertex_norm"
#check @LinIsing.UISDC.RealSpin.FormFactor.vertex_norm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.vertex_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.vertex_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.weight"
#check @LinIsing.UISDC.RealSpin.FormFactor.weight
#print axioms LinIsing.UISDC.RealSpin.FormFactor.weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.weight_norm"
#check @LinIsing.UISDC.RealSpin.FormFactor.weight_norm
#print axioms LinIsing.UISDC.RealSpin.FormFactor.weight_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.weight_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.FormFactor.Δ"
#check @LinIsing.UISDC.RealSpin.FormFactor.Δ
#print axioms LinIsing.UISDC.RealSpin.FormFactor.Δ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.FormFactor.Δ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.Local"
#check @LinIsing.UISDC.RealSpin.Four.Local
#print axioms LinIsing.UISDC.RealSpin.Four.Local
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.Local"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.Quad"
#check @LinIsing.UISDC.RealSpin.Four.Quad
#print axioms LinIsing.UISDC.RealSpin.Four.Quad
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.Quad"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.Row"
#check @LinIsing.UISDC.RealSpin.Four.Row
#print axioms LinIsing.UISDC.RealSpin.Four.Row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.Row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.W"
#check @LinIsing.UISDC.RealSpin.Four.W
#print axioms LinIsing.UISDC.RealSpin.Four.W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.X"
#check @LinIsing.UISDC.RealSpin.Four.X
#print axioms LinIsing.UISDC.RealSpin.Four.X
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.X"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.Y"
#check @LinIsing.UISDC.RealSpin.Four.Y
#print axioms LinIsing.UISDC.RealSpin.Four.Y
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.Y"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.Z"
#check @LinIsing.UISDC.RealSpin.Four.Z
#print axioms LinIsing.UISDC.RealSpin.Four.Z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.Z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.b"
#check @LinIsing.UISDC.RealSpin.Four.b
#print axioms LinIsing.UISDC.RealSpin.Four.b
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.b"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.b_not"
#check @LinIsing.UISDC.RealSpin.Four.b_not
#print axioms LinIsing.UISDC.RealSpin.Four.b_not
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.b_not"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.b_sq"
#check @LinIsing.UISDC.RealSpin.Four.b_sq
#print axioms LinIsing.UISDC.RealSpin.Four.b_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.b_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.bond"
#check @LinIsing.UISDC.RealSpin.Four.bond
#print axioms LinIsing.UISDC.RealSpin.Four.bond
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.bond"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.bond_acts"
#check @LinIsing.UISDC.RealSpin.Four.bond_acts
#print axioms LinIsing.UISDC.RealSpin.Four.bond_acts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.bond_acts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.bond_expansion"
#check @LinIsing.UISDC.RealSpin.Four.bond_expansion
#print axioms LinIsing.UISDC.RealSpin.Four.bond_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.bond_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.box_ghs"
#check @LinIsing.UISDC.RealSpin.Four.box_ghs
#print axioms LinIsing.UISDC.RealSpin.Four.box_ghs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.box_ghs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.finite_graph_ghs"
#check @LinIsing.UISDC.RealSpin.Four.finite_graph_ghs
#print axioms LinIsing.UISDC.RealSpin.Four.finite_graph_ghs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.finite_graph_ghs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.localW"
#check @LinIsing.UISDC.RealSpin.Four.localW
#print axioms LinIsing.UISDC.RealSpin.Four.localW
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.localW"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.localX"
#check @LinIsing.UISDC.RealSpin.Four.localX
#print axioms LinIsing.UISDC.RealSpin.Four.localX
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.localX"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.localY"
#check @LinIsing.UISDC.RealSpin.Four.localY
#print axioms LinIsing.UISDC.RealSpin.Four.localY
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.localY"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.localZ"
#check @LinIsing.UISDC.RealSpin.Four.localZ
#print axioms LinIsing.UISDC.RealSpin.Four.localZ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.localZ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.local_one"
#check @LinIsing.UISDC.RealSpin.Four.local_one
#print axioms LinIsing.UISDC.RealSpin.Four.local_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.local_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.local_pos"
#check @LinIsing.UISDC.RealSpin.Four.local_pos
#print axioms LinIsing.UISDC.RealSpin.Four.local_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.local_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.mono"
#check @LinIsing.UISDC.RealSpin.Four.mono
#print axioms LinIsing.UISDC.RealSpin.Four.mono
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.mono"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.pack"
#check @LinIsing.UISDC.RealSpin.Four.pack
#print axioms LinIsing.UISDC.RealSpin.Four.pack
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.pack"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.parities"
#check @LinIsing.UISDC.RealSpin.Four.parities
#print axioms LinIsing.UISDC.RealSpin.Four.parities
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.parities"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.rows_nonneg"
#check @LinIsing.UISDC.RealSpin.Four.rows_nonneg
#print axioms LinIsing.UISDC.RealSpin.Four.rows_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.rows_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.simple_graph_ghs"
#check @LinIsing.UISDC.RealSpin.Four.simple_graph_ghs
#print axioms LinIsing.UISDC.RealSpin.Four.simple_graph_ghs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.simple_graph_ghs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapW"
#check @LinIsing.UISDC.RealSpin.Four.swapW
#print axioms LinIsing.UISDC.RealSpin.Four.swapW
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapW"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapW_on"
#check @LinIsing.UISDC.RealSpin.Four.swapW_on
#print axioms LinIsing.UISDC.RealSpin.Four.swapW_on
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapW_on"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapY"
#check @LinIsing.UISDC.RealSpin.Four.swapY
#print axioms LinIsing.UISDC.RealSpin.Four.swapY
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapY"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapY_on"
#check @LinIsing.UISDC.RealSpin.Four.swapY_on
#print axioms LinIsing.UISDC.RealSpin.Four.swapY_on
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapY_on"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapZ"
#check @LinIsing.UISDC.RealSpin.Four.swapZ
#print axioms LinIsing.UISDC.RealSpin.Four.swapZ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapZ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.swapZ_on"
#check @LinIsing.UISDC.RealSpin.Four.swapZ_on
#print axioms LinIsing.UISDC.RealSpin.Four.swapZ_on
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.swapZ_on"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.total"
#check @LinIsing.UISDC.RealSpin.Four.total
#print axioms LinIsing.UISDC.RealSpin.Four.total
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.total"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.total_acts"
#check @LinIsing.UISDC.RealSpin.Four.total_acts
#print axioms LinIsing.UISDC.RealSpin.Four.total_acts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.total_acts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.total_pack"
#check @LinIsing.UISDC.RealSpin.Four.total_pack
#print axioms LinIsing.UISDC.RealSpin.Four.total_pack
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.total_pack"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Four.weight_pack"
#check @LinIsing.UISDC.RealSpin.Four.weight_pack
#print axioms LinIsing.UISDC.RealSpin.Four.weight_pack
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Four.weight_pack"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.a_bij"
#check @LinIsing.UISDC.RealSpin.Mesh.a_bij
#print axioms LinIsing.UISDC.RealSpin.Mesh.a_bij
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.a_bij"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.a_coords"
#check @LinIsing.UISDC.RealSpin.Mesh.a_coords
#print axioms LinIsing.UISDC.RealSpin.Mesh.a_coords
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.a_coords"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.a_eq"
#check @LinIsing.UISDC.RealSpin.Mesh.a_eq
#print axioms LinIsing.UISDC.RealSpin.Mesh.a_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.a_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.a_sum"
#check @LinIsing.UISDC.RealSpin.Mesh.a_sum
#print axioms LinIsing.UISDC.RealSpin.Mesh.a_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.a_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.atNode"
#check @LinIsing.UISDC.RealSpin.Mesh.atNode
#print axioms LinIsing.UISDC.RealSpin.Mesh.atNode
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.atNode"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.at_first"
#check @LinIsing.UISDC.RealSpin.Mesh.at_first
#print axioms LinIsing.UISDC.RealSpin.Mesh.at_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.at_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.at_last"
#check @LinIsing.UISDC.RealSpin.Mesh.at_last
#print axioms LinIsing.UISDC.RealSpin.Mesh.at_last
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.at_last"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.at_strict"
#check @LinIsing.UISDC.RealSpin.Mesh.at_strict
#print axioms LinIsing.UISDC.RealSpin.Mesh.at_strict
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.at_strict"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.average"
#check @LinIsing.UISDC.RealSpin.Mesh.average
#print axioms LinIsing.UISDC.RealSpin.Mesh.average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block"
#check @LinIsing.UISDC.RealSpin.Mesh.block
#print axioms LinIsing.UISDC.RealSpin.Mesh.block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_cover"
#check @LinIsing.UISDC.RealSpin.Mesh.block_cover
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_cover
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_cover"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_disjoint"
#check @LinIsing.UISDC.RealSpin.Mesh.block_disjoint
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_disjoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_disjoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_dist"
#check @LinIsing.UISDC.RealSpin.Mesh.block_dist
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_dist
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_dist"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_error"
#check @LinIsing.UISDC.RealSpin.Mesh.block_error
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_finite"
#check @LinIsing.UISDC.RealSpin.Mesh.block_finite
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_mass"
#check @LinIsing.UISDC.RealSpin.Mesh.block_mass
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_measure"
#check @LinIsing.UISDC.RealSpin.Mesh.block_measure
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_measure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_measure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.block_subset"
#check @LinIsing.UISDC.RealSpin.Mesh.block_subset
#print axioms LinIsing.UISDC.RealSpin.Mesh.block_subset
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.block_subset"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.bound_sum"
#check @LinIsing.UISDC.RealSpin.Mesh.bound_sum
#print axioms LinIsing.UISDC.RealSpin.Mesh.bound_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.bound_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.box"
#check @LinIsing.UISDC.RealSpin.Mesh.box
#print axioms LinIsing.UISDC.RealSpin.Mesh.box
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.box"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell"
#check @LinIsing.UISDC.RealSpin.Mesh.cell
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell_cover"
#check @LinIsing.UISDC.RealSpin.Mesh.cell_cover
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell_cover
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell_cover"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell_mem"
#check @LinIsing.UISDC.RealSpin.Mesh.cell_mem
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell_mvt"
#check @LinIsing.UISDC.RealSpin.Mesh.cell_mvt
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell_mvt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell_mvt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell_points"
#check @LinIsing.UISDC.RealSpin.Mesh.cell_points
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell_points
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell_points"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cell_unique"
#check @LinIsing.UISDC.RealSpin.Mesh.cell_unique
#print axioms LinIsing.UISDC.RealSpin.Mesh.cell_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cell_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.centered_bound"
#check @LinIsing.UISDC.RealSpin.Mesh.centered_bound
#print axioms LinIsing.UISDC.RealSpin.Mesh.centered_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.centered_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.closed"
#check @LinIsing.UISDC.RealSpin.Mesh.closed
#print axioms LinIsing.UISDC.RealSpin.Mesh.closed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.closed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.closed_compact"
#check @LinIsing.UISDC.RealSpin.Mesh.closed_compact
#print axioms LinIsing.UISDC.RealSpin.Mesh.closed_compact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.closed_compact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.cube_subset"
#check @LinIsing.UISDC.RealSpin.Mesh.cube_subset
#print axioms LinIsing.UISDC.RealSpin.Mesh.cube_subset
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.cube_subset"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.delta"
#check @LinIsing.UISDC.RealSpin.Mesh.delta
#print axioms LinIsing.UISDC.RealSpin.Mesh.delta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.delta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.delta_sub"
#check @LinIsing.UISDC.RealSpin.Mesh.delta_sub
#print axioms LinIsing.UISDC.RealSpin.Mesh.delta_sub
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.delta_sub"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.delta_uniform"
#check @LinIsing.UISDC.RealSpin.Mesh.delta_uniform
#print axioms LinIsing.UISDC.RealSpin.Mesh.delta_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.delta_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.delta_zero"
#check @LinIsing.UISDC.RealSpin.Mesh.delta_zero
#print axioms LinIsing.UISDC.RealSpin.Mesh.delta_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.delta_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.double_bound"
#check @LinIsing.UISDC.RealSpin.Mesh.double_bound
#print axioms LinIsing.UISDC.RealSpin.Mesh.double_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.double_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.double_zero"
#check @LinIsing.UISDC.RealSpin.Mesh.double_zero
#print axioms LinIsing.UISDC.RealSpin.Mesh.double_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.double_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.endpoint_sum"
#check @LinIsing.UISDC.RealSpin.Mesh.endpoint_sum
#print axioms LinIsing.UISDC.RealSpin.Mesh.endpoint_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.endpoint_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.forward_bound"
#check @LinIsing.UISDC.RealSpin.Mesh.forward_bound
#print axioms LinIsing.UISDC.RealSpin.Mesh.forward_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.forward_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.grid_reindex"
#check @LinIsing.UISDC.RealSpin.Mesh.grid_reindex
#print axioms LinIsing.UISDC.RealSpin.Mesh.grid_reindex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.grid_reindex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.idxA"
#check @LinIsing.UISDC.RealSpin.Mesh.idxA
#print axioms LinIsing.UISDC.RealSpin.Mesh.idxA
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.idxA"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.idxP"
#check @LinIsing.UISDC.RealSpin.Mesh.idxP
#print axioms LinIsing.UISDC.RealSpin.Mesh.idxP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.idxP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.integralMean"
#check @LinIsing.UISDC.RealSpin.Mesh.integralMean
#print axioms LinIsing.UISDC.RealSpin.Mesh.integralMean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.integralMean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.integral_cells"
#check @LinIsing.UISDC.RealSpin.Mesh.integral_cells
#print axioms LinIsing.UISDC.RealSpin.Mesh.integral_cells
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.integral_cells"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.left"
#check @LinIsing.UISDC.RealSpin.Mesh.left
#print axioms LinIsing.UISDC.RealSpin.Mesh.left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.len_step"
#check @LinIsing.UISDC.RealSpin.Mesh.len_step
#print axioms LinIsing.UISDC.RealSpin.Mesh.len_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.len_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.len_top"
#check @LinIsing.UISDC.RealSpin.Mesh.len_top
#print axioms LinIsing.UISDC.RealSpin.Mesh.len_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.len_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.measurable_block"
#check @LinIsing.UISDC.RealSpin.Mesh.measurable_block
#print axioms LinIsing.UISDC.RealSpin.Mesh.measurable_block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.measurable_block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.mesh_zero"
#check @LinIsing.UISDC.RealSpin.Mesh.mesh_zero
#print axioms LinIsing.UISDC.RealSpin.Mesh.mesh_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.mesh_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.mid"
#check @LinIsing.UISDC.RealSpin.Mesh.mid
#print axioms LinIsing.UISDC.RealSpin.Mesh.mid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.mid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.node_bounds"
#check @LinIsing.UISDC.RealSpin.Mesh.node_bounds
#print axioms LinIsing.UISDC.RealSpin.Mesh.node_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.node_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.nodes_lt"
#check @LinIsing.UISDC.RealSpin.Mesh.nodes_lt
#print axioms LinIsing.UISDC.RealSpin.Mesh.nodes_lt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.nodes_lt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.p_bij"
#check @LinIsing.UISDC.RealSpin.Mesh.p_bij
#print axioms LinIsing.UISDC.RealSpin.Mesh.p_bij
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.p_bij"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.p_coords"
#check @LinIsing.UISDC.RealSpin.Mesh.p_coords
#print axioms LinIsing.UISDC.RealSpin.Mesh.p_coords
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.p_coords"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.p_eq"
#check @LinIsing.UISDC.RealSpin.Mesh.p_eq
#print axioms LinIsing.UISDC.RealSpin.Mesh.p_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.p_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.p_sum"
#check @LinIsing.UISDC.RealSpin.Mesh.p_sum
#print axioms LinIsing.UISDC.RealSpin.Mesh.p_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.p_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.riemann_bound"
#check @LinIsing.UISDC.RealSpin.Mesh.riemann_bound
#print axioms LinIsing.UISDC.RealSpin.Mesh.riemann_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.riemann_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.right"
#check @LinIsing.UISDC.RealSpin.Mesh.right
#print axioms LinIsing.UISDC.RealSpin.Mesh.right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.right_eq"
#check @LinIsing.UISDC.RealSpin.Mesh.right_eq
#print axioms LinIsing.UISDC.RealSpin.Mesh.right_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.right_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.right_mem"
#check @LinIsing.UISDC.RealSpin.Mesh.right_mem
#print axioms LinIsing.UISDC.RealSpin.Mesh.right_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.right_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.sample"
#check @LinIsing.UISDC.RealSpin.Mesh.sample
#print axioms LinIsing.UISDC.RealSpin.Mesh.sample
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.sample"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.sample_mem"
#check @LinIsing.UISDC.RealSpin.Mesh.sample_mem
#print axioms LinIsing.UISDC.RealSpin.Mesh.sample_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.sample_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.step"
#check @LinIsing.UISDC.RealSpin.Mesh.step
#print axioms LinIsing.UISDC.RealSpin.Mesh.step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.step_mul"
#check @LinIsing.UISDC.RealSpin.Mesh.step_mul
#print axioms LinIsing.UISDC.RealSpin.Mesh.step_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.step_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.step_pos"
#check @LinIsing.UISDC.RealSpin.Mesh.step_pos
#print axioms LinIsing.UISDC.RealSpin.Mesh.step_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.step_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.varying_riemann"
#check @LinIsing.UISDC.RealSpin.Mesh.varying_riemann
#print axioms LinIsing.UISDC.RealSpin.Mesh.varying_riemann
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.varying_riemann"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Mesh.width"
#check @LinIsing.UISDC.RealSpin.Mesh.width
#print axioms LinIsing.UISDC.RealSpin.Mesh.width
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Mesh.width"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.abs_prod_bound"
#check @LinIsing.UISDC.RealSpin.Particles.abs_prod_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.abs_prod_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.abs_prod_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.active"
#check @LinIsing.UISDC.RealSpin.Particles.active
#print axioms LinIsing.UISDC.RealSpin.Particles.active
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.active"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.actual_tuple"
#check @LinIsing.UISDC.RealSpin.Particles.actual_tuple
#print axioms LinIsing.UISDC.RealSpin.Particles.actual_tuple
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.actual_tuple"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.all_sites"
#check @LinIsing.UISDC.RealSpin.Particles.all_sites
#print axioms LinIsing.UISDC.RealSpin.Particles.all_sites
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.all_sites"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.average_bound"
#check @LinIsing.UISDC.RealSpin.Particles.average_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.average_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.average_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.base_bound"
#check @LinIsing.UISDC.RealSpin.Particles.base_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.base_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.base_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.budget"
#check @LinIsing.UISDC.RealSpin.Particles.budget
#print axioms LinIsing.UISDC.RealSpin.Particles.budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.budget_pos"
#check @LinIsing.UISDC.RealSpin.Particles.budget_pos
#print axioms LinIsing.UISDC.RealSpin.Particles.budget_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.budget_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.cap"
#check @LinIsing.UISDC.RealSpin.Particles.cap
#print axioms LinIsing.UISDC.RealSpin.Particles.cap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.cap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.cap_sum"
#check @LinIsing.UISDC.RealSpin.Particles.cap_sum
#print axioms LinIsing.UISDC.RealSpin.Particles.cap_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.cap_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.common"
#check @LinIsing.UISDC.RealSpin.Particles.common
#print axioms LinIsing.UISDC.RealSpin.Particles.common
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.common"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.continuous_weighted"
#check @LinIsing.UISDC.RealSpin.Particles.continuous_weighted
#print axioms LinIsing.UISDC.RealSpin.Particles.continuous_weighted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.continuous_weighted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.continuum"
#check @LinIsing.UISDC.RealSpin.Particles.continuum
#print axioms LinIsing.UISDC.RealSpin.Particles.continuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.continuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.continuum_K"
#check @LinIsing.UISDC.RealSpin.Particles.continuum_K
#print axioms LinIsing.UISDC.RealSpin.Particles.continuum_K
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.continuum_K"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.continuum_W"
#check @LinIsing.UISDC.RealSpin.Particles.continuum_W
#print axioms LinIsing.UISDC.RealSpin.Particles.continuum_W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.continuum_W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.continuum_neg"
#check @LinIsing.UISDC.RealSpin.Particles.continuum_neg
#print axioms LinIsing.UISDC.RealSpin.Particles.continuum_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.continuum_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.corrected"
#check @LinIsing.UISDC.RealSpin.Particles.corrected
#print axioms LinIsing.UISDC.RealSpin.Particles.corrected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.corrected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.corrected_average"
#check @LinIsing.UISDC.RealSpin.Particles.corrected_average
#print axioms LinIsing.UISDC.RealSpin.Particles.corrected_average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.corrected_average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.corrected_limit"
#check @LinIsing.UISDC.RealSpin.Particles.corrected_limit
#print axioms LinIsing.UISDC.RealSpin.Particles.corrected_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.corrected_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.cylinder_eq"
#check @LinIsing.UISDC.RealSpin.Particles.cylinder_eq
#print axioms LinIsing.UISDC.RealSpin.Particles.cylinder_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.cylinder_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.fiber_card"
#check @LinIsing.UISDC.RealSpin.Particles.fiber_card
#print axioms LinIsing.UISDC.RealSpin.Particles.fiber_card
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.fiber_card"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.grid_budget"
#check @LinIsing.UISDC.RealSpin.Particles.grid_budget
#print axioms LinIsing.UISDC.RealSpin.Particles.grid_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.grid_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.hyperbolic_squared"
#check @LinIsing.UISDC.RealSpin.Particles.hyperbolic_squared
#print axioms LinIsing.UISDC.RealSpin.Particles.hyperbolic_squared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.hyperbolic_squared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.leg"
#check @LinIsing.UISDC.RealSpin.Particles.leg
#print axioms LinIsing.UISDC.RealSpin.Particles.leg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.leg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.leg_budget"
#check @LinIsing.UISDC.RealSpin.Particles.leg_budget
#print axioms LinIsing.UISDC.RealSpin.Particles.leg_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.leg_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.leg_limit"
#check @LinIsing.UISDC.RealSpin.Particles.leg_limit
#print axioms LinIsing.UISDC.RealSpin.Particles.leg_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.leg_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.leg_product"
#check @LinIsing.UISDC.RealSpin.Particles.leg_product
#print axioms LinIsing.UISDC.RealSpin.Particles.leg_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.leg_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.one_body"
#check @LinIsing.UISDC.RealSpin.Particles.one_body
#print axioms LinIsing.UISDC.RealSpin.Particles.one_body
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.one_body"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.pair_diag"
#check @LinIsing.UISDC.RealSpin.Particles.pair_diag
#print axioms LinIsing.UISDC.RealSpin.Particles.pair_diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.pair_diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.pair_swap"
#check @LinIsing.UISDC.RealSpin.Particles.pair_swap
#print axioms LinIsing.UISDC.RealSpin.Particles.pair_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.pair_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.pair_symm"
#check @LinIsing.UISDC.RealSpin.Particles.pair_symm
#print axioms LinIsing.UISDC.RealSpin.Particles.pair_symm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.pair_symm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.pair_tuple"
#check @LinIsing.UISDC.RealSpin.Particles.pair_tuple
#print axioms LinIsing.UISDC.RealSpin.Particles.pair_tuple
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.pair_tuple"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.physical_mean"
#check @LinIsing.UISDC.RealSpin.Particles.physical_mean
#print axioms LinIsing.UISDC.RealSpin.Particles.physical_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.physical_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.plane_series"
#check @LinIsing.UISDC.RealSpin.Particles.plane_series
#print axioms LinIsing.UISDC.RealSpin.Particles.plane_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.plane_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.positive_diag"
#check @LinIsing.UISDC.RealSpin.Particles.positive_diag
#print axioms LinIsing.UISDC.RealSpin.Particles.positive_diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.positive_diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.positive_perm"
#check @LinIsing.UISDC.RealSpin.Particles.positive_perm
#print axioms LinIsing.UISDC.RealSpin.Particles.positive_perm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.positive_perm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.positive_series"
#check @LinIsing.UISDC.RealSpin.Particles.positive_series
#print axioms LinIsing.UISDC.RealSpin.Particles.positive_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.positive_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.residue_power"
#check @LinIsing.UISDC.RealSpin.Particles.residue_power
#print axioms LinIsing.UISDC.RealSpin.Particles.residue_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.residue_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector"
#check @LinIsing.UISDC.RealSpin.Particles.sector
#print axioms LinIsing.UISDC.RealSpin.Particles.sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector_exists"
#check @LinIsing.UISDC.RealSpin.Particles.sector_exists
#print axioms LinIsing.UISDC.RealSpin.Particles.sector_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector_formula"
#check @LinIsing.UISDC.RealSpin.Particles.sector_formula
#print axioms LinIsing.UISDC.RealSpin.Particles.sector_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector_mem"
#check @LinIsing.UISDC.RealSpin.Particles.sector_mem
#print axioms LinIsing.UISDC.RealSpin.Particles.sector_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector_nd"
#check @LinIsing.UISDC.RealSpin.Particles.sector_nd
#print axioms LinIsing.UISDC.RealSpin.Particles.sector_nd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector_nd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sector_unique"
#check @LinIsing.UISDC.RealSpin.Particles.sector_unique
#print axioms LinIsing.UISDC.RealSpin.Particles.sector_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sector_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sine_bound"
#check @LinIsing.UISDC.RealSpin.Particles.sine_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.sine_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sine_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.sine_half"
#check @LinIsing.UISDC.RealSpin.Particles.sine_half
#print axioms LinIsing.UISDC.RealSpin.Particles.sine_half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.sine_half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.site_pair_bound"
#check @LinIsing.UISDC.RealSpin.Particles.site_pair_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.site_pair_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.site_pair_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.term"
#check @LinIsing.UISDC.RealSpin.Particles.term
#print axioms LinIsing.UISDC.RealSpin.Particles.term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.term_budget"
#check @LinIsing.UISDC.RealSpin.Particles.term_budget
#print axioms LinIsing.UISDC.RealSpin.Particles.term_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.term_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.term_limit"
#check @LinIsing.UISDC.RealSpin.Particles.term_limit
#print axioms LinIsing.UISDC.RealSpin.Particles.term_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.term_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.tuple_sector"
#check @LinIsing.UISDC.RealSpin.Particles.tuple_sector
#print axioms LinIsing.UISDC.RealSpin.Particles.tuple_sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.tuple_sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.vacuum"
#check @LinIsing.UISDC.RealSpin.Particles.vacuum
#print axioms LinIsing.UISDC.RealSpin.Particles.vacuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.vacuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.wave_cos"
#check @LinIsing.UISDC.RealSpin.Particles.wave_cos
#print axioms LinIsing.UISDC.RealSpin.Particles.wave_cos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.wave_cos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.weighted"
#check @LinIsing.UISDC.RealSpin.Particles.weighted
#print axioms LinIsing.UISDC.RealSpin.Particles.weighted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.weighted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.weighted_bound"
#check @LinIsing.UISDC.RealSpin.Particles.weighted_bound
#print axioms LinIsing.UISDC.RealSpin.Particles.weighted_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.weighted_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.width_limit"
#check @LinIsing.UISDC.RealSpin.Particles.width_limit
#print axioms LinIsing.UISDC.RealSpin.Particles.width_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.width_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Particles.zero_particle"
#check @LinIsing.UISDC.RealSpin.Particles.zero_particle
#print axioms LinIsing.UISDC.RealSpin.Particles.zero_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Particles.zero_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.periodic_onsite"
#check @LinIsing.UISDC.RealSpin.Plane.periodic_onsite
#print axioms LinIsing.UISDC.RealSpin.Plane.periodic_onsite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.periodic_onsite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.plane_onsite"
#check @LinIsing.UISDC.RealSpin.Plane.plane_onsite
#print axioms LinIsing.UISDC.RealSpin.Plane.plane_onsite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.plane_onsite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.real_open"
#check @LinIsing.UISDC.RealSpin.Plane.real_open
#print axioms LinIsing.UISDC.RealSpin.Plane.real_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.real_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.scalar_continuity"
#check @LinIsing.UISDC.RealSpin.Plane.scalar_continuity
#print axioms LinIsing.UISDC.RealSpin.Plane.scalar_continuity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.scalar_continuity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.seriesAt"
#check @LinIsing.UISDC.RealSpin.Plane.seriesAt
#print axioms LinIsing.UISDC.RealSpin.Plane.seriesAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.seriesAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.sumAt"
#check @LinIsing.UISDC.RealSpin.Plane.sumAt
#print axioms LinIsing.UISDC.RealSpin.Plane.sumAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.sumAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.sumAt_continuous"
#check @LinIsing.UISDC.RealSpin.Plane.sumAt_continuous
#print axioms LinIsing.UISDC.RealSpin.Plane.sumAt_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.sumAt_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plane.sumAt_real"
#check @LinIsing.UISDC.RealSpin.Plane.sumAt_real
#print axioms LinIsing.UISDC.RealSpin.Plane.sumAt_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plane.sumAt_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Cylinder"
#check @LinIsing.UISDC.RealSpin.Plus.Cylinder
#print axioms LinIsing.UISDC.RealSpin.Plus.Cylinder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Cylinder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Cylinder.cont"
#check @LinIsing.UISDC.RealSpin.Plus.Cylinder.cont
#print axioms LinIsing.UISDC.RealSpin.Plus.Cylinder.cont
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Cylinder.cont"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Cylinder.ker"
#check @LinIsing.UISDC.RealSpin.Plus.Cylinder.ker
#print axioms LinIsing.UISDC.RealSpin.Plus.Cylinder.ker
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Cylinder.ker"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Cylinder.shift"
#check @LinIsing.UISDC.RealSpin.Plus.Cylinder.shift
#print axioms LinIsing.UISDC.RealSpin.Plus.Cylinder.shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Cylinder.shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins"
#check @LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins
#print axioms LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.cylinder"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.cylinder
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.cylinder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.cylinder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.dlr"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.dlr
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.dlr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.dlr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.integral_ker"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.integral_ker
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.integral_ker
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.integral_ker"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.pair_eq"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.pair_eq
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.pair_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.pair_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.shift_eq"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.shift_eq
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.shift_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.shift_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.shift_upper"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.shift_upper
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.shift_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.shift_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.Realizes.stationary"
#check @LinIsing.UISDC.RealSpin.Plus.Realizes.stationary
#print axioms LinIsing.UISDC.RealSpin.Plus.Realizes.stationary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.Realizes.stationary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.boxMeasure"
#check @LinIsing.UISDC.RealSpin.Plus.boxMeasure
#print axioms LinIsing.UISDC.RealSpin.Plus.boxMeasure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.boxMeasure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.boxMeasure_integral"
#check @LinIsing.UISDC.RealSpin.Plus.boxMeasure_integral
#print axioms LinIsing.UISDC.RealSpin.Plus.boxMeasure_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.boxMeasure_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.boxPMF"
#check @LinIsing.UISDC.RealSpin.Plus.boxPMF
#print axioms LinIsing.UISDC.RealSpin.Plus.boxPMF
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.boxPMF"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.cluster_aux"
#check @LinIsing.UISDC.RealSpin.Plus.cluster_aux
#print axioms LinIsing.UISDC.RealSpin.Plus.cluster_aux
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.cluster_aux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.cluster_axis"
#check @LinIsing.UISDC.RealSpin.Plus.cluster_axis
#print axioms LinIsing.UISDC.RealSpin.Plus.cluster_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.cluster_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.conditional_twice"
#check @LinIsing.UISDC.RealSpin.Plus.conditional_twice
#print axioms LinIsing.UISDC.RealSpin.Plus.conditional_twice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.conditional_twice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.cylinder_converges"
#check @LinIsing.UISDC.RealSpin.Plus.cylinder_converges
#print axioms LinIsing.UISDC.RealSpin.Plus.cylinder_converges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.cylinder_converges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.cylinder_of_support"
#check @LinIsing.UISDC.RealSpin.Plus.cylinder_of_support
#print axioms LinIsing.UISDC.RealSpin.Plus.cylinder_of_support
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.cylinder_of_support"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean"
#check @LinIsing.UISDC.RealSpin.Plus.extMean
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_1"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_1
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_1
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_1"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_add"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_add
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_ker"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_ker
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_ker
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_ker"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_pair"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_pair
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_pos"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_pos
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_scale"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_scale
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_spin"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_spin
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extMean_sub"
#check @LinIsing.UISDC.RealSpin.Plus.extMean_sub
#print axioms LinIsing.UISDC.RealSpin.Plus.extMean_sub
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extMean_sub"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.extend_pullback"
#check @LinIsing.UISDC.RealSpin.Plus.extend_pullback
#print axioms LinIsing.UISDC.RealSpin.Plus.extend_pullback
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.extend_pullback"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.finite_cluster_aux"
#check @LinIsing.UISDC.RealSpin.Plus.finite_cluster_aux
#print axioms LinIsing.UISDC.RealSpin.Plus.finite_cluster_aux
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.finite_cluster_aux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.hit"
#check @LinIsing.UISDC.RealSpin.Plus.hit
#print axioms LinIsing.UISDC.RealSpin.Plus.hit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.hit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.ker"
#check @LinIsing.UISDC.RealSpin.Plus.ker
#print axioms LinIsing.UISDC.RealSpin.Plus.ker
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.ker"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.ker_eq"
#check @LinIsing.UISDC.RealSpin.Plus.ker_eq
#print axioms LinIsing.UISDC.RealSpin.Plus.ker_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.ker_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.ker_splice"
#check @LinIsing.UISDC.RealSpin.Plus.ker_splice
#print axioms LinIsing.UISDC.RealSpin.Plus.ker_splice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.ker_splice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.localEvents"
#check @LinIsing.UISDC.RealSpin.Plus.localEvents
#print axioms LinIsing.UISDC.RealSpin.Plus.localEvents
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.localEvents"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.localEvents_gen"
#check @LinIsing.UISDC.RealSpin.Plus.localEvents_gen
#print axioms LinIsing.UISDC.RealSpin.Plus.localEvents_gen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.localEvents_gen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.localEvents_pi"
#check @LinIsing.UISDC.RealSpin.Plus.localEvents_pi
#print axioms LinIsing.UISDC.RealSpin.Plus.localEvents_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.localEvents_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.local_of_splice"
#check @LinIsing.UISDC.RealSpin.Plus.local_of_splice
#print axioms LinIsing.UISDC.RealSpin.Plus.local_of_splice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.local_of_splice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.move_ext"
#check @LinIsing.UISDC.RealSpin.Plus.move_ext
#print axioms LinIsing.UISDC.RealSpin.Plus.move_ext
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.move_ext"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.pair"
#check @LinIsing.UISDC.RealSpin.Plus.pair
#print axioms LinIsing.UISDC.RealSpin.Plus.pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.pair_cylinder"
#check @LinIsing.UISDC.RealSpin.Plus.pair_cylinder
#print axioms LinIsing.UISDC.RealSpin.Plus.pair_cylinder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.pair_cylinder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.plus_mean_limit"
#check @LinIsing.UISDC.RealSpin.Plus.plus_mean_limit
#print axioms LinIsing.UISDC.RealSpin.Plus.plus_mean_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.plus_mean_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.plus_pair_limit"
#check @LinIsing.UISDC.RealSpin.Plus.plus_pair_limit
#print axioms LinIsing.UISDC.RealSpin.Plus.plus_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.plus_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.splice_twice"
#check @LinIsing.UISDC.RealSpin.Plus.splice_twice
#print axioms LinIsing.UISDC.RealSpin.Plus.splice_twice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.splice_twice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.state_and_cluster"
#check @LinIsing.UISDC.RealSpin.Plus.state_and_cluster
#print axioms LinIsing.UISDC.RealSpin.Plus.state_and_cluster
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.state_and_cluster"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Plus.state_exists"
#check @LinIsing.UISDC.RealSpin.Plus.state_exists
#print axioms LinIsing.UISDC.RealSpin.Plus.state_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Plus.state_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts"
#check @LinIsing.UISDC.RealSpin.Replica.Acts
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.add"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.add
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.at_site"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.at_site
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.at_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.at_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.const"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.const
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.const
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.const"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.exp"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.exp
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.finset_sum"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.finset_sum
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.finset_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.finset_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.mul"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.mul
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.of_limit"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.of_limit
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.of_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.of_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.pow"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.pow
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Acts.sum_nonneg"
#check @LinIsing.UISDC.RealSpin.Replica.Acts.sum_nonneg
#print axioms LinIsing.UISDC.RealSpin.Replica.Acts.sum_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Acts.sum_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.Cone"
#check @LinIsing.UISDC.RealSpin.Replica.Cone
#print axioms LinIsing.UISDC.RealSpin.Replica.Cone
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.Cone"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_add"
#check @LinIsing.UISDC.RealSpin.Replica.avg_add
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_l"
#check @LinIsing.UISDC.RealSpin.Replica.avg_l
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_l
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_l"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_minus"
#check @LinIsing.UISDC.RealSpin.Replica.avg_minus
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_minus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_minus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_minus_minus"
#check @LinIsing.UISDC.RealSpin.Replica.avg_minus_minus
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_minus_minus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_minus_minus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_neg"
#check @LinIsing.UISDC.RealSpin.Replica.avg_neg
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_one"
#check @LinIsing.UISDC.RealSpin.Replica.avg_one
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_plus"
#check @LinIsing.UISDC.RealSpin.Replica.avg_plus
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_plus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_plus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_r"
#check @LinIsing.UISDC.RealSpin.Replica.avg_r
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_r
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_r"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_split"
#check @LinIsing.UISDC.RealSpin.Replica.avg_split
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.avg_three"
#check @LinIsing.UISDC.RealSpin.Replica.avg_three
#print axioms LinIsing.UISDC.RealSpin.Replica.avg_three
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.avg_three"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.four_to_cumulant"
#check @LinIsing.UISDC.RealSpin.Replica.four_to_cumulant
#print axioms LinIsing.UISDC.RealSpin.Replica.four_to_cumulant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.four_to_cumulant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.minus"
#check @LinIsing.UISDC.RealSpin.Replica.minus
#print axioms LinIsing.UISDC.RealSpin.Replica.minus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.minus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.norm_square"
#check @LinIsing.UISDC.RealSpin.Replica.norm_square
#print axioms LinIsing.UISDC.RealSpin.Replica.norm_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.norm_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.norm_weight"
#check @LinIsing.UISDC.RealSpin.Replica.norm_weight
#print axioms LinIsing.UISDC.RealSpin.Replica.norm_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.norm_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.plus"
#check @LinIsing.UISDC.RealSpin.Replica.plus
#print axioms LinIsing.UISDC.RealSpin.Replica.plus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.plus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Replica.square"
#check @LinIsing.UISDC.RealSpin.Replica.square
#print axioms LinIsing.UISDC.RealSpin.Replica.square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Replica.square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.ScalarExpansion"
#check @LinIsing.UISDC.RealSpin.ScalarExpansion
#print axioms LinIsing.UISDC.RealSpin.ScalarExpansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.ScalarExpansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost"
#check @LinIsing.UISDC.RealSpin.Spin.Boost
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.c"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.c
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.c
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.c"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.cs"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.cs
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.cs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.cs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.double"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.double
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.double
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.double"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.inv"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.inv_inv"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.inv_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.inv_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.inv_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.layer"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.layer
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.layer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.layer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.layer_adj"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.layer_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.layer_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.layer_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.layer_inv"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.layer_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.layer_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.layer_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.layer_parity"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.layer_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.layer_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.layer_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.layer_reverse"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.layer_reverse
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.layer_reverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.layer_reverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.norm"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.norm
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.ru"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.ru
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.ru
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.ru"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.rv"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.rv
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.rv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.rv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.s"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.s
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.s
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.s"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.star_c"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.star_c
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.star_c
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.star_c"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Boost.star_s"
#check @LinIsing.UISDC.RealSpin.Spin.Boost.star_s
#print axioms LinIsing.UISDC.RealSpin.Spin.Boost.star_s
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Boost.star_s"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Character"
#check @LinIsing.UISDC.RealSpin.Spin.Character
#print axioms LinIsing.UISDC.RealSpin.Spin.Character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Character.eigen"
#check @LinIsing.UISDC.RealSpin.Spin.Character.eigen
#print axioms LinIsing.UISDC.RealSpin.Spin.Character.eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Character.eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Character.momentum"
#check @LinIsing.UISDC.RealSpin.Spin.Character.momentum
#print axioms LinIsing.UISDC.RealSpin.Spin.Character.momentum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Character.momentum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Character.parity"
#check @LinIsing.UISDC.RealSpin.Spin.Character.parity
#print axioms LinIsing.UISDC.RealSpin.Spin.Character.parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Character.parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Dominates"
#check @LinIsing.UISDC.RealSpin.Spin.Dominates
#print axioms LinIsing.UISDC.RealSpin.Spin.Dominates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Dominates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Dominates.mul"
#check @LinIsing.UISDC.RealSpin.Spin.Dominates.mul
#print axioms LinIsing.UISDC.RealSpin.Spin.Dominates.mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Dominates.mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Dominates.norm"
#check @LinIsing.UISDC.RealSpin.Spin.Dominates.norm
#print axioms LinIsing.UISDC.RealSpin.Spin.Dominates.norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Dominates.norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Dominates.pow"
#check @LinIsing.UISDC.RealSpin.Spin.Dominates.pow
#print axioms LinIsing.UISDC.RealSpin.Spin.Dominates.pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Dominates.pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Dominates.vanish"
#check @LinIsing.UISDC.RealSpin.Spin.Dominates.vanish
#print axioms LinIsing.UISDC.RealSpin.Spin.Dominates.vanish
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Dominates.vanish"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame"
#check @LinIsing.UISDC.RealSpin.Spin.Frame
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.aligned"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.aligned
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.aligned
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.aligned"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.constantI"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.constantI
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.constantI
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.constantI"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.diff"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.diff
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.diff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.diff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.injective"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.injective
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.injective
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.injective"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.phase"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.phase
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.pos"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.pos
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.reflected"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.reflected
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.reflected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.reflected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.roots"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.roots
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.system"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.system
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.system
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.system"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.unit"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.unit
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Frame.vanish"
#check @LinIsing.UISDC.RealSpin.Spin.Frame.vanish
#print axioms LinIsing.UISDC.RealSpin.Spin.Frame.vanish
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Frame.vanish"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid"
#check @LinIsing.UISDC.RealSpin.Spin.Grid
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.char"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.char
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.char
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.char"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.character"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.character
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.charge"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.charge
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.charge
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.charge"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.cycle_pair"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.cycle_pair
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.cycle_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.cycle_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_eq"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_trace"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_trace
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.dispersion"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.dispersion
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.dispersion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.dispersion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.eigen"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.eigen
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.even"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.even
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.even_limit"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.even_limit
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.even_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.even_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.frame"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.frame
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.frame
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.frame"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.full_limit"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.full_limit
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.full_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.full_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.hx"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.hx
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.hx
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.hx"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.mat"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.mat
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.mat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.mat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.momentum"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.momentum
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.momentum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.momentum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.move_spin"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.move_spin
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.move_spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.move_spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.occ"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.occ
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.occ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.occ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.occ_nil"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.occ_nil
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.occ_nil
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.occ_nil"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.occ_self"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.occ_self
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.occ_self
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.occ_self"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.odd_occ"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.odd_occ
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.odd_occ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.odd_occ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.parity"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.parity
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.parity_insert"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.parity_insert
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.parity_insert
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.parity_insert"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.parity_vac"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.parity_vac
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.parity_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.parity_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.radial"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.radial
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.readout"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.readout
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.readout
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.readout"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.readout_term"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.readout_term
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.readout_term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.readout_term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.resolution"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.resolution
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.resolution
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.resolution"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.rpos"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.rpos
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.rpos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.rpos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.rprod_bounds"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.rprod_bounds
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.rprod_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.rprod_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.scaled"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.scaled
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.scaled
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.scaled"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_comm"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.scaled_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.scaled_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_eigen"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.scaled_eigen
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.scaled_eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_periodic"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.scaled_periodic
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.scaled_periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_pos"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.scaled_pos
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.scaled_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.scaled_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.shift_vac"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.shift_vac
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.shift_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.shift_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.signed_readout"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.signed_readout
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.signed_readout
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.signed_readout"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.trace_limit"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.trace_limit
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.trace_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.trace_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.trace_vac"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.trace_vac
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.trace_vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.trace_vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.twisted"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.twisted
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.twisted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.twisted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.vac"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.vac
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.vac
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.vac"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Grid.vacuumTrace"
#check @LinIsing.UISDC.RealSpin.Spin.Grid.vacuumTrace
#print axioms LinIsing.UISDC.RealSpin.Spin.Grid.vacuumTrace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Grid.vacuumTrace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching"
#check @LinIsing.UISDC.RealSpin.Spin.Matching
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.Twist"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.Twist
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.Twist
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.Twist"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.Twist.real"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.Twist.real
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.Twist.real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.Twist.real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.Twist.sq"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.Twist.sq
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.Twist.sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.Twist.sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.across"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.across
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.across
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.across"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.across_op"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.across_op
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.across_op
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.across_op"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.actP"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.actP
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.actP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.actP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.actQ"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.actQ
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.actQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.actQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.adj"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.adj
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.along"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.along
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.along
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.along"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.along_inside"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.along_inside
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.along_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.along_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.along_phase"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.along_phase
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.along_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.along_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.along_seam"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.along_seam
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.along_seam
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.along_seam"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.anti"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.anti
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.anti
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.anti"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.commP"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.commP
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.commP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.commP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.commQ"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.commQ
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.commQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.commQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.commute"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.commute
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.commute
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.commute"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.op"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.op
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.op
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.op"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.parity"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.parity
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.periodic"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.periodic
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.periodic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.periodic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.real"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.real
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.reverse"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.reverse
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.reverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.reverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.skewP"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.skewP
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.skewP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.skewP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.skewQ"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.skewQ
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.skewQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.skewQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.sq"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.sq
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.square"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.square
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.step"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.step
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.stepP"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.stepP
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.stepP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.stepP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.stepQ"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.stepQ
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.stepQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.stepQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.wave_eq"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.wave_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.wave_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.wave_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Matching.wave_step"
#check @LinIsing.UISDC.RealSpin.Spin.Matching.wave_step
#print axioms LinIsing.UISDC.RealSpin.Spin.Matching.wave_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Matching.wave_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.adj_mem"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.adj_mem
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.adj_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.adj_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.first"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.first
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.inv"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.p_mem"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.p_mem
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.p_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.p_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.q_mem"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.q_mem
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.q_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.q_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.reverser"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.reverser
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.reverser
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.reverser"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.second"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.second
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.second
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.second"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Reversal.unit"
#check @LinIsing.UISDC.RealSpin.Spin.Reversal.unit
#print axioms LinIsing.UISDC.RealSpin.Spin.Reversal.unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Reversal.unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Row"
#check @LinIsing.UISDC.RealSpin.Spin.Row
#print axioms LinIsing.UISDC.RealSpin.Spin.Row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell"
#check @LinIsing.UISDC.RealSpin.Spin.Shell
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.diag"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.diag
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.eigen"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.eigen
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.evalP"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.evalP
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.evalP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.evalP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.evalQ"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.evalQ
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.evalQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.evalQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.half"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.half
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.ne"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.ne
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Shell.real"
#check @LinIsing.UISDC.RealSpin.Spin.Shell.real
#print axioms LinIsing.UISDC.RealSpin.Spin.Shell.real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Shell.real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.X"
#check @LinIsing.UISDC.RealSpin.Spin.X
#print axioms LinIsing.UISDC.RealSpin.Spin.X
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.X"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.X_string"
#check @LinIsing.UISDC.RealSpin.Spin.X_string
#print axioms LinIsing.UISDC.RealSpin.Spin.X_string
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.X_string"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs"
#check @LinIsing.UISDC.RealSpin.Spin.Xs
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_adj"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_comm"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_empty"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_empty
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_inv"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_transpose"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_transpose
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_transpose
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_transpose"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Xs_xor"
#check @LinIsing.UISDC.RealSpin.Spin.Xs_xor
#print axioms LinIsing.UISDC.RealSpin.Spin.Xs_xor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Xs_xor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z"
#check @LinIsing.UISDC.RealSpin.Spin.Z
#print axioms LinIsing.UISDC.RealSpin.Spin.Z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.ZZ_cat"
#check @LinIsing.UISDC.RealSpin.Spin.ZZ_cat
#print axioms LinIsing.UISDC.RealSpin.Spin.ZZ_cat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.ZZ_cat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.ZZ_same"
#check @LinIsing.UISDC.RealSpin.Spin.ZZ_same
#print axioms LinIsing.UISDC.RealSpin.Spin.ZZ_same
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.ZZ_same"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_Xs"
#check @LinIsing.UISDC.RealSpin.Spin.Z_Xs
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_Xs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_Xs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_Xs_neg"
#check @LinIsing.UISDC.RealSpin.Spin.Z_Xs_neg
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_Xs_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_Xs_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_Xs_pos"
#check @LinIsing.UISDC.RealSpin.Spin.Z_Xs_pos
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_Xs_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_Xs_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_adj"
#check @LinIsing.UISDC.RealSpin.Spin.Z_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_comm"
#check @LinIsing.UISDC.RealSpin.Spin.Z_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_inv"
#check @LinIsing.UISDC.RealSpin.Spin.Z_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.Z_transpose"
#check @LinIsing.UISDC.RealSpin.Spin.Z_transpose
#print axioms LinIsing.UISDC.RealSpin.Spin.Z_transpose
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.Z_transpose"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.across_entry"
#check @LinIsing.UISDC.RealSpin.Spin.across_entry
#print axioms LinIsing.UISDC.RealSpin.Spin.across_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.across_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.agreesOff"
#check @LinIsing.UISDC.RealSpin.Spin.agreesOff
#print axioms LinIsing.UISDC.RealSpin.Spin.agreesOff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.agreesOff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.allFlip"
#check @LinIsing.UISDC.RealSpin.Spin.allFlip
#print axioms LinIsing.UISDC.RealSpin.Spin.allFlip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.allFlip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.allFlip_Z"
#check @LinIsing.UISDC.RealSpin.Spin.allFlip_Z
#print axioms LinIsing.UISDC.RealSpin.Spin.allFlip_Z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.allFlip_Z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.allFlip_p"
#check @LinIsing.UISDC.RealSpin.Spin.allFlip_p
#print axioms LinIsing.UISDC.RealSpin.Spin.allFlip_p
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.allFlip_p"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.allFlip_q"
#check @LinIsing.UISDC.RealSpin.Spin.allFlip_q
#print axioms LinIsing.UISDC.RealSpin.Spin.allFlip_q
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.allFlip_q"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.ann"
#check @LinIsing.UISDC.RealSpin.Spin.ann
#print axioms LinIsing.UISDC.RealSpin.Spin.ann
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.ann"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.ann_adj"
#check @LinIsing.UISDC.RealSpin.Spin.ann_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.ann_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.ann_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.anti_character"
#check @LinIsing.UISDC.RealSpin.Spin.anti_character
#print axioms LinIsing.UISDC.RealSpin.Spin.anti_character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.anti_character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.atom"
#check @LinIsing.UISDC.RealSpin.Spin.atom
#print axioms LinIsing.UISDC.RealSpin.Spin.atom
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.atom"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.before"
#check @LinIsing.UISDC.RealSpin.Spin.before
#print axioms LinIsing.UISDC.RealSpin.Spin.before
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.before"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.betweenSum"
#check @LinIsing.UISDC.RealSpin.Spin.betweenSum
#print axioms LinIsing.UISDC.RealSpin.Spin.betweenSum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.betweenSum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost"
#check @LinIsing.UISDC.RealSpin.Spin.boost
#print axioms LinIsing.UISDC.RealSpin.Spin.boost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost_act"
#check @LinIsing.UISDC.RealSpin.Spin.boost_act
#print axioms LinIsing.UISDC.RealSpin.Spin.boost_act
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost_act"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost_comm"
#check @LinIsing.UISDC.RealSpin.Spin.boost_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.boost_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost_inv"
#check @LinIsing.UISDC.RealSpin.Spin.boost_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.boost_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost_move"
#check @LinIsing.UISDC.RealSpin.Spin.boost_move
#print axioms LinIsing.UISDC.RealSpin.Spin.boost_move
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost_move"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.boost_square"
#check @LinIsing.UISDC.RealSpin.Spin.boost_square
#print axioms LinIsing.UISDC.RealSpin.Spin.boost_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.boost_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cat"
#check @LinIsing.UISDC.RealSpin.Spin.cat
#print axioms LinIsing.UISDC.RealSpin.Spin.cat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cat_mode"
#check @LinIsing.UISDC.RealSpin.Spin.cat_mode
#print axioms LinIsing.UISDC.RealSpin.Spin.cat_mode
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cat_mode"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cat_ne"
#check @LinIsing.UISDC.RealSpin.Spin.cat_ne
#print axioms LinIsing.UISDC.RealSpin.Spin.cat_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cat_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cat_op"
#check @LinIsing.UISDC.RealSpin.Spin.cat_op
#print axioms LinIsing.UISDC.RealSpin.Spin.cat_op
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cat_op"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cat_pq"
#check @LinIsing.UISDC.RealSpin.Spin.cat_pq
#print axioms LinIsing.UISDC.RealSpin.Spin.cat_pq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cat_pq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.chain"
#check @LinIsing.UISDC.RealSpin.Spin.chain
#print axioms LinIsing.UISDC.RealSpin.Spin.chain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.chain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.chain_const"
#check @LinIsing.UISDC.RealSpin.Spin.chain_const
#print axioms LinIsing.UISDC.RealSpin.Spin.chain_const
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.chain_const"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.characters"
#check @LinIsing.UISDC.RealSpin.Spin.characters
#print axioms LinIsing.UISDC.RealSpin.Spin.characters
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.characters"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.complex_prod"
#check @LinIsing.UISDC.RealSpin.Spin.complex_prod
#print axioms LinIsing.UISDC.RealSpin.Spin.complex_prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.complex_prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.conj_phaseTerm"
#check @LinIsing.UISDC.RealSpin.Spin.conj_phaseTerm
#print axioms LinIsing.UISDC.RealSpin.Spin.conj_phaseTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.conj_phaseTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.contraction"
#check @LinIsing.UISDC.RealSpin.Spin.contraction
#print axioms LinIsing.UISDC.RealSpin.Spin.contraction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.contraction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleX"
#check @LinIsing.UISDC.RealSpin.Spin.coupleX
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleX
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleX"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleX_c"
#check @LinIsing.UISDC.RealSpin.Spin.coupleX_c
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleX_c
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleX_c"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleX_half"
#check @LinIsing.UISDC.RealSpin.Spin.coupleX_half
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleX_half
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleX_half"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleX_s"
#check @LinIsing.UISDC.RealSpin.Spin.coupleX_s
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleX_s
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleX_s"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleY"
#check @LinIsing.UISDC.RealSpin.Spin.coupleY
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleY
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleY"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleY_c"
#check @LinIsing.UISDC.RealSpin.Spin.coupleY_c
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleY_c
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleY_c"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.coupleY_s"
#check @LinIsing.UISDC.RealSpin.Spin.coupleY_s
#print axioms LinIsing.UISDC.RealSpin.Spin.coupleY_s
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.coupleY_s"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.couple_between"
#check @LinIsing.UISDC.RealSpin.Spin.couple_between
#print axioms LinIsing.UISDC.RealSpin.Spin.couple_between
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.couple_between"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.couple_edge"
#check @LinIsing.UISDC.RealSpin.Spin.couple_edge
#print axioms LinIsing.UISDC.RealSpin.Spin.couple_edge
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.couple_edge"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.couple_pair"
#check @LinIsing.UISDC.RealSpin.Spin.couple_pair
#print axioms LinIsing.UISDC.RealSpin.Spin.couple_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.couple_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.couple_side"
#check @LinIsing.UISDC.RealSpin.Spin.couple_side
#print axioms LinIsing.UISDC.RealSpin.Spin.couple_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.couple_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycleEnergy"
#check @LinIsing.UISDC.RealSpin.Spin.cycleEnergy
#print axioms LinIsing.UISDC.RealSpin.Spin.cycleEnergy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycleEnergy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycleEnergy_eq"
#check @LinIsing.UISDC.RealSpin.Spin.cycleEnergy_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.cycleEnergy_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycleEnergy_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cyclePair"
#check @LinIsing.UISDC.RealSpin.Spin.cyclePair
#print axioms LinIsing.UISDC.RealSpin.Spin.cyclePair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cyclePair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycle_insert"
#check @LinIsing.UISDC.RealSpin.Spin.cycle_insert
#print axioms LinIsing.UISDC.RealSpin.Spin.cycle_insert
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycle_insert"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycle_marked"
#check @LinIsing.UISDC.RealSpin.Spin.cycle_marked
#print axioms LinIsing.UISDC.RealSpin.Spin.cycle_marked
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycle_marked"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycle_product"
#check @LinIsing.UISDC.RealSpin.Spin.cycle_product
#print axioms LinIsing.UISDC.RealSpin.Spin.cycle_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycle_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.cycle_trace"
#check @LinIsing.UISDC.RealSpin.Spin.cycle_trace
#print axioms LinIsing.UISDC.RealSpin.Spin.cycle_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.cycle_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.diagonalTerm"
#check @LinIsing.UISDC.RealSpin.Spin.diagonalTerm
#print axioms LinIsing.UISDC.RealSpin.Spin.diagonalTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.diagonalTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.edgeValue"
#check @LinIsing.UISDC.RealSpin.Spin.edgeValue
#print axioms LinIsing.UISDC.RealSpin.Spin.edgeValue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.edgeValue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.entry"
#check @LinIsing.UISDC.RealSpin.Spin.entry
#print axioms LinIsing.UISDC.RealSpin.Spin.entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.entry_pos"
#check @LinIsing.UISDC.RealSpin.Spin.entry_pos
#print axioms LinIsing.UISDC.RealSpin.Spin.entry_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.entry_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.exp_sq"
#check @LinIsing.UISDC.RealSpin.Spin.exp_sq
#print axioms LinIsing.UISDC.RealSpin.Spin.exp_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.exp_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.flip"
#check @LinIsing.UISDC.RealSpin.Spin.flip
#print axioms LinIsing.UISDC.RealSpin.Spin.flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.flip_cat"
#check @LinIsing.UISDC.RealSpin.Spin.flip_cat
#print axioms LinIsing.UISDC.RealSpin.Spin.flip_cat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.flip_cat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.flip_flip"
#check @LinIsing.UISDC.RealSpin.Spin.flip_flip
#print axioms LinIsing.UISDC.RealSpin.Spin.flip_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.flip_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.flip_same"
#check @LinIsing.UISDC.RealSpin.Spin.flip_same
#print axioms LinIsing.UISDC.RealSpin.Spin.flip_same
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.flip_same"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gate"
#check @LinIsing.UISDC.RealSpin.Spin.gate
#print axioms LinIsing.UISDC.RealSpin.Spin.gate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gate_charge"
#check @LinIsing.UISDC.RealSpin.Spin.gate_charge
#print axioms LinIsing.UISDC.RealSpin.Spin.gate_charge
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gate_charge"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gate_inside"
#check @LinIsing.UISDC.RealSpin.Spin.gate_inside
#print axioms LinIsing.UISDC.RealSpin.Spin.gate_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gate_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gate_string"
#check @LinIsing.UISDC.RealSpin.Spin.gate_string
#print axioms LinIsing.UISDC.RealSpin.Spin.gate_string
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gate_string"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gate_wrap"
#check @LinIsing.UISDC.RealSpin.Spin.gate_wrap
#print axioms LinIsing.UISDC.RealSpin.Spin.gate_wrap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gate_wrap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.geometric"
#check @LinIsing.UISDC.RealSpin.Spin.geometric
#print axioms LinIsing.UISDC.RealSpin.Spin.geometric
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.geometric"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.geometric_odd"
#check @LinIsing.UISDC.RealSpin.Spin.geometric_odd
#print axioms LinIsing.UISDC.RealSpin.Spin.geometric_odd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.geometric_odd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.geometric_one"
#check @LinIsing.UISDC.RealSpin.Spin.geometric_one
#print axioms LinIsing.UISDC.RealSpin.Spin.geometric_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.geometric_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.geometric_zero"
#check @LinIsing.UISDC.RealSpin.Spin.geometric_zero
#print axioms LinIsing.UISDC.RealSpin.Spin.geometric_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.geometric_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.gram"
#check @LinIsing.UISDC.RealSpin.Spin.gram
#print axioms LinIsing.UISDC.RealSpin.Spin.gram
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.gram"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.ground"
#check @LinIsing.UISDC.RealSpin.Spin.ground
#print axioms LinIsing.UISDC.RealSpin.Spin.ground
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.ground"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.half_exists"
#check @LinIsing.UISDC.RealSpin.Spin.half_exists
#print axioms LinIsing.UISDC.RealSpin.Spin.half_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.half_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.idx"
#check @LinIsing.UISDC.RealSpin.Spin.idx
#print axioms LinIsing.UISDC.RealSpin.Spin.idx
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.idx"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.idx_add"
#check @LinIsing.UISDC.RealSpin.Spin.idx_add
#print axioms LinIsing.UISDC.RealSpin.Spin.idx_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.idx_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.idx_cast_val"
#check @LinIsing.UISDC.RealSpin.Spin.idx_cast_val
#print axioms LinIsing.UISDC.RealSpin.Spin.idx_cast_val
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.idx_cast_val"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.idx_small"
#check @LinIsing.UISDC.RealSpin.Spin.idx_small
#print axioms LinIsing.UISDC.RealSpin.Spin.idx_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.idx_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_adj"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_eq"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_lin"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_lin
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_lin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_lin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_mem"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_mem
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_mul"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_mul
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.insertSpin_vacuum"
#check @LinIsing.UISDC.RealSpin.Spin.insertSpin_vacuum
#print axioms LinIsing.UISDC.RealSpin.Spin.insertSpin_vacuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.insertSpin_vacuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.inserted_system"
#check @LinIsing.UISDC.RealSpin.Spin.inserted_system
#print axioms LinIsing.UISDC.RealSpin.Spin.inserted_system
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.inserted_system"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lambda"
#check @LinIsing.UISDC.RealSpin.Spin.lambda
#print axioms LinIsing.UISDC.RealSpin.Spin.lambda
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lambda"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lambda_pos"
#check @LinIsing.UISDC.RealSpin.Spin.lambda_pos
#print axioms LinIsing.UISDC.RealSpin.Spin.lambda_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lambda_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lambda_unique"
#check @LinIsing.UISDC.RealSpin.Spin.lambda_unique
#print axioms LinIsing.UISDC.RealSpin.Spin.lambda_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lambda_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.layer_square"
#check @LinIsing.UISDC.RealSpin.Spin.layer_square
#print axioms LinIsing.UISDC.RealSpin.Spin.layer_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.layer_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.len"
#check @LinIsing.UISDC.RealSpin.Spin.len
#print axioms LinIsing.UISDC.RealSpin.Spin.len
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.len"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.len_limit"
#check @LinIsing.UISDC.RealSpin.Spin.len_limit
#print axioms LinIsing.UISDC.RealSpin.Spin.len_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.len_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lin"
#check @LinIsing.UISDC.RealSpin.Spin.lin
#print axioms LinIsing.UISDC.RealSpin.Spin.lin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lin_adj"
#check @LinIsing.UISDC.RealSpin.Spin.lin_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.lin_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lin_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lin_lin"
#check @LinIsing.UISDC.RealSpin.Spin.lin_lin
#print axioms LinIsing.UISDC.RealSpin.Spin.lin_lin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lin_lin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lin_mem"
#check @LinIsing.UISDC.RealSpin.Spin.lin_mem
#print axioms LinIsing.UISDC.RealSpin.Spin.lin_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lin_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lists"
#check @LinIsing.UISDC.RealSpin.Spin.lists
#print axioms LinIsing.UISDC.RealSpin.Spin.lists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.lists_nodup"
#check @LinIsing.UISDC.RealSpin.Spin.lists_nodup
#print axioms LinIsing.UISDC.RealSpin.Spin.lists_nodup
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.lists_nodup"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.marked"
#check @LinIsing.UISDC.RealSpin.Spin.marked
#print axioms LinIsing.UISDC.RealSpin.Spin.marked
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.marked"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.marked_chain"
#check @LinIsing.UISDC.RealSpin.Spin.marked_chain
#print axioms LinIsing.UISDC.RealSpin.Spin.marked_chain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.marked_chain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixP"
#check @LinIsing.UISDC.RealSpin.Spin.mixP
#print axioms LinIsing.UISDC.RealSpin.Spin.mixP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixP_eq"
#check @LinIsing.UISDC.RealSpin.Spin.mixP_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.mixP_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixP_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixQ"
#check @LinIsing.UISDC.RealSpin.Spin.mixQ
#print axioms LinIsing.UISDC.RealSpin.Spin.mixQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixQ_eq"
#check @LinIsing.UISDC.RealSpin.Spin.mixQ_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.mixQ_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixQ_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixedC"
#check @LinIsing.UISDC.RealSpin.Spin.mixedC
#print axioms LinIsing.UISDC.RealSpin.Spin.mixedC
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixedC"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.mixedD"
#check @LinIsing.UISDC.RealSpin.Spin.mixedD
#print axioms LinIsing.UISDC.RealSpin.Spin.mixedD
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.mixedD"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.modes"
#check @LinIsing.UISDC.RealSpin.Spin.modes
#print axioms LinIsing.UISDC.RealSpin.Spin.modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.nil_mem_lists"
#check @LinIsing.UISDC.RealSpin.Spin.nil_mem_lists
#print axioms LinIsing.UISDC.RealSpin.Spin.nil_mem_lists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.nil_mem_lists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.normX"
#check @LinIsing.UISDC.RealSpin.Spin.normX
#print axioms LinIsing.UISDC.RealSpin.Spin.normX
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.normX"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.normX_pos"
#check @LinIsing.UISDC.RealSpin.Spin.normX_pos
#print axioms LinIsing.UISDC.RealSpin.Spin.normX_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.normX_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.normX_relation"
#check @LinIsing.UISDC.RealSpin.Spin.normX_relation
#print axioms LinIsing.UISDC.RealSpin.Spin.normX_relation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.normX_relation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.normX_sq"
#check @LinIsing.UISDC.RealSpin.Spin.normX_sq
#print axioms LinIsing.UISDC.RealSpin.Spin.normX_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.normX_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.oddSpace"
#check @LinIsing.UISDC.RealSpin.Spin.oddSpace
#print axioms LinIsing.UISDC.RealSpin.Spin.oddSpace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.oddSpace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.op_tendsto"
#check @LinIsing.UISDC.RealSpin.Spin.op_tendsto
#print axioms LinIsing.UISDC.RealSpin.Spin.op_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.op_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.open_chain"
#check @LinIsing.UISDC.RealSpin.Spin.open_chain
#print axioms LinIsing.UISDC.RealSpin.Spin.open_chain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.open_chain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p"
#check @LinIsing.UISDC.RealSpin.Spin.p
#print axioms LinIsing.UISDC.RealSpin.Spin.p
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_adj"
#check @LinIsing.UISDC.RealSpin.Spin.p_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.p_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_atom"
#check @LinIsing.UISDC.RealSpin.Spin.p_atom
#print axioms LinIsing.UISDC.RealSpin.Spin.p_atom
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_atom"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_lin"
#check @LinIsing.UISDC.RealSpin.Spin.p_lin
#print axioms LinIsing.UISDC.RealSpin.Spin.p_lin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_lin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_q_next"
#check @LinIsing.UISDC.RealSpin.Spin.p_q_next
#print axioms LinIsing.UISDC.RealSpin.Spin.p_q_next
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_q_next"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_q_wrap"
#check @LinIsing.UISDC.RealSpin.Spin.p_q_wrap
#print axioms LinIsing.UISDC.RealSpin.Spin.p_q_wrap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_q_wrap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_skew"
#check @LinIsing.UISDC.RealSpin.Spin.p_skew
#print axioms LinIsing.UISDC.RealSpin.Spin.p_skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_sq"
#check @LinIsing.UISDC.RealSpin.Spin.p_sq
#print axioms LinIsing.UISDC.RealSpin.Spin.p_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_transpose"
#check @LinIsing.UISDC.RealSpin.Spin.p_transpose
#print axioms LinIsing.UISDC.RealSpin.Spin.p_transpose
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_transpose"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.p_unitary"
#check @LinIsing.UISDC.RealSpin.Spin.p_unitary
#print axioms LinIsing.UISDC.RealSpin.Spin.p_unitary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.p_unitary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pairFactor"
#check @LinIsing.UISDC.RealSpin.Spin.pairFactor
#print axioms LinIsing.UISDC.RealSpin.Spin.pairFactor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pairFactor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pairing"
#check @LinIsing.UISDC.RealSpin.Spin.pairing
#print axioms LinIsing.UISDC.RealSpin.Spin.pairing
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pairing"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.parity_action"
#check @LinIsing.UISDC.RealSpin.Spin.parity_action
#print axioms LinIsing.UISDC.RealSpin.Spin.parity_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.parity_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.periodic_character"
#check @LinIsing.UISDC.RealSpin.Spin.periodic_character
#print axioms LinIsing.UISDC.RealSpin.Spin.periodic_character
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.periodic_character"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.periodic_neg"
#check @LinIsing.UISDC.RealSpin.Spin.periodic_neg
#print axioms LinIsing.UISDC.RealSpin.Spin.periodic_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.periodic_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm"
#check @LinIsing.UISDC.RealSpin.Spin.perm
#print axioms LinIsing.UISDC.RealSpin.Spin.perm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm_comp"
#check @LinIsing.UISDC.RealSpin.Spin.perm_comp
#print axioms LinIsing.UISDC.RealSpin.Spin.perm_comp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm_comp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm_inv"
#check @LinIsing.UISDC.RealSpin.Spin.perm_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.perm_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm_mul"
#check @LinIsing.UISDC.RealSpin.Spin.perm_mul
#print axioms LinIsing.UISDC.RealSpin.Spin.perm_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm_real"
#check @LinIsing.UISDC.RealSpin.Spin.perm_real
#print axioms LinIsing.UISDC.RealSpin.Spin.perm_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.perm_transpose"
#check @LinIsing.UISDC.RealSpin.Spin.perm_transpose
#print axioms LinIsing.UISDC.RealSpin.Spin.perm_transpose
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.perm_transpose"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.phaseTerm"
#check @LinIsing.UISDC.RealSpin.Spin.phaseTerm
#print axioms LinIsing.UISDC.RealSpin.Spin.phaseTerm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.phaseTerm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.phys_eigen"
#check @LinIsing.UISDC.RealSpin.Spin.phys_eigen
#print axioms LinIsing.UISDC.RealSpin.Spin.phys_eigen
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.phys_eigen"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.physical"
#check @LinIsing.UISDC.RealSpin.Spin.physical
#print axioms LinIsing.UISDC.RealSpin.Spin.physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.physical_agrees"
#check @LinIsing.UISDC.RealSpin.Spin.physical_agrees
#print axioms LinIsing.UISDC.RealSpin.Spin.physical_agrees
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.physical_agrees"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.physical_entry"
#check @LinIsing.UISDC.RealSpin.Spin.physical_entry
#print axioms LinIsing.UISDC.RealSpin.Spin.physical_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.physical_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.physical_parity"
#check @LinIsing.UISDC.RealSpin.Spin.physical_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.physical_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.physical_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate"
#check @LinIsing.UISDC.RealSpin.Spin.plate
#print axioms LinIsing.UISDC.RealSpin.Spin.plate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_F"
#check @LinIsing.UISDC.RealSpin.Spin.plate_F
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_F
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_F"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_comm"
#check @LinIsing.UISDC.RealSpin.Spin.plate_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_cross"
#check @LinIsing.UISDC.RealSpin.Spin.plate_cross
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_idem"
#check @LinIsing.UISDC.RealSpin.Spin.plate_idem
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_idem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_idem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_opposite"
#check @LinIsing.UISDC.RealSpin.Spin.plate_opposite
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_opposite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_opposite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_pow"
#check @LinIsing.UISDC.RealSpin.Spin.plate_pow
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_same"
#check @LinIsing.UISDC.RealSpin.Spin.plate_same
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_same
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_same"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.plate_split"
#check @LinIsing.UISDC.RealSpin.Spin.plate_split
#print axioms LinIsing.UISDC.RealSpin.Spin.plate_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.plate_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.positive_limit"
#check @LinIsing.UISDC.RealSpin.Spin.positive_limit
#print axioms LinIsing.UISDC.RealSpin.Spin.positive_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.positive_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pow_action"
#check @LinIsing.UISDC.RealSpin.Spin.pow_action
#print axioms LinIsing.UISDC.RealSpin.Spin.pow_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pow_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pow_subdominant"
#check @LinIsing.UISDC.RealSpin.Spin.pow_subdominant
#print axioms LinIsing.UISDC.RealSpin.Spin.pow_subdominant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pow_subdominant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pq_anticomm"
#check @LinIsing.UISDC.RealSpin.Spin.pq_anticomm
#print axioms LinIsing.UISDC.RealSpin.Spin.pq_anticomm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pq_anticomm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.pq_skew"
#check @LinIsing.UISDC.RealSpin.Spin.pq_skew
#print axioms LinIsing.UISDC.RealSpin.Spin.pq_skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.pq_skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.projected_trace"
#check @LinIsing.UISDC.RealSpin.Spin.projected_trace
#print axioms LinIsing.UISDC.RealSpin.Spin.projected_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.projected_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q"
#check @LinIsing.UISDC.RealSpin.Spin.q
#print axioms LinIsing.UISDC.RealSpin.Spin.q
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_adj"
#check @LinIsing.UISDC.RealSpin.Spin.q_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.q_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_atom"
#check @LinIsing.UISDC.RealSpin.Spin.q_atom
#print axioms LinIsing.UISDC.RealSpin.Spin.q_atom
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_atom"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_lin"
#check @LinIsing.UISDC.RealSpin.Spin.q_lin
#print axioms LinIsing.UISDC.RealSpin.Spin.q_lin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_lin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_p"
#check @LinIsing.UISDC.RealSpin.Spin.q_p
#print axioms LinIsing.UISDC.RealSpin.Spin.q_p
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_p"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_skew"
#check @LinIsing.UISDC.RealSpin.Spin.q_skew
#print axioms LinIsing.UISDC.RealSpin.Spin.q_skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_sq"
#check @LinIsing.UISDC.RealSpin.Spin.q_sq
#print axioms LinIsing.UISDC.RealSpin.Spin.q_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.q_transpose"
#check @LinIsing.UISDC.RealSpin.Spin.q_transpose
#print axioms LinIsing.UISDC.RealSpin.Spin.q_transpose
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.q_transpose"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.realBoost"
#check @LinIsing.UISDC.RealSpin.Spin.realBoost
#print axioms LinIsing.UISDC.RealSpin.Spin.realBoost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.realBoost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.realEntry"
#check @LinIsing.UISDC.RealSpin.Spin.realEntry
#print axioms LinIsing.UISDC.RealSpin.Spin.realEntry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.realEntry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rectangle_energy"
#check @LinIsing.UISDC.RealSpin.Spin.rectangle_energy
#print axioms LinIsing.UISDC.RealSpin.Spin.rectangle_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rectangle_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rectangle_pair"
#check @LinIsing.UISDC.RealSpin.Spin.rectangle_pair
#print axioms LinIsing.UISDC.RealSpin.Spin.rectangle_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rectangle_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rectangle_trace"
#check @LinIsing.UISDC.RealSpin.Spin.rectangle_trace
#print axioms LinIsing.UISDC.RealSpin.Spin.rectangle_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rectangle_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.refWeight"
#check @LinIsing.UISDC.RealSpin.Spin.refWeight
#print axioms LinIsing.UISDC.RealSpin.Spin.refWeight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.refWeight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.reference_overlap"
#check @LinIsing.UISDC.RealSpin.Spin.reference_overlap
#print axioms LinIsing.UISDC.RealSpin.Spin.reference_overlap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.reference_overlap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.reversal"
#check @LinIsing.UISDC.RealSpin.Spin.reversal
#print axioms LinIsing.UISDC.RealSpin.Spin.reversal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.reversal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rotP"
#check @LinIsing.UISDC.RealSpin.Spin.rotP
#print axioms LinIsing.UISDC.RealSpin.Spin.rotP
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rotP"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rotQ"
#check @LinIsing.UISDC.RealSpin.Spin.rotQ
#print axioms LinIsing.UISDC.RealSpin.Spin.rotQ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rotQ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rotate_cases"
#check @LinIsing.UISDC.RealSpin.Spin.rotate_cases
#print axioms LinIsing.UISDC.RealSpin.Spin.rotate_cases
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rotate_cases"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rowEnergy"
#check @LinIsing.UISDC.RealSpin.Spin.rowEnergy
#print axioms LinIsing.UISDC.RealSpin.Spin.rowEnergy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rowEnergy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.rows"
#check @LinIsing.UISDC.RealSpin.Spin.rows
#print axioms LinIsing.UISDC.RealSpin.Spin.rows
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.rows"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.same"
#check @LinIsing.UISDC.RealSpin.Spin.same
#print axioms LinIsing.UISDC.RealSpin.Spin.same
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.same"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.scale"
#check @LinIsing.UISDC.RealSpin.Spin.scale
#print axioms LinIsing.UISDC.RealSpin.Spin.scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.scale_sq"
#check @LinIsing.UISDC.RealSpin.Spin.scale_sq
#print axioms LinIsing.UISDC.RealSpin.Spin.scale_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.scale_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.scale_star"
#check @LinIsing.UISDC.RealSpin.Spin.scale_star
#print axioms LinIsing.UISDC.RealSpin.Spin.scale_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.scale_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.seam"
#check @LinIsing.UISDC.RealSpin.Spin.seam
#print axioms LinIsing.UISDC.RealSpin.Spin.seam
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.seam"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shell_action"
#check @LinIsing.UISDC.RealSpin.Spin.shell_action
#print axioms LinIsing.UISDC.RealSpin.Spin.shell_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shell_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shell_normalization"
#check @LinIsing.UISDC.RealSpin.Spin.shell_normalization
#print axioms LinIsing.UISDC.RealSpin.Spin.shell_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shell_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shell_vacuum"
#check @LinIsing.UISDC.RealSpin.Spin.shell_vacuum
#print axioms LinIsing.UISDC.RealSpin.Spin.shell_vacuum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shell_vacuum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift"
#check @LinIsing.UISDC.RealSpin.Spin.shift
#print axioms LinIsing.UISDC.RealSpin.Spin.shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_Xs"
#check @LinIsing.UISDC.RealSpin.Spin.shift_Xs
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_Xs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_Xs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_Z"
#check @LinIsing.UISDC.RealSpin.Spin.shift_Z
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_Z
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_Z"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_cat"
#check @LinIsing.UISDC.RealSpin.Spin.shift_cat
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_cat
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_cat"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_inv"
#check @LinIsing.UISDC.RealSpin.Spin.shift_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_iterate"
#check @LinIsing.UISDC.RealSpin.Spin.shift_iterate
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_iterate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_iterate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_p"
#check @LinIsing.UISDC.RealSpin.Spin.shift_p
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_p
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_p"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_parity"
#check @LinIsing.UISDC.RealSpin.Spin.shift_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_q"
#check @LinIsing.UISDC.RealSpin.Spin.shift_q
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_q
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_q"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.shift_same"
#check @LinIsing.UISDC.RealSpin.Spin.shift_same
#print axioms LinIsing.UISDC.RealSpin.Spin.shift_same
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.shift_same"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.side"
#check @LinIsing.UISDC.RealSpin.Spin.side
#print axioms LinIsing.UISDC.RealSpin.Spin.side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sideValue"
#check @LinIsing.UISDC.RealSpin.Spin.sideValue
#print axioms LinIsing.UISDC.RealSpin.Spin.sideValue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sideValue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.side_agrees'"
#check @LinIsing.UISDC.RealSpin.Spin.side_agrees'
#print axioms LinIsing.UISDC.RealSpin.Spin.side_agrees'
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.side_agrees'"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.side_eq"
#check @LinIsing.UISDC.RealSpin.Spin.side_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.side_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.side_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.side_parity"
#check @LinIsing.UISDC.RealSpin.Spin.side_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.side_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.side_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin"
#check @LinIsing.UISDC.RealSpin.Spin.spin
#print axioms LinIsing.UISDC.RealSpin.Spin.spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin_C"
#check @LinIsing.UISDC.RealSpin.Spin.spin_C
#print axioms LinIsing.UISDC.RealSpin.Spin.spin_C
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin_C"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin_D"
#check @LinIsing.UISDC.RealSpin.Spin.spin_D
#print axioms LinIsing.UISDC.RealSpin.Spin.spin_D
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin_D"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin_wave"
#check @LinIsing.UISDC.RealSpin.Spin.spin_wave
#print axioms LinIsing.UISDC.RealSpin.Spin.spin_wave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin_wave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin_weight"
#check @LinIsing.UISDC.RealSpin.Spin.spin_weight
#print axioms LinIsing.UISDC.RealSpin.Spin.spin_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spin_zero"
#check @LinIsing.UISDC.RealSpin.Spin.spin_zero
#print axioms LinIsing.UISDC.RealSpin.Spin.spin_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spin_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.spins_card"
#check @LinIsing.UISDC.RealSpin.Spin.spins_card
#print axioms LinIsing.UISDC.RealSpin.Spin.spins_card
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.spins_card"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.strict_ratio"
#check @LinIsing.UISDC.RealSpin.Spin.strict_ratio
#print axioms LinIsing.UISDC.RealSpin.Spin.strict_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.strict_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.string_skew"
#check @LinIsing.UISDC.RealSpin.Spin.string_skew
#print axioms LinIsing.UISDC.RealSpin.Spin.string_skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.string_skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.strings_under_shift"
#check @LinIsing.UISDC.RealSpin.Spin.strings_under_shift
#print axioms LinIsing.UISDC.RealSpin.Spin.strings_under_shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.strings_under_shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sum_rows"
#check @LinIsing.UISDC.RealSpin.Spin.sum_rows
#print axioms LinIsing.UISDC.RealSpin.Spin.sum_rows
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sum_rows"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep"
#check @LinIsing.UISDC.RealSpin.Spin.sweep
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_across"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_across
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_across
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_across"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_adj"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_along"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_along
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_along
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_along"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_comm"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_comm
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_comm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_comm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_inv"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_local"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_local
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_local
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_local"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_move"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_move
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_move
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_move"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.sweep_square"
#check @LinIsing.UISDC.RealSpin.Spin.sweep_square
#print axioms LinIsing.UISDC.RealSpin.Spin.sweep_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.sweep_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.tends_trace"
#check @LinIsing.UISDC.RealSpin.Spin.tends_trace
#print axioms LinIsing.UISDC.RealSpin.Spin.tends_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.tends_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.through"
#check @LinIsing.UISDC.RealSpin.Spin.through
#print axioms LinIsing.UISDC.RealSpin.Spin.through
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.through"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.tracePair"
#check @LinIsing.UISDC.RealSpin.Spin.tracePair
#print axioms LinIsing.UISDC.RealSpin.Spin.tracePair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.tracePair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.trace_pair_eq"
#check @LinIsing.UISDC.RealSpin.Spin.trace_pair_eq
#print axioms LinIsing.UISDC.RealSpin.Spin.trace_pair_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.trace_pair_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer"
#check @LinIsing.UISDC.RealSpin.Spin.transfer
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_adj"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_inv"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_inv
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_inv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_inv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_inv'"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_inv'
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_inv'
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_inv'"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_parity"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_reverse"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_reverse
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_reverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_reverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.transfer_wave"
#check @LinIsing.UISDC.RealSpin.Spin.transfer_wave
#print axioms LinIsing.UISDC.RealSpin.Spin.transfer_wave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.transfer_wave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted"
#check @LinIsing.UISDC.RealSpin.Spin.twisted
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted_action"
#check @LinIsing.UISDC.RealSpin.Spin.twisted_action
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted_agrees"
#check @LinIsing.UISDC.RealSpin.Spin.twisted_agrees
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted_agrees
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted_agrees"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted_p"
#check @LinIsing.UISDC.RealSpin.Spin.twisted_p
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted_p
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted_p"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted_q"
#check @LinIsing.UISDC.RealSpin.Spin.twisted_q
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted_q
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted_q"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.twisted_wave"
#check @LinIsing.UISDC.RealSpin.Spin.twisted_wave
#print axioms LinIsing.UISDC.RealSpin.Spin.twisted_wave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.twisted_wave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.uniform"
#check @LinIsing.UISDC.RealSpin.Spin.uniform
#print axioms LinIsing.UISDC.RealSpin.Spin.uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.uniform_mode"
#check @LinIsing.UISDC.RealSpin.Spin.uniform_mode
#print axioms LinIsing.UISDC.RealSpin.Spin.uniform_mode
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.uniform_mode"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.uniform_ne"
#check @LinIsing.UISDC.RealSpin.Spin.uniform_ne
#print axioms LinIsing.UISDC.RealSpin.Spin.uniform_ne
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.uniform_ne"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.uniform_perm"
#check @LinIsing.UISDC.RealSpin.Spin.uniform_perm
#print axioms LinIsing.UISDC.RealSpin.Spin.uniform_perm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.uniform_perm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.uniform_pq"
#check @LinIsing.UISDC.RealSpin.Spin.uniform_pq
#print axioms LinIsing.UISDC.RealSpin.Spin.uniform_pq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.uniform_pq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.value"
#check @LinIsing.UISDC.RealSpin.Spin.value
#print axioms LinIsing.UISDC.RealSpin.Spin.value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.value_cast"
#check @LinIsing.UISDC.RealSpin.Spin.value_cast
#print axioms LinIsing.UISDC.RealSpin.Spin.value_cast
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.value_cast"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.vertical"
#check @LinIsing.UISDC.RealSpin.Spin.vertical
#print axioms LinIsing.UISDC.RealSpin.Spin.vertical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.vertical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.verticalSum"
#check @LinIsing.UISDC.RealSpin.Spin.verticalSum
#print axioms LinIsing.UISDC.RealSpin.Spin.verticalSum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.verticalSum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.vertical_agrees"
#check @LinIsing.UISDC.RealSpin.Spin.vertical_agrees
#print axioms LinIsing.UISDC.RealSpin.Spin.vertical_agrees
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.vertical_agrees"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.vertical_parity"
#check @LinIsing.UISDC.RealSpin.Spin.vertical_parity
#print axioms LinIsing.UISDC.RealSpin.Spin.vertical_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.vertical_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.wave"
#check @LinIsing.UISDC.RealSpin.Spin.wave
#print axioms LinIsing.UISDC.RealSpin.Spin.wave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.wave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.waveFun"
#check @LinIsing.UISDC.RealSpin.Spin.waveFun
#print axioms LinIsing.UISDC.RealSpin.Spin.waveFun
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.waveFun"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.wave_adj"
#check @LinIsing.UISDC.RealSpin.Spin.wave_adj
#print axioms LinIsing.UISDC.RealSpin.Spin.wave_adj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.wave_adj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.wave_pair"
#check @LinIsing.UISDC.RealSpin.Spin.wave_pair
#print axioms LinIsing.UISDC.RealSpin.Spin.wave_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.wave_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.wave_smul"
#check @LinIsing.UISDC.RealSpin.Spin.wave_smul
#print axioms LinIsing.UISDC.RealSpin.Spin.wave_smul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.wave_smul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.wave_wave"
#check @LinIsing.UISDC.RealSpin.Spin.wave_wave
#print axioms LinIsing.UISDC.RealSpin.Spin.wave_wave
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.wave_wave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.word_pp"
#check @LinIsing.UISDC.RealSpin.Spin.word_pp
#print axioms LinIsing.UISDC.RealSpin.Spin.word_pp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.word_pp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Spin.word_pq"
#check @LinIsing.UISDC.RealSpin.Spin.word_pq
#print axioms LinIsing.UISDC.RealSpin.Spin.word_pq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Spin.word_pq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Local"
#check @LinIsing.UISDC.RealSpin.Two.Local
#print axioms LinIsing.UISDC.RealSpin.Two.Local
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Local"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.M"
#check @LinIsing.UISDC.RealSpin.Two.M
#print axioms LinIsing.UISDC.RealSpin.Two.M
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.M"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Obs"
#check @LinIsing.UISDC.RealSpin.Two.Obs
#print axioms LinIsing.UISDC.RealSpin.Two.Obs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Obs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Outside"
#check @LinIsing.UISDC.RealSpin.Two.Outside
#print axioms LinIsing.UISDC.RealSpin.Two.Outside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Outside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.P"
#check @LinIsing.UISDC.RealSpin.Two.P
#print axioms LinIsing.UISDC.RealSpin.Two.P
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.P"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive"
#check @LinIsing.UISDC.RealSpin.Two.Positive
#print axioms LinIsing.UISDC.RealSpin.Two.Positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.add"
#check @LinIsing.UISDC.RealSpin.Two.Positive.add
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.const"
#check @LinIsing.UISDC.RealSpin.Two.Positive.const
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.const
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.const"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.exp"
#check @LinIsing.UISDC.RealSpin.Two.Positive.exp
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.mul"
#check @LinIsing.UISDC.RealSpin.Two.Positive.mul
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.pow"
#check @LinIsing.UISDC.RealSpin.Two.Positive.pow
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.pow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.pow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.prod"
#check @LinIsing.UISDC.RealSpin.Two.Positive.prod
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.prod
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.prod"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.spin"
#check @LinIsing.UISDC.RealSpin.Two.Positive.spin
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Positive.sum"
#check @LinIsing.UISDC.RealSpin.Two.Positive.sum
#print axioms LinIsing.UISDC.RealSpin.Two.Positive.sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Positive.sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Row"
#check @LinIsing.UISDC.RealSpin.Two.Row
#print axioms LinIsing.UISDC.RealSpin.Two.Row
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Row"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.X"
#check @LinIsing.UISDC.RealSpin.Two.X
#print axioms LinIsing.UISDC.RealSpin.Two.X
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.X"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.Y"
#check @LinIsing.UISDC.RealSpin.Two.Y
#print axioms LinIsing.UISDC.RealSpin.Two.Y
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.Y"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.act_sum"
#check @LinIsing.UISDC.RealSpin.Two.act_sum
#print axioms LinIsing.UISDC.RealSpin.Two.act_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.act_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.alpha"
#check @LinIsing.UISDC.RealSpin.Two.alpha
#print axioms LinIsing.UISDC.RealSpin.Two.alpha
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.alpha"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.alpha_gt"
#check @LinIsing.UISDC.RealSpin.Two.alpha_gt
#print axioms LinIsing.UISDC.RealSpin.Two.alpha_gt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.alpha_gt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg"
#check @LinIsing.UISDC.RealSpin.Two.avg
#print axioms LinIsing.UISDC.RealSpin.Two.avg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_add'"
#check @LinIsing.UISDC.RealSpin.Two.avg_add'
#print axioms LinIsing.UISDC.RealSpin.Two.avg_add'
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_add'"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_const"
#check @LinIsing.UISDC.RealSpin.Two.avg_const
#print axioms LinIsing.UISDC.RealSpin.Two.avg_const
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_const"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_eq"
#check @LinIsing.UISDC.RealSpin.Two.avg_eq
#print axioms LinIsing.UISDC.RealSpin.Two.avg_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_mono"
#check @LinIsing.UISDC.RealSpin.Two.avg_mono
#print axioms LinIsing.UISDC.RealSpin.Two.avg_mono
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_mono"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_mono_sub"
#check @LinIsing.UISDC.RealSpin.Two.avg_mono_sub
#print axioms LinIsing.UISDC.RealSpin.Two.avg_mono_sub
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_mono_sub"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_pin_le"
#check @LinIsing.UISDC.RealSpin.Two.avg_pin_le
#print axioms LinIsing.UISDC.RealSpin.Two.avg_pin_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_pin_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_scale"
#check @LinIsing.UISDC.RealSpin.Two.avg_scale
#print axioms LinIsing.UISDC.RealSpin.Two.avg_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.avg_sum"
#check @LinIsing.UISDC.RealSpin.Two.avg_sum
#print axioms LinIsing.UISDC.RealSpin.Two.avg_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.avg_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.beta"
#check @LinIsing.UISDC.RealSpin.Two.beta
#print axioms LinIsing.UISDC.RealSpin.Two.beta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.beta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.beta_pos"
#check @LinIsing.UISDC.RealSpin.Two.beta_pos
#print axioms LinIsing.UISDC.RealSpin.Two.beta_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.beta_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.covariance_nonneg"
#check @LinIsing.UISDC.RealSpin.Two.covariance_nonneg
#print axioms LinIsing.UISDC.RealSpin.Two.covariance_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.covariance_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut"
#check @LinIsing.UISDC.RealSpin.Two.cut
#print axioms LinIsing.UISDC.RealSpin.Two.cut
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut_comparison"
#check @LinIsing.UISDC.RealSpin.Two.cut_comparison
#print axioms LinIsing.UISDC.RealSpin.Two.cut_comparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut_comparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut_den_pos"
#check @LinIsing.UISDC.RealSpin.Two.cut_den_pos
#print axioms LinIsing.UISDC.RealSpin.Two.cut_den_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut_den_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut_equality"
#check @LinIsing.UISDC.RealSpin.Two.cut_equality
#print axioms LinIsing.UISDC.RealSpin.Two.cut_equality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut_equality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut_exp"
#check @LinIsing.UISDC.RealSpin.Two.cut_exp
#print axioms LinIsing.UISDC.RealSpin.Two.cut_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.cut_numerator"
#check @LinIsing.UISDC.RealSpin.Two.cut_numerator
#print axioms LinIsing.UISDC.RealSpin.Two.cut_numerator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.cut_numerator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.gks_one"
#check @LinIsing.UISDC.RealSpin.Two.gks_one
#print axioms LinIsing.UISDC.RealSpin.Two.gks_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.gks_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.localX"
#check @LinIsing.UISDC.RealSpin.Two.localX
#print axioms LinIsing.UISDC.RealSpin.Two.localX
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.localX"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.localY"
#check @LinIsing.UISDC.RealSpin.Two.localY
#print axioms LinIsing.UISDC.RealSpin.Two.localY
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.localY"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.local_one"
#check @LinIsing.UISDC.RealSpin.Two.local_one
#print axioms LinIsing.UISDC.RealSpin.Two.local_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.local_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.local_pos"
#check @LinIsing.UISDC.RealSpin.Two.local_pos
#print axioms LinIsing.UISDC.RealSpin.Two.local_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.local_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.neg_pair"
#check @LinIsing.UISDC.RealSpin.Two.neg_pair
#print axioms LinIsing.UISDC.RealSpin.Two.neg_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.neg_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.new_weight"
#check @LinIsing.UISDC.RealSpin.Two.new_weight
#print axioms LinIsing.UISDC.RealSpin.Two.new_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.new_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.numerator"
#check @LinIsing.UISDC.RealSpin.Two.numerator
#print axioms LinIsing.UISDC.RealSpin.Two.numerator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.numerator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.numerator_pin_pos"
#check @LinIsing.UISDC.RealSpin.Two.numerator_pin_pos
#print axioms LinIsing.UISDC.RealSpin.Two.numerator_pin_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.numerator_pin_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.outside"
#check @LinIsing.UISDC.RealSpin.Two.outside
#print axioms LinIsing.UISDC.RealSpin.Two.outside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.outside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pack"
#check @LinIsing.UISDC.RealSpin.Two.pack
#print axioms LinIsing.UISDC.RealSpin.Two.pack
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pack"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pair_gks"
#check @LinIsing.UISDC.RealSpin.Two.pair_gks
#print axioms LinIsing.UISDC.RealSpin.Two.pair_gks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pair_gks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.partition"
#check @LinIsing.UISDC.RealSpin.Two.partition
#print axioms LinIsing.UISDC.RealSpin.Two.partition
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.partition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.partition_pos"
#check @LinIsing.UISDC.RealSpin.Two.partition_pos
#print axioms LinIsing.UISDC.RealSpin.Two.partition_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.partition_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.paste"
#check @LinIsing.UISDC.RealSpin.Two.paste
#print axioms LinIsing.UISDC.RealSpin.Two.paste
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.paste"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.paste_comp"
#check @LinIsing.UISDC.RealSpin.Two.paste_comp
#print axioms LinIsing.UISDC.RealSpin.Two.paste_comp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.paste_comp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.paste_inner"
#check @LinIsing.UISDC.RealSpin.Two.paste_inner
#print axioms LinIsing.UISDC.RealSpin.Two.paste_inner
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.paste_inner"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.paste_outer"
#check @LinIsing.UISDC.RealSpin.Two.paste_outer
#print axioms LinIsing.UISDC.RealSpin.Two.paste_outer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.paste_outer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin"
#check @LinIsing.UISDC.RealSpin.Two.pin
#print axioms LinIsing.UISDC.RealSpin.Two.pin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_avg_pos"
#check @LinIsing.UISDC.RealSpin.Two.pin_avg_pos
#print axioms LinIsing.UISDC.RealSpin.Two.pin_avg_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_avg_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_empty"
#check @LinIsing.UISDC.RealSpin.Two.pin_empty
#print axioms LinIsing.UISDC.RealSpin.Two.pin_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_eq"
#check @LinIsing.UISDC.RealSpin.Two.pin_eq
#print axioms LinIsing.UISDC.RealSpin.Two.pin_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_fuse"
#check @LinIsing.UISDC.RealSpin.Two.pin_fuse
#print axioms LinIsing.UISDC.RealSpin.Two.pin_fuse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_fuse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_le"
#check @LinIsing.UISDC.RealSpin.Two.pin_le
#print axioms LinIsing.UISDC.RealSpin.Two.pin_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_lower"
#check @LinIsing.UISDC.RealSpin.Two.pin_lower
#print axioms LinIsing.UISDC.RealSpin.Two.pin_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_mono"
#check @LinIsing.UISDC.RealSpin.Two.pin_mono
#print axioms LinIsing.UISDC.RealSpin.Two.pin_mono
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_mono"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_nonneg"
#check @LinIsing.UISDC.RealSpin.Two.pin_nonneg
#print axioms LinIsing.UISDC.RealSpin.Two.pin_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_paste"
#check @LinIsing.UISDC.RealSpin.Two.pin_paste
#print axioms LinIsing.UISDC.RealSpin.Two.pin_paste
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_paste"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pin_positive"
#check @LinIsing.UISDC.RealSpin.Two.pin_positive
#print axioms LinIsing.UISDC.RealSpin.Two.pin_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pin_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pinned_avg"
#check @LinIsing.UISDC.RealSpin.Two.pinned_avg
#print axioms LinIsing.UISDC.RealSpin.Two.pinned_avg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pinned_avg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pinned_inequality"
#check @LinIsing.UISDC.RealSpin.Two.pinned_inequality
#print axioms LinIsing.UISDC.RealSpin.Two.pinned_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pinned_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pinned_sum"
#check @LinIsing.UISDC.RealSpin.Two.pinned_sum
#print axioms LinIsing.UISDC.RealSpin.Two.pinned_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pinned_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure"
#check @LinIsing.UISDC.RealSpin.Two.pressure
#print axioms LinIsing.UISDC.RealSpin.Two.pressure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure_empty"
#check @LinIsing.UISDC.RealSpin.Two.pressure_empty
#print axioms LinIsing.UISDC.RealSpin.Two.pressure_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure_lower"
#check @LinIsing.UISDC.RealSpin.Two.pressure_lower
#print axioms LinIsing.UISDC.RealSpin.Two.pressure_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure_sandwich"
#check @LinIsing.UISDC.RealSpin.Two.pressure_sandwich
#print axioms LinIsing.UISDC.RealSpin.Two.pressure_sandwich
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure_sandwich"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure_tangent"
#check @LinIsing.UISDC.RealSpin.Two.pressure_tangent
#print axioms LinIsing.UISDC.RealSpin.Two.pressure_tangent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure_tangent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.pressure_upper"
#check @LinIsing.UISDC.RealSpin.Two.pressure_upper
#print axioms LinIsing.UISDC.RealSpin.Two.pressure_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.pressure_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.splitSpins"
#check @LinIsing.UISDC.RealSpin.Two.splitSpins
#print axioms LinIsing.UISDC.RealSpin.Two.splitSpins
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.splitSpins"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.subsystem"
#check @LinIsing.UISDC.RealSpin.Two.subsystem
#print axioms LinIsing.UISDC.RealSpin.Two.subsystem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.subsystem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.sum_split"
#check @LinIsing.UISDC.RealSpin.Two.sum_split
#print axioms LinIsing.UISDC.RealSpin.Two.sum_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.sum_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_cut"
#check @LinIsing.UISDC.RealSpin.Two.tilt_cut
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_cut
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_cut"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_empty"
#check @LinIsing.UISDC.RealSpin.Two.tilt_empty
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_exp"
#check @LinIsing.UISDC.RealSpin.Two.tilt_exp
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_mono"
#check @LinIsing.UISDC.RealSpin.Two.tilt_mono
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_mono
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_mono"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_scale"
#check @LinIsing.UISDC.RealSpin.Two.tilt_scale
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilt_sum"
#check @LinIsing.UISDC.RealSpin.Two.tilt_sum
#print axioms LinIsing.UISDC.RealSpin.Two.tilt_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilt_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilted"
#check @LinIsing.UISDC.RealSpin.Two.tilted
#print axioms LinIsing.UISDC.RealSpin.Two.tilted
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilted"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilted_eq"
#check @LinIsing.UISDC.RealSpin.Two.tilted_eq
#print axioms LinIsing.UISDC.RealSpin.Two.tilted_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilted_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.tilted_nonneg"
#check @LinIsing.UISDC.RealSpin.Two.tilted_nonneg
#print axioms LinIsing.UISDC.RealSpin.Two.tilted_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.tilted_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.transfer_equality"
#check @LinIsing.UISDC.RealSpin.Two.transfer_equality
#print axioms LinIsing.UISDC.RealSpin.Two.transfer_equality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.transfer_equality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.transfer_limits"
#check @LinIsing.UISDC.RealSpin.Two.transfer_limits
#print axioms LinIsing.UISDC.RealSpin.Two.transfer_limits
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.transfer_limits"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.twin"
#check @LinIsing.UISDC.RealSpin.Two.twin
#print axioms LinIsing.UISDC.RealSpin.Two.twin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.twin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.twin_pin"
#check @LinIsing.UISDC.RealSpin.Two.twin_pin
#print axioms LinIsing.UISDC.RealSpin.Two.twin_pin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.twin_pin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Two.unpinned"
#check @LinIsing.UISDC.RealSpin.Two.unpinned
#print axioms LinIsing.UISDC.RealSpin.Two.unpinned
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Two.unpinned"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Four"
#check @LinIsing.UISDC.RealSpin.Wick.Four
#print axioms LinIsing.UISDC.RealSpin.Wick.Four
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Four"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Four.diag"
#check @LinIsing.UISDC.RealSpin.Wick.Four.diag
#print axioms LinIsing.UISDC.RealSpin.Wick.Four.diag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Four.diag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Four.flip"
#check @LinIsing.UISDC.RealSpin.Wick.Four.flip
#print axioms LinIsing.UISDC.RealSpin.Wick.Four.flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Four.flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Four.four"
#check @LinIsing.UISDC.RealSpin.Wick.Four.four
#print axioms LinIsing.UISDC.RealSpin.Wick.Four.four
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Four.four"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Four.offdiag"
#check @LinIsing.UISDC.RealSpin.Wick.Four.offdiag
#print axioms LinIsing.UISDC.RealSpin.Wick.Four.offdiag
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Four.offdiag"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes"
#check @LinIsing.UISDC.RealSpin.Wick.Modes
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes.cross"
#check @LinIsing.UISDC.RealSpin.Wick.Modes.cross
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes.cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes.cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes.left"
#check @LinIsing.UISDC.RealSpin.Wick.Modes.left
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes.left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes.left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes.nilp"
#check @LinIsing.UISDC.RealSpin.Wick.Modes.nilp
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes.nilp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes.nilp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes.right"
#check @LinIsing.UISDC.RealSpin.Wick.Modes.right
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes.right
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes.right"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.Modes.skew"
#check @LinIsing.UISDC.RealSpin.Wick.Modes.skew
#print axioms LinIsing.UISDC.RealSpin.Wick.Modes.skew
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.Modes.skew"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.moment"
#check @LinIsing.UISDC.RealSpin.Wick.moment
#print axioms LinIsing.UISDC.RealSpin.Wick.moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.nextM"
#check @LinIsing.UISDC.RealSpin.Wick.nextM
#print axioms LinIsing.UISDC.RealSpin.Wick.nextM
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.nextM"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.nextW"
#check @LinIsing.UISDC.RealSpin.Wick.nextW
#print axioms LinIsing.UISDC.RealSpin.Wick.nextW
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.nextW"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.nextY"
#check @LinIsing.UISDC.RealSpin.Wick.nextY
#print axioms LinIsing.UISDC.RealSpin.Wick.nextY
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.nextY"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.next_cross"
#check @LinIsing.UISDC.RealSpin.Wick.next_cross
#print axioms LinIsing.UISDC.RealSpin.Wick.next_cross
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.next_cross"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.next_form"
#check @LinIsing.UISDC.RealSpin.Wick.next_form
#print axioms LinIsing.UISDC.RealSpin.Wick.next_form
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.next_form"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.next_left"
#check @LinIsing.UISDC.RealSpin.Wick.next_left
#print axioms LinIsing.UISDC.RealSpin.Wick.next_left
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.next_left"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.next_modes"
#check @LinIsing.UISDC.RealSpin.Wick.next_modes
#print axioms LinIsing.UISDC.RealSpin.Wick.next_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.next_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.next_one"
#check @LinIsing.UISDC.RealSpin.Wick.next_one
#print axioms LinIsing.UISDC.RealSpin.Wick.next_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.next_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.nextφ"
#check @LinIsing.UISDC.RealSpin.Wick.nextφ
#print axioms LinIsing.UISDC.RealSpin.Wick.nextφ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.nextφ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.pairProd"
#check @LinIsing.UISDC.RealSpin.Wick.pairProd
#print axioms LinIsing.UISDC.RealSpin.Wick.pairProd
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.pairProd"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.Wick.product_rule"
#check @LinIsing.UISDC.RealSpin.Wick.product_rule
#print axioms LinIsing.UISDC.RealSpin.Wick.product_rule
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.Wick.product_rule"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.diagonal_phase"
#check @LinIsing.UISDC.RealSpin.diagonal_phase
#print axioms LinIsing.UISDC.RealSpin.diagonal_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.diagonal_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.field_of_scalar"
#check @LinIsing.UISDC.RealSpin.field_of_scalar
#print axioms LinIsing.UISDC.RealSpin.field_of_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.field_of_scalar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.iso_boundary"
#check @LinIsing.UISDC.RealSpin.iso_boundary
#print axioms LinIsing.UISDC.RealSpin.iso_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.iso_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.iso_ff"
#check @LinIsing.UISDC.RealSpin.iso_ff
#print axioms LinIsing.UISDC.RealSpin.iso_ff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.iso_ff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
#check @LinIsing.UISDC.RealSpin.isotropic_sites_and_response
#print axioms LinIsing.UISDC.RealSpin.isotropic_sites_and_response
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.manuscript_isotropic"
#check @LinIsing.UISDC.RealSpin.manuscript_isotropic
#print axioms LinIsing.UISDC.RealSpin.manuscript_isotropic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.manuscript_isotropic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.physical_magnetic_response"
#check @LinIsing.UISDC.RealSpin.physical_magnetic_response
#print axioms LinIsing.UISDC.RealSpin.physical_magnetic_response
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.physical_magnetic_response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.physical_seed"
#check @LinIsing.UISDC.RealSpin.physical_seed
#print axioms LinIsing.UISDC.RealSpin.physical_seed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.physical_seed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.physical_temperature_slice"
#check @LinIsing.UISDC.RealSpin.physical_temperature_slice
#print axioms LinIsing.UISDC.RealSpin.physical_temperature_slice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.physical_temperature_slice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.real_plane_expansion"
#check @LinIsing.UISDC.RealSpin.real_plane_expansion
#print axioms LinIsing.UISDC.RealSpin.real_plane_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.real_plane_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.real_spin_identification"
#check @LinIsing.UISDC.RealSpin.real_spin_identification
#print axioms LinIsing.UISDC.RealSpin.real_spin_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.real_spin_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.scalar_axis_limit"
#check @LinIsing.UISDC.RealSpin.scalar_axis_limit
#print axioms LinIsing.UISDC.RealSpin.scalar_axis_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.scalar_axis_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.scalar_expansion"
#check @LinIsing.UISDC.RealSpin.scalar_expansion
#print axioms LinIsing.UISDC.RealSpin.scalar_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.scalar_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.scalar_ff"
#check @LinIsing.UISDC.RealSpin.scalar_ff
#print axioms LinIsing.UISDC.RealSpin.scalar_ff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.scalar_ff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.short_of_scalar"
#check @LinIsing.UISDC.RealSpin.short_of_scalar
#print axioms LinIsing.UISDC.RealSpin.short_of_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.short_of_scalar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealSpin.slice_of_scalar"
#check @LinIsing.UISDC.RealSpin.slice_of_scalar
#print axioms LinIsing.UISDC.RealSpin.slice_of_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealSpin.slice_of_scalar"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.Sharp.exact_first"
#print LinIsing.ISO.Sharp.exact_first
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.Sharp.exact_first"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.Sharp.five_particle_and_full"
#print LinIsing.ISO.Sharp.five_particle_and_full
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.Sharp.five_particle_and_full"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.ISO.Sharp.revised_isotropic"
#print LinIsing.ISO.Sharp.revised_isotropic
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.ISO.Sharp.revised_isotropic"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
#print LinIsing.UISDC.RealSpin.isotropic_sites_and_response
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.RealSpin.isotropic_sites_and_response"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.RealSpin.manuscript_isotropic"
#print LinIsing.UISDC.RealSpin.manuscript_isotropic
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.RealSpin.manuscript_isotropic"
#paper_dependency_graph "ISO.graph.jsonl" [Complex.hasSum_deriv_of_summable_norm, Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le, Filter.EventuallyEq.deriv_eq, LinIsing.ISO.actual_constrained_damping_sum, LinIsing.ISO.actual_full_jet_uniform, LinIsing.ISO.actual_lower_poles_uniform, LinIsing.ISO.actual_particle_site_sum, LinIsing.ISO.actual_section_homotopy_tube, LinIsing.ISO.admitted_constrained_center, LinIsing.ISO.admitted_energy_interval, LinIsing.ISO.admitted_grid_has_least_order, LinIsing.ISO.admitted_grid_integral, LinIsing.ISO.admitted_near_energy, LinIsing.ISO.affine_graph_stokes, LinIsing.ISO.all_collision_annuli, LinIsing.ISO.all_section_angles_ae_off_walls, LinIsing.ISO.all_tail_site_jet_bounds, LinIsing.ISO.analytic_angular_integral, LinIsing.ISO.analytic_disk_submean, LinIsing.ISO.analytic_energy_derivative, LinIsing.ISO.analytic_exp_dslope, LinIsing.ISO.analytic_glue_real_axis, LinIsing.ISO.analytic_graph_cubature, LinIsing.ISO.analytic_product_chain_jet, LinIsing.ISO.analytic_weighted_compact_graph, LinIsing.ISO.angularDenominatorLine_analyticAt_zero, LinIsing.ISO.angularDenominatorLine_eq_exp, LinIsing.ISO.angularDenominatorLine_real_jet, LinIsing.ISO.angularEntry_area, LinIsing.ISO.angularGap_inverse_area, LinIsing.ISO.angularPartial_analytic, LinIsing.ISO.angularPartial_hasDerivAt, LinIsing.ISO.angularRowNorm_area, LinIsing.ISO.angular_integral_neg, LinIsing.ISO.angular_mass_pos, LinIsing.ISO.angular_row_log_mean, LinIsing.ISO.angular_taylor_coeffs, LinIsing.ISO.annulus_profile_le, LinIsing.ISO.below_critical_actual_jet_uniform, LinIsing.ISO.boundaryPhase_le_endpoint, LinIsing.ISO.boundary_coordinate_trace, LinIsing.ISO.boundary_for_real_continued_beta, LinIsing.ISO.boundary_reciprocal_roots, LinIsing.ISO.bounded_analytic_ray, LinIsing.ISO.bounded_section_tube, LinIsing.ISO.canceled_pair_analyticAt, LinIsing.ISO.canceled_pair_eq_H, LinIsing.ISO.carry_zero_to_collar, LinIsing.ISO.cauchy_det, LinIsing.ISO.cellGraph_eq_physical, LinIsing.ISO.centered_profile_sum, LinIsing.ISO.chain_coefficient_analytic, LinIsing.ISO.chain_coefficient_leading, LinIsing.ISO.chartB_analytic, LinIsing.ISO.chartD_analytic, LinIsing.ISO.chartNumerator_at_center, LinIsing.ISO.chartRoot_regular, LinIsing.ISO.chart_angle_difference, LinIsing.ISO.chart_pair_factor, LinIsing.ISO.chart_pole_uniform_majorant, LinIsing.ISO.chart_product_factor, LinIsing.ISO.chart_recovers_temperature, LinIsing.ISO.chebyshev_root_real_interval, LinIsing.ISO.clear_reciprocal_relation, LinIsing.ISO.cleared_jet_identity, LinIsing.ISO.cleared_jet_nonzero, LinIsing.ISO.closed_form_box_boundary, LinIsing.ISO.collisionCenters_mem, LinIsing.ISO.collisionCutoff_inside, LinIsing.ISO.collisionCutoff_smooth, LinIsing.ISO.collisionDenominator_axis_jet, LinIsing.ISO.collision_chart_mean, LinIsing.ISO.collision_graph_angular_jet, LinIsing.ISO.collision_joint_expansion, LinIsing.ISO.collision_mem_finite_energies, LinIsing.ISO.collision_order_one_impossible, LinIsing.ISO.collision_quadratic_constants_pos, LinIsing.ISO.collision_sector_bound, LinIsing.ISO.commonCenterPhase_formula, LinIsing.ISO.commonCenterPhase_ne_zero, LinIsing.ISO.compact_common_translation, LinIsing.ISO.compact_graph_nonvanishing, LinIsing.ISO.compact_graph_phase, LinIsing.ISO.compact_mixed_graph, LinIsing.ISO.compact_regular_bulk_tube, LinIsing.ISO.compact_site_first_bound, LinIsing.ISO.compact_slit_factors, LinIsing.ISO.compact_two_parameter_estimate, LinIsing.ISO.complete_chart_section, LinIsing.ISO.complete_critical_chart_divergence, LinIsing.ISO.complete_critical_particle_divergence, LinIsing.ISO.complete_subcritical_chart_bound, LinIsing.ISO.complete_subcritical_particle_bound, LinIsing.ISO.constant_graph_pole_iff, LinIsing.ISO.constrainedCenterFamily_compact, LinIsing.ISO.constrainedPoints_shift, LinIsing.ISO.constrained_center_strict, LinIsing.ISO.constrained_density_factor, LinIsing.ISO.constrained_graph_character, LinIsing.ISO.constrained_graph_imaginary_sum, LinIsing.ISO.constrained_pole_exclusion, LinIsing.ISO.constrained_real_pole_locus, LinIsing.ISO.continued_phase_endpoint, LinIsing.ISO.continued_phase_exterior, LinIsing.ISO.continued_phase_interior, LinIsing.ISO.continuous_zero_from_high_collisions, LinIsing.ISO.contourProfile_abs_le, LinIsing.ISO.contourProfile_circle_endpoints, LinIsing.ISO.contourProfile_inner, LinIsing.ISO.contourProfile_left_line, LinIsing.ISO.contourProfile_right, LinIsing.ISO.contourProfile_right_line, LinIsing.ISO.coordinate_on_region, LinIsing.ISO.cosineSite_eq_siteCoefficient, LinIsing.ISO.criticalAnnulus_diverges, LinIsing.ISO.criticalOrder_even, LinIsing.ISO.criticalOrder_exceeds, LinIsing.ISO.criticalOrder_le_iff, LinIsing.ISO.criticalOrder_odd, LinIsing.ISO.critical_profile_radial, LinIsing.ISO.cube_time_swap_integrable, LinIsing.ISO.cutoff_jet_split, LinIsing.ISO.deformedSpectral_im, LinIsing.ISO.dense_arbitrarily_high_first_order, LinIsing.ISO.derivativePhase_formula, LinIsing.ISO.derivativePhase_ne_zero, LinIsing.ISO.diagonal_is_collision, LinIsing.ISO.diskRoot_analytic_offSegment, LinIsing.ISO.diskRoot_spec, LinIsing.ISO.diskRoot_unique, LinIsing.ISO.disk_row_jensen, LinIsing.ISO.distinct_direction_exists, LinIsing.ISO.divergent_norm_add_bounded, LinIsing.ISO.dividedPair_at_center, LinIsing.ISO.doubleCircleCoefficient_swap, LinIsing.ISO.doubleCircle_eq_physical_site, LinIsing.ISO.doubleDensity_swap, LinIsing.ISO.endpoint_damping_dominates, LinIsing.ISO.endpoint_im_lower, LinIsing.ISO.endpoint_im_over_damping, LinIsing.ISO.endpoint_phase_inequality, LinIsing.ISO.endpoint_profile_product, LinIsing.ISO.energyPartial_analytic, LinIsing.ISO.energyQuotient_deriv, LinIsing.ISO.energy_derivative_nonzero, LinIsing.ISO.energy_im_sign, LinIsing.ISO.energy_mem_slit, LinIsing.ISO.energy_real_gt_two, LinIsing.ISO.energy_taylor_coeff, LinIsing.ISO.even_annulus_value, LinIsing.ISO.even_critical_radialExponent, LinIsing.ISO.eventual_chart_separation, LinIsing.ISO.every_angle_interval_hits, LinIsing.ISO.every_collision_center, LinIsing.ISO.exact_collision_homotopy_germ, LinIsing.ISO.exists_least_of_hit, LinIsing.ISO.exponential_real_initial, LinIsing.ISO.extended_tail_site_continuous, LinIsing.ISO.extension_neighborhood, LinIsing.ISO.exterior_beta_sheet_of_continuation, LinIsing.ISO.exterior_beta_unit_germ, LinIsing.ISO.exterior_phase_inequality, LinIsing.ISO.exterior_spectral_gt_one, LinIsing.ISO.finite_chart_piece_identity, LinIsing.ISO.finite_collision_angles, LinIsing.ISO.finite_head_formula, LinIsing.ISO.finite_minus_magnetization, LinIsing.ISO.finite_particle_cutoff_germ, LinIsing.ISO.finite_particle_ray_formula, LinIsing.ISO.finite_sum_norm_bounded, LinIsing.ISO.first_order_is_in_finite_head, LinIsing.ISO.first_separant_derivative, LinIsing.ISO.fixed_graph_pair_bound, LinIsing.ISO.fixed_phase_character, LinIsing.ISO.fixed_regular_constrained_graph, LinIsing.ISO.fixed_site_disk_from_gap, LinIsing.ISO.fullEnergy_analytic, LinIsing.ISO.full_energy_conj, LinIsing.ISO.full_energy_reflection, LinIsing.ISO.full_jet_at_one_head_index, LinIsing.ISO.gaussian_cube, LinIsing.ISO.gaussian_window, LinIsing.ISO.geometric_integral_compact, LinIsing.ISO.graphCubature_snoc, LinIsing.ISO.graphDerivativeMatrix_eq, LinIsing.ISO.graphEnergyAngle_continuousAt, LinIsing.ISO.graph_agrees_off_walls, LinIsing.ISO.graph_endpoint_inside, LinIsing.ISO.graph_factor_norm, LinIsing.ISO.graph_gaussian_integral, LinIsing.ISO.graph_jacobian, LinIsing.ISO.graph_pair_nonvanishing_near, LinIsing.ISO.graph_tube_transfer_bounds, LinIsing.ISO.grid_hits_avoiding_finite, LinIsing.ISO.grid_temperature_growth, LinIsing.ISO.head_index_of_order, LinIsing.ISO.highBeta_real_physical, LinIsing.ISO.high_beta_unit, LinIsing.ISO.high_near_origin_split, LinIsing.ISO.high_reduced_continuous_origin, LinIsing.ISO.high_root_factor_analytic, LinIsing.ISO.higher_orders_integrable_exponent, LinIsing.ISO.higher_particle_actual_jet_uniform, LinIsing.ISO.highest_energy_pole, LinIsing.ISO.highest_jet_argument, LinIsing.ISO.holomorphic_jet_of_real_axis, LinIsing.ISO.holomorphic_volume_closed, LinIsing.ISO.independent_critical_period_diverges, LinIsing.ISO.independent_polynomial_not_relation, LinIsing.ISO.independent_to_plane_integral, LinIsing.ISO.inner_physical_residue, LinIsing.ISO.inner_quadratic_factor, LinIsing.ISO.insidePhase_at_angle_deriv, LinIsing.ISO.insidePhase_boundary, LinIsing.ISO.insidePhase_eq_actual_upper, LinIsing.ISO.inside_damping_vertical_deriv, LinIsing.ISO.integral_interior_chebyshev_zero, LinIsing.ISO.interior_phase_inequality, LinIsing.ISO.interior_phase_linear_bound, LinIsing.ISO.inverse_energy_chart, LinIsing.ISO.iterated_deriv_normal_sum, LinIsing.ISO.iterated_weighted_graph_derivative, LinIsing.ISO.jetGrowth_congr_germs, LinIsing.ISO.jetGrowth_congr_path, LinIsing.ISO.jetGrowth_obstructs_extension, LinIsing.ISO.jet_arguments_analytic, LinIsing.ISO.jet_arguments_hasDeriv, LinIsing.ISO.jet_velocity_eval, LinIsing.ISO.least_order_at_least_two, LinIsing.ISO.least_order_unique, LinIsing.ISO.least_particle_bounds, LinIsing.ISO.least_relation_exists, LinIsing.ISO.least_relation_top_degree, LinIsing.ISO.least_resonance_all_annuli, LinIsing.ISO.least_separant_germ_nonzero, LinIsing.ISO.lift_jet_evaluation, LinIsing.ISO.liftedAngle_at_real, LinIsing.ISO.liftedAngle_first_jet, LinIsing.ISO.liftedAngle_second_jet, LinIsing.ISO.liftedBulkDensity_analytic, LinIsing.ISO.lifted_bulk_int_periods, LinIsing.ISO.local_center_angle_concavity, LinIsing.ISO.local_chart_window_analytic, LinIsing.ISO.local_energy_damping, LinIsing.ISO.local_vertical_cubic, LinIsing.ISO.log_norm_hasDerivAt, LinIsing.ISO.low_exp_analytic_outside, LinIsing.ISO.lower_poles_integrable_exponent, LinIsing.ISO.lower_polynomial_same_ray, LinIsing.ISO.minus_bond_reversed, LinIsing.ISO.minus_gibbs_flip, LinIsing.ISO.minus_spin_reversed, LinIsing.ISO.multiplier_unit, LinIsing.ISO.near_chart_quotient_analytic, LinIsing.ISO.no_grid_endpoint_any_order, LinIsing.ISO.nonempty_finite_sum_diverges, LinIsing.ISO.norm_diverges_of_rotated_real, LinIsing.ISO.normalization_inverse_at_zero, LinIsing.ISO.normalized_fourth_roots, LinIsing.ISO.normalized_no_germ_relation, LinIsing.ISO.normalized_reduced_formula, LinIsing.ISO.normalized_series_analytic_zero, LinIsing.ISO.normalized_statistical_identity, LinIsing.ISO.observable_multiplier_eq, LinIsing.ISO.odd_annulus_value, LinIsing.ISO.odd_critical_radialExponent, LinIsing.ISO.off_axes_energy_data, LinIsing.ISO.off_axes_ne_zero, LinIsing.ISO.off_axes_near_unit, LinIsing.ISO.onGrid_exp_iff, LinIsing.ISO.on_translated_piece, LinIsing.ISO.oneBody_at_interior_angle, LinIsing.ISO.oneBody_exp_neg, LinIsing.ISO.one_particle_exact, LinIsing.ISO.opposite_shared_faces_cancel, LinIsing.ISO.order_without_collision_extension, LinIsing.ISO.ordered_minus_connected_sum, LinIsing.ISO.ordered_physical_tail_sum, LinIsing.ISO.ordered_site_identity, LinIsing.ISO.originalGraphJacobian_ae_bound, LinIsing.ISO.originalGraphJacobian_measurable, LinIsing.ISO.original_coordinate_ray_limit, LinIsing.ISO.original_physical_coordinate, LinIsing.ISO.original_section_stokes, LinIsing.ISO.original_spatial_integrable, LinIsing.ISO.other_particle_bound, LinIsing.ISO.outer_pair_inner_circle, LinIsing.ISO.parityCharacter_value, LinIsing.ISO.particle_majorant_summable, LinIsing.ISO.particle_one_quotient, LinIsing.ISO.particle_reflection, LinIsing.ISO.partition_of_graph_integrals, LinIsing.ISO.periodic_graph_in_section, LinIsing.ISO.perturbed_site_weight, LinIsing.ISO.phaseCurvature_neg, LinIsing.ISO.phaseExponential_collision, LinIsing.ISO.phaseSlope_hasDerivAt, LinIsing.ISO.phase_damping_imaginary_formula, LinIsing.ISO.phase_graph_pointwise, LinIsing.ISO.phase_hasDerivAt, LinIsing.ISO.physicalDamping_continuousAt, LinIsing.ISO.physicalDamping_pos, LinIsing.ISO.physicalPlaneMeasure_haar, LinIsing.ISO.physical_angular_reciprocals, LinIsing.ISO.physical_beta_exponentials, LinIsing.ISO.physical_center_energyPartial, LinIsing.ISO.physical_center_phase, LinIsing.ISO.physical_chart_denominator_gap, LinIsing.ISO.physical_chart_density_germ, LinIsing.ISO.physical_collision_chart_jacobian, LinIsing.ISO.physical_complete_top_cutoff, LinIsing.ISO.physical_constrained_damping, LinIsing.ISO.physical_constrained_graph_factors, LinIsing.ISO.physical_constrained_graph_integral, LinIsing.ISO.physical_constrained_homotopy_analytic, LinIsing.ISO.physical_contour_gaps, LinIsing.ISO.physical_cosine_site_input, LinIsing.ISO.physical_cutoff_complement, LinIsing.ISO.physical_det_row_bound, LinIsing.ISO.physical_determinant_identity, LinIsing.ISO.physical_diskRoot_tendsto_endpoint, LinIsing.ISO.physical_domains, LinIsing.ISO.physical_double_residues, LinIsing.ISO.physical_energyPartial_ray_rate, LinIsing.ISO.physical_field_boundary, LinIsing.ISO.physical_field_dt, LinIsing.ISO.physical_field_identification, LinIsing.ISO.physical_first_resonance, LinIsing.ISO.physical_fixed_graph_germ, LinIsing.ISO.physical_fixed_graph_upper_tube, LinIsing.ISO.physical_fourier_site_input, LinIsing.ISO.physical_gamma_root, LinIsing.ISO.physical_graph_line_integral, LinIsing.ISO.physical_head_analytic, LinIsing.ISO.physical_head_tail_split, LinIsing.ISO.physical_highest_pole, LinIsing.ISO.physical_initial_section_ae, LinIsing.ISO.physical_jet_head_tail_split, LinIsing.ISO.physical_local_chart_jets, LinIsing.ISO.physical_main, LinIsing.ISO.physical_no_germ_relation, LinIsing.ISO.physical_observable_jet, LinIsing.ISO.physical_observable_resonance, LinIsing.ISO.physical_observable_traces, LinIsing.ISO.physical_order_site_absolute, LinIsing.ISO.physical_pair_bound, LinIsing.ISO.physical_pair_eq_H, LinIsing.ISO.physical_particle_conj, LinIsing.ISO.physical_particle_of_site_summable, LinIsing.ISO.physical_particle_slit_analytic, LinIsing.ISO.physical_phase_estimate, LinIsing.ISO.physical_phase_order_positive, LinIsing.ISO.physical_polar_formula, LinIsing.ISO.physical_polynomial_trace, LinIsing.ISO.physical_prefactor_unit, LinIsing.ISO.physical_prolongation_collar, LinIsing.ISO.physical_pullback_closed, LinIsing.ISO.physical_real_section_density, LinIsing.ISO.physical_reduced_analytic_off_zero, LinIsing.ISO.physical_reduced_boundary, LinIsing.ISO.physical_reduced_dt, LinIsing.ISO.physical_reduced_identification, LinIsing.ISO.physical_regular_energy_traces, LinIsing.ISO.physical_regular_graph_integral, LinIsing.ISO.physical_regular_section_tube, LinIsing.ISO.physical_root_joint_analytic, LinIsing.ISO.physical_separant, LinIsing.ISO.physical_series_dt, LinIsing.ISO.physical_series_germ, LinIsing.ISO.physical_signed_jet_norm, LinIsing.ISO.physical_site_analytic, LinIsing.ISO.physical_site_derivative_bound, LinIsing.ISO.physical_site_disk_bound, LinIsing.ISO.physical_site_disk_density, LinIsing.ISO.physical_site_disk_germs, LinIsing.ISO.physical_site_interchange, LinIsing.ISO.physical_site_max_bound, LinIsing.ISO.physical_site_real_interchange, LinIsing.ISO.physical_site_sum_first_coordinate, LinIsing.ISO.physical_site_sum_second_coordinate, LinIsing.ISO.physical_site_tail, LinIsing.ISO.physical_site_upperJet_continuous, LinIsing.ISO.physical_tail_same_ray, LinIsing.ISO.physical_top_annulus_diverges, LinIsing.ISO.physical_top_pole_limit, LinIsing.ISO.physical_top_pole_radial_rates, LinIsing.ISO.physical_top_pole_rates, LinIsing.ISO.physical_total_angle_integral, LinIsing.ISO.physical_transcendence_over_rational_functions, LinIsing.ISO.physical_unit_root_arg, LinIsing.ISO.physical_upper_graph_analytic, LinIsing.ISO.physical_vandermonde_on_plane, LinIsing.ISO.planeVandermonde_nonneg, LinIsing.ISO.planeVandermonde_smul, LinIsing.ISO.polar_vandermonde_integral, LinIsing.ISO.poleNumerator_analytic, LinIsing.ISO.poleNumerator_split, LinIsing.ISO.pole_in_double_disk_area, LinIsing.ISO.polynomial_curve_analytic, LinIsing.ISO.polynomial_curve_derivative, LinIsing.ISO.polynomial_evaluation_limit, LinIsing.ISO.polynomial_of_rational_germ, LinIsing.ISO.polynomial_ray_bound, LinIsing.ISO.positive_collision_section_germ, LinIsing.ISO.positive_degree_partial, LinIsing.ISO.positive_region_geometry, LinIsing.ISO.positive_section_graph_analytic, LinIsing.ISO.product_graph_stokes, LinIsing.ISO.profileHomotopy_axis_period, LinIsing.ISO.profileHomotopy_distance, LinIsing.ISO.profileHomotopy_fderiv, LinIsing.ISO.profileHomotopy_physical, LinIsing.ISO.profileHomotopy_smooth, LinIsing.ISO.profile_endpoint_rigid, LinIsing.ISO.profiles_agree_off_walls, LinIsing.ISO.rational_germ_iff_cleared, LinIsing.ISO.rational_germ_of_polynomial, LinIsing.ISO.rational_of_attached_evaluation, LinIsing.ISO.raw_pair_squared, LinIsing.ISO.raw_site_integral_eq, LinIsing.ISO.ray_bound_from_upper_extension, LinIsing.ISO.ray_denominator_ratio, LinIsing.ISO.ray_relative_error, LinIsing.ISO.ray_taylor_coeff, LinIsing.ISO.realTangentEquiv, LinIsing.ISO.real_circle_root, LinIsing.ISO.real_double_gap, LinIsing.ISO.real_double_radius, LinIsing.ISO.real_site_expansion_raw, LinIsing.ISO.realize_finite_jet, LinIsing.ISO.reciprocal_analytic, LinIsing.ISO.reciprocal_derivative, LinIsing.ISO.reciprocal_gap_in_disk, LinIsing.ISO.reciprocal_involutive, LinIsing.ISO.reciprocal_jet_evaluation, LinIsing.ISO.reciprocal_relation_nonzero, LinIsing.ISO.reflect_at_lower, LinIsing.ISO.reflect_at_upper, LinIsing.ISO.reflect_continuous_on_axis, LinIsing.ISO.reflected_constrained_density, LinIsing.ISO.regularChartRegion_excludes, LinIsing.ISO.regularCutoff_properties, LinIsing.ISO.regular_finite_head_disk, LinIsing.ISO.regular_partition_on_cube, LinIsing.ISO.relative_transfer_bound, LinIsing.ISO.remove_unused_last, LinIsing.ISO.repeated_separant_identity, LinIsing.ISO.residue_circleMean, LinIsing.ISO.resonant_upperRoot_power, LinIsing.ISO.rotated_top_integral, LinIsing.ISO.rotated_top_pole_lower, LinIsing.ISO.schwarz_reflect_zero_trace, LinIsing.ISO.second_derivative_phase, LinIsing.ISO.sectionBulk_axis_period, LinIsing.ISO.section_bulk_int_periods, LinIsing.ISO.selected_energy_analytic, LinIsing.ISO.selected_site_sum, LinIsing.ISO.separant_collar_analytic, LinIsing.ISO.series_transcendence_over_rational_functions, LinIsing.ISO.shared_face_tangent, LinIsing.ISO.sheetRoot_at_oscillator, LinIsing.ISO.shell_weight_summable, LinIsing.ISO.shifted_homotopy_volume, LinIsing.ISO.signed_approach, LinIsing.ISO.signed_resonance_growth, LinIsing.ISO.sine_half_difference, LinIsing.ISO.sinh_half_sum, LinIsing.ISO.siteBase_continuous, LinIsing.ISO.siteBase_continuous_slit, LinIsing.ISO.siteCoefficient_as_fourier, LinIsing.ISO.siteCoefficient_eq_marginal, LinIsing.ISO.siteLiftDensity_analytic, LinIsing.ISO.siteLiftDensity_periodic, LinIsing.ISO.siteOuterDensity_analytic, LinIsing.ISO.siteOuter_unit, LinIsing.ISO.site_cauchy_envelope, LinIsing.ISO.site_centers_full_slope, LinIsing.ISO.site_even_second, LinIsing.ISO.site_factor_Gaussian, LinIsing.ISO.site_fourierCoefficient, LinIsing.ISO.site_gaussian_with_origin, LinIsing.ISO.site_graph_physical, LinIsing.ISO.site_particle_majorant_summable, LinIsing.ISO.site_shell_card_succ, LinIsing.ISO.site_shell_radius_factor, LinIsing.ISO.small_bulk_density, LinIsing.ISO.small_full_energy_bound, LinIsing.ISO.small_oneBody, LinIsing.ISO.small_pairSquared, LinIsing.ISO.small_particle_bound, LinIsing.ISO.small_physical_root, LinIsing.ISO.smaller_orders_nonresonant, LinIsing.ISO.smoothContourProfile_uniform_deriv, LinIsing.ISO.smoothPeriodicProfile_deriv, LinIsing.ISO.smoothPeriodicProfile_error, LinIsing.ISO.smoothPeriodicProfile_smooth, LinIsing.ISO.smooth_jacobian_bound, LinIsing.ISO.smooth_periodic_graph_stokes, LinIsing.ISO.spectator_pair_analytic, LinIsing.ISO.split_independent_evaluation, LinIsing.ISO.stable_transfer_gap, LinIsing.ISO.subcritical_profile_integrable, LinIsing.ISO.tailEnergy_analytic, LinIsing.ISO.tail_lattice_majorant_summable, LinIsing.ISO.tangentPhaseSlope_deriv_zero, LinIsing.ISO.tangentPlane_finrank, LinIsing.ISO.tangent_norm_sq_le, LinIsing.ISO.taylor_mixed_uniform, LinIsing.ISO.temperature_chart_upper_limit, LinIsing.ISO.temperature_domain_open, LinIsing.ISO.tilted_offset_germ, LinIsing.ISO.tilted_ray_upper, LinIsing.ISO.torusMean_annular, LinIsing.ISO.torusMean_pi_shift, LinIsing.ISO.torusMean_snoc, LinIsing.ISO.torus_physical_residues, LinIsing.ISO.totalAngleMarginal_continuous, LinIsing.ISO.total_jet_derivative, LinIsing.ISO.trace_norm_annulus, LinIsing.ISO.trace_zero_on_selected_ray, LinIsing.ISO.transfer_log_energy_line, LinIsing.ISO.translated_pairs_analytic, LinIsing.ISO.true_grid_in_unit_neighborhood, LinIsing.ISO.twice_pairCount_add, LinIsing.ISO.two_sided_geometric, LinIsing.ISO.uniform_cutoff_integral_bound, LinIsing.ISO.uniform_graph_velocity, LinIsing.ISO.unit_pullback_growth, LinIsing.ISO.unit_trace_chebyshev, LinIsing.ISO.unrestricted_collar_trace, LinIsing.ISO.upperJet_from_germ, LinIsing.ISO.upperJet_site_value, LinIsing.ISO.upperRoot_at_angle_exp, LinIsing.ISO.upperRoot_eq_diskRoot_near_angle, LinIsing.ISO.upperRoot_hasDerivAt_angle, LinIsing.ISO.upper_axis_identity, LinIsing.ISO.upper_disk_identification, LinIsing.ISO.upper_disk_siteJets, LinIsing.ISO.upper_local_equality, LinIsing.ISO.upper_quadratic_coercive, LinIsing.ISO.upper_temperature_chart_germ, LinIsing.ISO.vandermonde_upper, LinIsing.ISO.vertical_imaginary_cubic, LinIsing.ISO.volume_approximation_ae_eventually, LinIsing.ISO.wrapped_collision_implies_independent_constant, LinIsing.ISO.wrapped_constrained_mem, LinIsing.ISO.zero_collar_returns, LinIsing.ISO.zero_field_pair_pure_phases, LinIsing.ISO.zero_magnetization_square_limit, LinIsing.ISO.zero_upper_interval_returns, LinIsing.ManuscriptCauchy.kernel_cauchy, LinIsing.ManuscriptCauchy.two_alternants, LinIsing.ManuscriptCauchy.two_family_cauchy, LinIsing.ManuscriptContours.annular_angle_integral, LinIsing.ManuscriptContours.annular_circle_average, LinIsing.ManuscriptHadamard.row_hadamard, LinIsing.UISDC.CircleLogs.analytic_log_submean, LinIsing.UISDC.EnergyField.genuine_local_slope, LinIsing.UISDC.EnergyField.negative_local_upper, LinIsing.UISDC.EnergyField.physical_box_covariance, LinIsing.UISDC.EnergyField.plus_uniform_secant, LinIsing.UISDC.EnergyField.reflected_plus_order, LinIsing.UISDC.EnergyField.signed_box_limit, LinIsing.UISDC.EnergyField.two_sided_from_flip, LinIsing.UISDC.EqualRatio.diagonal_published_site, LinIsing.UISDC.IsotropicResponse.energy_response, LinIsing.UISDC.IsotropicResponse.fixed_field_slope, LinIsing.UISDC.IsotropicResponse.isotropic_plane_series, LinIsing.UISDC.IsotropicResponse.manuscript_from_sources, LinIsing.UISDC.IsotropicResponse.physical_identifications, LinIsing.UISDC.IsotropicResponse.site_expansion, LinIsing.UISDC.RealPlane.unordered_plane_series, LinIsing.ISO.Sharp.AxisModel, LinIsing.ISO.Sharp.AxisModel.add, LinIsing.ISO.Sharp.AxisModel.analytic, LinIsing.ISO.Sharp.AxisModel.finSum, LinIsing.ISO.Sharp.D, LinIsing.ISO.Sharp.DH, LinIsing.ISO.Sharp.ExactFirst, LinIsing.ISO.Sharp.Expansion, LinIsing.ISO.Sharp.Five.A5, LinIsing.ISO.Sharp.Five.BStar, LinIsing.ISO.Sharp.Five.B_components, LinIsing.ISO.Sharp.Five.B_exact, LinIsing.ISO.Sharp.Five.B_rounding, LinIsing.ISO.Sharp.Five.G, LinIsing.ISO.Sharp.Five.H, LinIsing.ISO.Sharp.Five.P5, LinIsing.ISO.Sharp.Five.R, LinIsing.ISO.Sharp.Five.R_an, LinIsing.ISO.Sharp.Five.R_step, LinIsing.ISO.Sharp.Five.S15, LinIsing.ISO.Sharp.Five.S5, LinIsing.ISO.Sharp.Five.U, LinIsing.ISO.Sharp.Five.V, LinIsing.ISO.Sharp.Five.W, LinIsing.ISO.Sharp.Five.a, LinIsing.ISO.Sharp.Five.actual, LinIsing.ISO.Sharp.Five.actual_eq, LinIsing.ISO.Sharp.Five.all_upper_rays, LinIsing.ISO.Sharp.Five.angle_bounds, LinIsing.ISO.Sharp.Five.angle_product, LinIsing.ISO.Sharp.Five.angle_sum, LinIsing.ISO.Sharp.Five.appendixB, LinIsing.ISO.Sharp.Five.appendixB_both, LinIsing.ISO.Sharp.Five.attenuation, LinIsing.ISO.Sharp.Five.attenuation_42, LinIsing.ISO.Sharp.Five.avg, LinIsing.ISO.Sharp.Five.b, LinIsing.ISO.Sharp.Five.b_inside, LinIsing.ISO.Sharp.Five.base_all, LinIsing.ISO.Sharp.Five.both_series_jets, LinIsing.ISO.Sharp.Five.c5, LinIsing.ISO.Sharp.Five.centers, LinIsing.ISO.Sharp.Five.centers_iff, LinIsing.ISO.Sharp.Five.change_side, LinIsing.ISO.Sharp.Five.coeff, LinIsing.ISO.Sharp.Five.coefficient, LinIsing.ISO.Sharp.Five.conj_two_aux, LinIsing.ISO.Sharp.Five.constant_R, LinIsing.ISO.Sharp.Five.cos3, LinIsing.ISO.Sharp.Five.cos5, LinIsing.ISO.Sharp.Five.cos_a, LinIsing.ISO.Sharp.Five.cos_b, LinIsing.ISO.Sharp.Five.cos_five, LinIsing.ISO.Sharp.Five.direct, LinIsing.ISO.Sharp.Five.endpoints, LinIsing.ISO.Sharp.Five.exp_cos_ext, LinIsing.ISO.Sharp.Five.fifth, LinIsing.ISO.Sharp.Five.fifthRef, LinIsing.ISO.Sharp.Five.fifth_expansion, LinIsing.ISO.Sharp.Five.fifth_jet, LinIsing.ISO.Sharp.Five.fifth_lower, LinIsing.ISO.Sharp.Five.finite_reversion, LinIsing.ISO.Sharp.Five.first, LinIsing.ISO.Sharp.Five.fourth_as_two, LinIsing.ISO.Sharp.Five.fourth_parts, LinIsing.ISO.Sharp.Five.full, LinIsing.ISO.Sharp.Five.fullRef, LinIsing.ISO.Sharp.Five.full_expansion, LinIsing.ISO.Sharp.Five.full_jet, LinIsing.ISO.Sharp.Five.full_lower, LinIsing.ISO.Sharp.Five.gain, LinIsing.ISO.Sharp.Five.gain_range, LinIsing.ISO.Sharp.Five.gamma12, LinIsing.ISO.Sharp.Five.grid_cos, LinIsing.ISO.Sharp.Five.grids, LinIsing.ISO.Sharp.Five.half_step, LinIsing.ISO.Sharp.Five.k5, LinIsing.ISO.Sharp.Five.lagrange, LinIsing.ISO.Sharp.Five.lagrange_R, LinIsing.ISO.Sharp.Five.lowerHalf, LinIsing.ISO.Sharp.Five.lower_open, LinIsing.ISO.Sharp.Five.mid, LinIsing.ISO.Sharp.Five.mid_range, LinIsing.ISO.Sharp.Five.model_exact, LinIsing.ISO.Sharp.Five.model_jet, LinIsing.ISO.Sharp.Five.multiplicity, LinIsing.ISO.Sharp.Five.multiplier, LinIsing.ISO.Sharp.Five.nickel_angles, LinIsing.ISO.Sharp.Five.nickel_four, LinIsing.ISO.Sharp.Five.no_endpoint_any, LinIsing.ISO.Sharp.Five.no_three, LinIsing.ISO.Sharp.Five.normalized, LinIsing.ISO.Sharp.Five.offset, LinIsing.ISO.Sharp.Five.offset_bounds, LinIsing.ISO.Sharp.Five.offset_half, LinIsing.ISO.Sharp.Five.offset_sin, LinIsing.ISO.Sharp.Five.optimal_width, LinIsing.ISO.Sharp.Five.osc, LinIsing.ISO.Sharp.Five.physical_radial, LinIsing.ISO.Sharp.Five.polar_point, LinIsing.ISO.Sharp.Five.pole_jet, LinIsing.ISO.Sharp.Five.prod_z, LinIsing.ISO.Sharp.Five.radialCoeff, LinIsing.ISO.Sharp.Five.radialFifth, LinIsing.ISO.Sharp.Five.radialFull, LinIsing.ISO.Sharp.Five.radialGerms, LinIsing.ISO.Sharp.Five.radialPhysical, LinIsing.ISO.Sharp.Five.radial_changes, LinIsing.ISO.Sharp.Five.radial_each, LinIsing.ISO.Sharp.Five.radial_factor, LinIsing.ISO.Sharp.Five.radial_ident, LinIsing.ISO.Sharp.Five.radicand, LinIsing.ISO.Sharp.Five.radicand_im, LinIsing.ISO.Sharp.Five.radicand_norm, LinIsing.ISO.Sharp.Five.radicand_re, LinIsing.ISO.Sharp.Five.radius, LinIsing.ISO.Sharp.Five.radius_range, LinIsing.ISO.Sharp.Five.realExpansion, LinIsing.ISO.Sharp.Five.real_of_germ, LinIsing.ISO.Sharp.Five.reflected, LinIsing.ISO.Sharp.Five.reflected_half, LinIsing.ISO.Sharp.Five.reflected_slit, LinIsing.ISO.Sharp.Five.repeated_response, LinIsing.ISO.Sharp.Five.response, LinIsing.ISO.Sharp.Five.rightRay, LinIsing.ISO.Sharp.Five.right_slit, LinIsing.ISO.Sharp.Five.right_tendsto, LinIsing.ISO.Sharp.Five.sRadial, LinIsing.ISO.Sharp.Five.sStar, LinIsing.ISO.Sharp.Five.s_an, LinIsing.ISO.Sharp.Five.s_analytic, LinIsing.ISO.Sharp.Five.s_deriv, LinIsing.ISO.Sharp.Five.s_derivative, LinIsing.ISO.Sharp.Five.s_tanh, LinIsing.ISO.Sharp.Five.s_zero, LinIsing.ISO.Sharp.Five.singularTerm, LinIsing.ISO.Sharp.Five.slope_jet, LinIsing.ISO.Sharp.Five.star_diff, LinIsing.ISO.Sharp.Five.star_energy, LinIsing.ISO.Sharp.Five.star_fourth, LinIsing.ISO.Sharp.Five.star_im, LinIsing.ISO.Sharp.Five.star_ne, LinIsing.ISO.Sharp.Five.star_norm, LinIsing.ISO.Sharp.Five.star_off, LinIsing.ISO.Sharp.Five.star_re, LinIsing.ISO.Sharp.Five.star_square, LinIsing.ISO.Sharp.Five.swapped, LinIsing.ISO.Sharp.Five.taylor_one, LinIsing.ISO.Sharp.Five.toS, LinIsing.ISO.Sharp.Five.toS_zero, LinIsing.ISO.Sharp.Five.to_angle, LinIsing.ISO.Sharp.Five.transfer_lower, LinIsing.ISO.Sharp.Five.v_an, LinIsing.ISO.Sharp.Five.wChart, LinIsing.ISO.Sharp.Five.wEnergy, LinIsing.ISO.Sharp.Five.w_analytic, LinIsing.ISO.Sharp.Five.w_derivative, LinIsing.ISO.Sharp.Five.w_identity, LinIsing.ISO.Sharp.Five.w_identity_lower, LinIsing.ISO.Sharp.Five.w_lower, LinIsing.ISO.Sharp.Five.w_reflect, LinIsing.ISO.Sharp.Five.w_tendsto, LinIsing.ISO.Sharp.Five.w_transfer, LinIsing.ISO.Sharp.Five.w_upper, LinIsing.ISO.Sharp.Five.w_zero, LinIsing.ISO.Sharp.Five.weight_jet, LinIsing.ISO.Sharp.Five.weight_split, LinIsing.ISO.Sharp.Five.weighted, LinIsing.ISO.Sharp.Five.wi, LinIsing.ISO.Sharp.Five.wi_range, LinIsing.ISO.Sharp.Five.window_identity, LinIsing.ISO.Sharp.Five.wr, LinIsing.ISO.Sharp.Five.wr_range, LinIsing.ISO.Sharp.Five.μ5, LinIsing.ISO.Sharp.Five.ξ, LinIsing.ISO.Sharp.Five.ξ_change, LinIsing.ISO.Sharp.Five.φ, LinIsing.ISO.Sharp.Five.φ_analytic, LinIsing.ISO.Sharp.Five.φ_deriv, LinIsing.ISO.Sharp.Five.φ_ne, LinIsing.ISO.Sharp.Five.φ_negative, LinIsing.ISO.Sharp.Five.φ_tendsto, LinIsing.ISO.Sharp.Five.φ_zero, LinIsing.ISO.Sharp.FiveParticleAndFull, LinIsing.ISO.Sharp.H, LinIsing.ISO.Sharp.HasModel, LinIsing.ISO.Sharp.HasTrace, LinIsing.ISO.Sharp.HasTrace.sum, LinIsing.ISO.Sharp.J, LinIsing.ISO.Sharp.J_gaussian, LinIsing.ISO.Sharp.J_positive, LinIsing.ISO.Sharp.J_value, LinIsing.ISO.Sharp.LogGerm, LinIsing.ISO.Sharp.LogGerm.analytic, LinIsing.ISO.Sharp.LogGerm.congr, LinIsing.ISO.Sharp.LogGerm.expansion, LinIsing.ISO.Sharp.LogGerm.lower, LinIsing.ISO.Sharp.LogGerm.of_exact, LinIsing.ISO.Sharp.LogGerm.top, LinIsing.ISO.Sharp.LogGerm.transform, LinIsing.ISO.Sharp.NoEndpoint, LinIsing.ISO.Sharp.P, LinIsing.ISO.Sharp.T, LinIsing.ISO.Sharp.T_pos, LinIsing.ISO.Sharp.TaylorPart, LinIsing.ISO.Sharp.amplitude, LinIsing.ISO.Sharp.amplitude_pos, LinIsing.ISO.Sharp.axisRegular, LinIsing.ISO.Sharp.axisUnit, LinIsing.ISO.Sharp.axis_particle, LinIsing.ISO.Sharp.base, LinIsing.ISO.Sharp.base_pos, LinIsing.ISO.Sharp.cast_axis, LinIsing.ISO.Sharp.center, LinIsing.ISO.Sharp.center_mass, LinIsing.ISO.Sharp.chart_model, LinIsing.ISO.Sharp.constant, LinIsing.ISO.Sharp.constant_odd, LinIsing.ISO.Sharp.constant_pos, LinIsing.ISO.Sharp.degree_log_bound, LinIsing.ISO.Sharp.evenIntegral, LinIsing.ISO.Sharp.even_integral, LinIsing.ISO.Sharp.even_mu, LinIsing.ISO.Sharp.exact_first, LinIsing.ISO.Sharp.extension_limit, LinIsing.ISO.Sharp.finite_chain_limits, LinIsing.ISO.Sharp.first_ge_two, LinIsing.ISO.Sharp.five_particle_and_full, LinIsing.ISO.Sharp.full_limit, LinIsing.ISO.Sharp.full_minus_first, LinIsing.ISO.Sharp.half_model, LinIsing.ISO.Sharp.higher_k, LinIsing.ISO.Sharp.i_square_power, LinIsing.ISO.Sharp.independent_eq, LinIsing.ISO.Sharp.independent_mass, LinIsing.ISO.Sharp.jetUnit, LinIsing.ISO.Sharp.k_odd, LinIsing.ISO.Sharp.leading, LinIsing.ISO.Sharp.leading_jet, LinIsing.ISO.Sharp.limit_bound, LinIsing.ISO.Sharp.limitsAt, LinIsing.ISO.Sharp.limitsAt.sum, LinIsing.ISO.Sharp.log_lower, LinIsing.ISO.Sharp.log_top, LinIsing.ISO.Sharp.log_transfer, LinIsing.ISO.Sharp.lower_jet, LinIsing.ISO.Sharp.model_lower, LinIsing.ISO.Sharp.model_top, LinIsing.ISO.Sharp.monomial_lower, LinIsing.ISO.Sharp.mu, LinIsing.ISO.Sharp.nearby_full_trace, LinIsing.ISO.Sharp.nearby_particle_trace, LinIsing.ISO.Sharp.norm_slit, LinIsing.ISO.Sharp.odd_full_germ, LinIsing.ISO.Sharp.odd_model, LinIsing.ISO.Sharp.odd_mu, LinIsing.ISO.Sharp.odd_particle_germ, LinIsing.ISO.Sharp.ordinary_mass, LinIsing.ISO.Sharp.other_limit, LinIsing.ISO.Sharp.particle_model, LinIsing.ISO.Sharp.phase, LinIsing.ISO.Sharp.phase_center, LinIsing.ISO.Sharp.phase_identity, LinIsing.ISO.Sharp.physicalSide, LinIsing.ISO.Sharp.physical_model, LinIsing.ISO.Sharp.piece_limit, LinIsing.ISO.Sharp.positive_mass, LinIsing.ISO.Sharp.power_den, LinIsing.ISO.Sharp.power_log_zero, LinIsing.ISO.Sharp.proposition6, LinIsing.ISO.Sharp.proposition6_uniform, LinIsing.ISO.Sharp.ratio, LinIsing.ISO.Sharp.ray_even_limit, LinIsing.ISO.Sharp.ray_jet, LinIsing.ISO.Sharp.ray_odd_limit, LinIsing.ISO.Sharp.regularPart, LinIsing.ISO.Sharp.regular_analytic, LinIsing.ISO.Sharp.regular_analytic_at, LinIsing.ISO.Sharp.regular_bound, LinIsing.ISO.Sharp.regular_formula, LinIsing.ISO.Sharp.regular_lower, LinIsing.ISO.Sharp.revised_isotropic, LinIsing.ISO.Sharp.scale, LinIsing.ISO.Sharp.scale_pos, LinIsing.ISO.Sharp.shape, LinIsing.ISO.Sharp.shapeFn, LinIsing.ISO.Sharp.shape_analytic, LinIsing.ISO.Sharp.shift_upper, LinIsing.ISO.Sharp.side_trace, LinIsing.ISO.Sharp.sine_mass, LinIsing.ISO.Sharp.skip_finite, LinIsing.ISO.Sharp.surface_normalization, LinIsing.ISO.Sharp.top_positive, LinIsing.ISO.Sharp.top_transfer, LinIsing.ISO.Sharp.transfer_model, LinIsing.ISO.Sharp.upperValue, LinIsing.ISO.Sharp.upperValue_interior, LinIsing.ISO.Sharp.upper_log_bound, LinIsing.ISO.Sharp.upper_neBot, LinIsing.ISO.Sharp.upper_slit, LinIsing.ISO.Sharp.vertical_center, LinIsing.ISO.Sharp.vertical_decomposition, LinIsing.ISO.Sharp.vertical_remainder, LinIsing.ISO.Sharp.weight, LinIsing.ISO.Sharp.weight_mass, LinIsing.ISO.Sharp.z_log, LinIsing.UISDC.RealSpin.CAR.Action, LinIsing.UISDC.RealSpin.CAR.Action.commuting, LinIsing.UISDC.RealSpin.CAR.Action.eigen, LinIsing.UISDC.RealSpin.CAR.Action.inv, LinIsing.UISDC.RealSpin.CAR.Action.normalize, LinIsing.UISDC.RealSpin.CAR.Action.product, LinIsing.UISDC.RealSpin.CAR.Action.raise, LinIsing.UISDC.RealSpin.CAR.Action.raise_word, LinIsing.UISDC.RealSpin.CAR.Action.read_eigen, LinIsing.UISDC.RealSpin.CAR.Action.reference, LinIsing.UISDC.RealSpin.CAR.Action.scale, LinIsing.UISDC.RealSpin.CAR.Action.spectral_sum, LinIsing.UISDC.RealSpin.CAR.Action.trace, LinIsing.UISDC.RealSpin.CAR.Action.vacuum_eq, LinIsing.UISDC.RealSpin.CAR.Op, LinIsing.UISDC.RealSpin.CAR.Reverser, LinIsing.UISDC.RealSpin.CAR.Reverser.adj, LinIsing.UISDC.RealSpin.CAR.Reverser.blocks, LinIsing.UISDC.RealSpin.CAR.Reverser.trans, LinIsing.UISDC.RealSpin.CAR.Reverser.vac, LinIsing.UISDC.RealSpin.CAR.System, LinIsing.UISDC.RealSpin.CAR.System.adj, LinIsing.UISDC.RealSpin.CAR.System.adj_vac_comm, LinIsing.UISDC.RealSpin.CAR.System.block_act, LinIsing.UISDC.RealSpin.CAR.System.block_comm, LinIsing.UISDC.RealSpin.CAR.System.block_idem, LinIsing.UISDC.RealSpin.CAR.System.block_vac, LinIsing.UISDC.RealSpin.CAR.System.first_full, LinIsing.UISDC.RealSpin.CAR.System.first_vac, LinIsing.UISDC.RealSpin.CAR.System.fixes, LinIsing.UISDC.RealSpin.CAR.System.kill, LinIsing.UISDC.RealSpin.CAR.System.kill_adj, LinIsing.UISDC.RealSpin.CAR.System.last_full, LinIsing.UISDC.RealSpin.CAR.System.localCAR, LinIsing.UISDC.RealSpin.CAR.System.localδ, LinIsing.UISDC.RealSpin.CAR.System.mixed, LinIsing.UISDC.RealSpin.CAR.System.nilp, LinIsing.UISDC.RealSpin.CAR.System.resolution, LinIsing.UISDC.RealSpin.CAR.System.skew, LinIsing.UISDC.RealSpin.CAR.System.split, LinIsing.UISDC.RealSpin.CAR.System.sub_vac, LinIsing.UISDC.RealSpin.CAR.System.tr_cons, LinIsing.UISDC.RealSpin.CAR.System.tr_sector, LinIsing.UISDC.RealSpin.CAR.System.tr_vac, LinIsing.UISDC.RealSpin.CAR.System.unit_tr, LinIsing.UISDC.RealSpin.CAR.System.vac_comm, LinIsing.UISDC.RealSpin.CAR.System.vac_idem, LinIsing.UISDC.RealSpin.CAR.System.vac_self, LinIsing.UISDC.RealSpin.CAR.action_mk, LinIsing.UISDC.RealSpin.CAR.adjoint, LinIsing.UISDC.RealSpin.CAR.back, LinIsing.UISDC.RealSpin.CAR.back_adjoint, LinIsing.UISDC.RealSpin.CAR.back_succ, LinIsing.UISDC.RealSpin.CAR.block, LinIsing.UISDC.RealSpin.CAR.block_self, LinIsing.UISDC.RealSpin.CAR.bogoliubov, LinIsing.UISDC.RealSpin.CAR.coeff, LinIsing.UISDC.RealSpin.CAR.coeff_modes, LinIsing.UISDC.RealSpin.CAR.coeff_norm, LinIsing.UISDC.RealSpin.CAR.expansion, LinIsing.UISDC.RealSpin.CAR.fixed_by_vac, LinIsing.UISDC.RealSpin.CAR.front, LinIsing.UISDC.RealSpin.CAR.front_succ, LinIsing.UISDC.RealSpin.CAR.mixed_rank_one, LinIsing.UISDC.RealSpin.CAR.move_back, LinIsing.UISDC.RealSpin.CAR.move_left, LinIsing.UISDC.RealSpin.CAR.overlap, LinIsing.UISDC.RealSpin.CAR.overlap_det, LinIsing.UISDC.RealSpin.CAR.parity_trace, LinIsing.UISDC.RealSpin.CAR.parity_vacuum, LinIsing.UISDC.RealSpin.CAR.rank_one_sandwich, LinIsing.UISDC.RealSpin.CAR.replace_on_left, LinIsing.UISDC.RealSpin.CAR.rotate, LinIsing.UISDC.RealSpin.CAR.rotate_adjoint, LinIsing.UISDC.RealSpin.CAR.rotate_cross, LinIsing.UISDC.RealSpin.CAR.rotate_odd, LinIsing.UISDC.RealSpin.CAR.sector, LinIsing.UISDC.RealSpin.CAR.selfadjoint_action, LinIsing.UISDC.RealSpin.CAR.skip_succ, LinIsing.UISDC.RealSpin.CAR.solve_cross, LinIsing.UISDC.RealSpin.CAR.tr_complement, LinIsing.UISDC.RealSpin.CAR.trace_contract, LinIsing.UISDC.RealSpin.CAR.trace_contract_exact, LinIsing.UISDC.RealSpin.CAR.trace_product, LinIsing.UISDC.RealSpin.CAR.trace_square, LinIsing.UISDC.RealSpin.CAR.trace_step, LinIsing.UISDC.RealSpin.CAR.vacuum, LinIsing.UISDC.RealSpin.CAR.vacuum_cons, LinIsing.UISDC.RealSpin.CAR.vacuum_nil, LinIsing.UISDC.RealSpin.CAR.weights, LinIsing.UISDC.RealSpin.CAR.word, LinIsing.UISDC.RealSpin.CAR.word_adjoint_commute, LinIsing.UISDC.RealSpin.CAR.word_commute, LinIsing.UISDC.RealSpin.CAR.word_cons, LinIsing.UISDC.RealSpin.CAR.word_nil, LinIsing.UISDC.RealSpin.Cauchy.coeff, LinIsing.UISDC.RealSpin.Cauchy.coeff_row, LinIsing.UISDC.RealSpin.Cauchy.cross, LinIsing.UISDC.RealSpin.Cauchy.crossRev, LinIsing.UISDC.RealSpin.Cauchy.crossRev_step, LinIsing.UISDC.RealSpin.Cauchy.cross_nonzero, LinIsing.UISDC.RealSpin.Cauchy.cross_self, LinIsing.UISDC.RealSpin.Cauchy.cross_step, LinIsing.UISDC.RealSpin.Cauchy.cross_swap, LinIsing.UISDC.RealSpin.Cauchy.den, LinIsing.UISDC.RealSpin.Cauchy.diag, LinIsing.UISDC.RealSpin.Cauchy.down, LinIsing.UISDC.RealSpin.Cauchy.formula, LinIsing.UISDC.RealSpin.Cauchy.interp, LinIsing.UISDC.RealSpin.Cauchy.inv_pivot, LinIsing.UISDC.RealSpin.Cauchy.inverse_row, LinIsing.UISDC.RealSpin.Cauchy.mat, LinIsing.UISDC.RealSpin.Cauchy.node, LinIsing.UISDC.RealSpin.Cauchy.node_ne, LinIsing.UISDC.RealSpin.Cauchy.node_ratio, LinIsing.UISDC.RealSpin.Cauchy.node_slope, LinIsing.UISDC.RealSpin.Cauchy.node_test, LinIsing.UISDC.RealSpin.Cauchy.node_unique, LinIsing.UISDC.RealSpin.Cauchy.nonsingular, LinIsing.UISDC.RealSpin.Cauchy.paired_pivot, LinIsing.UISDC.RealSpin.Cauchy.pairs, LinIsing.UISDC.RealSpin.Cauchy.pairs_ne, LinIsing.UISDC.RealSpin.Cauchy.polarize, LinIsing.UISDC.RealSpin.Cauchy.ratio, LinIsing.UISDC.RealSpin.Cauchy.reciprocal, LinIsing.UISDC.RealSpin.Cauchy.rev, LinIsing.UISDC.RealSpin.Cauchy.scaled, LinIsing.UISDC.RealSpin.Cauchy.slope, LinIsing.UISDC.RealSpin.Cauchy.step, LinIsing.UISDC.RealSpin.Cauchy.step', LinIsing.UISDC.RealSpin.Cauchy.up, LinIsing.UISDC.RealSpin.Cauchy.value, LinIsing.UISDC.RealSpin.Cauchy.value_slope, LinIsing.UISDC.RealSpin.Curve.A, LinIsing.UISDC.RealSpin.Curve.AB, LinIsing.UISDC.RealSpin.Curve.A_pos, LinIsing.UISDC.RealSpin.Curve.B, LinIsing.UISDC.RealSpin.Curve.B_pos, LinIsing.UISDC.RealSpin.Curve.C, LinIsing.UISDC.RealSpin.Curve.CD, LinIsing.UISDC.RealSpin.Curve.C_pos, LinIsing.UISDC.RealSpin.Curve.D, LinIsing.UISDC.RealSpin.Curve.D_pos, LinIsing.UISDC.RealSpin.Curve.E, LinIsing.UISDC.RealSpin.Curve.E_align, LinIsing.UISDC.RealSpin.Curve.E_conj_align, LinIsing.UISDC.RealSpin.Curve.E_exp, LinIsing.UISDC.RealSpin.Curve.E_sq, LinIsing.UISDC.RealSpin.Curve.E_star, LinIsing.UISDC.RealSpin.Curve.E_unit, LinIsing.UISDC.RealSpin.Curve.F, LinIsing.UISDC.RealSpin.Curve.Fan, LinIsing.UISDC.RealSpin.Curve.Fan.A, LinIsing.UISDC.RealSpin.Curve.Fan.AA_prod, LinIsing.UISDC.RealSpin.Curve.Fan.AB, LinIsing.UISDC.RealSpin.Curve.Fan.A_split, LinIsing.UISDC.RealSpin.Curve.Fan.B, LinIsing.UISDC.RealSpin.Curve.Fan.CC, LinIsing.UISDC.RealSpin.Curve.Fan.DC, LinIsing.UISDC.RealSpin.Curve.Fan.K_rest, LinIsing.UISDC.RealSpin.Curve.Fan.K_switch, LinIsing.UISDC.RealSpin.Curve.Fan.Kcancel, LinIsing.UISDC.RealSpin.Curve.Fan.Kp, LinIsing.UISDC.RealSpin.Curve.Fan.Kp_zero, LinIsing.UISDC.RealSpin.Curve.Fan.Kt, LinIsing.UISDC.RealSpin.Curve.Fan.Kt_zero, LinIsing.UISDC.RealSpin.Curve.Fan.Ktail, LinIsing.UISDC.RealSpin.Curve.Fan.PA_prod, LinIsing.UISDC.RealSpin.Curve.Fan.PP, LinIsing.UISDC.RealSpin.Curve.Fan.PP_cross, LinIsing.UISDC.RealSpin.Curve.Fan.PP_diag, LinIsing.UISDC.RealSpin.Curve.Fan.PP_ne, LinIsing.UISDC.RealSpin.Curve.Fan.PP_prod, LinIsing.UISDC.RealSpin.Curve.Fan.PP_split, LinIsing.UISDC.RealSpin.Curve.Fan.PQ, LinIsing.UISDC.RealSpin.Curve.Fan.PQ_pos, LinIsing.UISDC.RealSpin.Curve.Fan.P_split, LinIsing.UISDC.RealSpin.Curve.Fan.QQ, LinIsing.UISDC.RealSpin.Curve.Fan.QQ_pos, LinIsing.UISDC.RealSpin.Curve.Fan.Rs, LinIsing.UISDC.RealSpin.Curve.Fan.Rt, LinIsing.UISDC.RealSpin.Curve.Fan.W, LinIsing.UISDC.RealSpin.Curve.Fan.W_eq, LinIsing.UISDC.RealSpin.Curve.Fan.W_pos, LinIsing.UISDC.RealSpin.Curve.Fan.W_sqrt, LinIsing.UISDC.RealSpin.Curve.Fan.W_switch, LinIsing.UISDC.RealSpin.Curve.Fan.Ws, LinIsing.UISDC.RealSpin.Curve.Fan.Ws_eq, LinIsing.UISDC.RealSpin.Curve.Fan.Wt, LinIsing.UISDC.RealSpin.Curve.Fan.Wt_eq, LinIsing.UISDC.RealSpin.Curve.Fan.Wtail, LinIsing.UISDC.RealSpin.Curve.Fan.X, LinIsing.UISDC.RealSpin.Curve.Fan.X_0, LinIsing.UISDC.RealSpin.Curve.Fan.X_E, LinIsing.UISDC.RealSpin.Curve.Fan.X_ne, LinIsing.UISDC.RealSpin.Curve.Fan.X_nonzero, LinIsing.UISDC.RealSpin.Curve.Fan.X_prod, LinIsing.UISDC.RealSpin.Curve.Fan.X_sum, LinIsing.UISDC.RealSpin.Curve.Fan.Y, LinIsing.UISDC.RealSpin.Curve.Fan.Y_nonzero, LinIsing.UISDC.RealSpin.Curve.Fan.Y_prod, LinIsing.UISDC.RealSpin.Curve.Fan.ai, LinIsing.UISDC.RealSpin.Curve.Fan.ainj, LinIsing.UISDC.RealSpin.Curve.Fan.amp, LinIsing.UISDC.RealSpin.Curve.Fan.amp_mul, LinIsing.UISDC.RealSpin.Curve.Fan.amp_pos, LinIsing.UISDC.RealSpin.Curve.Fan.amplitude_neg, LinIsing.UISDC.RealSpin.Curve.Fan.aneg, LinIsing.UISDC.RealSpin.Curve.Fan.angleA_ne, LinIsing.UISDC.RealSpin.Curve.Fan.angle_zero, LinIsing.UISDC.RealSpin.Curve.Fan.anti, LinIsing.UISDC.RealSpin.Curve.Fan.anti_mul, LinIsing.UISDC.RealSpin.Curve.Fan.baseWeight, LinIsing.UISDC.RealSpin.Curve.Fan.binj, LinIsing.UISDC.RealSpin.Curve.Fan.block, LinIsing.UISDC.RealSpin.Curve.Fan.block_entry, LinIsing.UISDC.RealSpin.Curve.Fan.block_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.both_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.c_exact, LinIsing.UISDC.RealSpin.Curve.Fan.col, LinIsing.UISDC.RealSpin.Curve.Fan.col_support, LinIsing.UISDC.RealSpin.Curve.Fan.collective, LinIsing.UISDC.RealSpin.Curve.Fan.collective_pos, LinIsing.UISDC.RealSpin.Curve.Fan.common, LinIsing.UISDC.RealSpin.Curve.Fan.corr_pos, LinIsing.UISDC.RealSpin.Curve.Fan.correct_parity, LinIsing.UISDC.RealSpin.Curve.Fan.corrected_row, LinIsing.UISDC.RealSpin.Curve.Fan.cosA, LinIsing.UISDC.RealSpin.Curve.Fan.cosP, LinIsing.UISDC.RealSpin.Curve.Fan.cos_l, LinIsing.UISDC.RealSpin.Curve.Fan.cos_r, LinIsing.UISDC.RealSpin.Curve.Fan.cos_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.dMat, LinIsing.UISDC.RealSpin.Curve.Fan.dMat_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.d_exact, LinIsing.UISDC.RealSpin.Curve.Fan.det_eq, LinIsing.UISDC.RealSpin.Curve.Fan.diag_prod, LinIsing.UISDC.RealSpin.Curve.Fan.diag_side, LinIsing.UISDC.RealSpin.Curve.Fan.diagonalI, LinIsing.UISDC.RealSpin.Curve.Fan.diagonalP, LinIsing.UISDC.RealSpin.Curve.Fan.dispersion, LinIsing.UISDC.RealSpin.Curve.Fan.eta_eq, LinIsing.UISDC.RealSpin.Curve.Fan.even_sum, LinIsing.UISDC.RealSpin.Curve.Fan.extend, LinIsing.UISDC.RealSpin.Curve.Fan.fourth_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.fs, LinIsing.UISDC.RealSpin.Curve.Fan.fs_pos, LinIsing.UISDC.RealSpin.Curve.Fan.fs_sq, LinIsing.UISDC.RealSpin.Curve.Fan.ft, LinIsing.UISDC.RealSpin.Curve.Fan.ft_pos, LinIsing.UISDC.RealSpin.Curve.Fan.ft_sq, LinIsing.UISDC.RealSpin.Curve.Fan.ha, LinIsing.UISDC.RealSpin.Curve.Fan.half, LinIsing.UISDC.RealSpin.Curve.Fan.hp, LinIsing.UISDC.RealSpin.Curve.Fan.imag, LinIsing.UISDC.RealSpin.Curve.Fan.interior, LinIsing.UISDC.RealSpin.Curve.Fan.inv_cos_sum, LinIsing.UISDC.RealSpin.Curve.Fan.kernel_eq, LinIsing.UISDC.RealSpin.Curve.Fan.l, LinIsing.UISDC.RealSpin.Curve.Fan.leg, LinIsing.UISDC.RealSpin.Curve.Fan.linj, LinIsing.UISDC.RealSpin.Curve.Fan.lneg, LinIsing.UISDC.RealSpin.Curve.Fan.log_corr_formula, LinIsing.UISDC.RealSpin.Curve.Fan.lr_ne, LinIsing.UISDC.RealSpin.Curve.Fan.lzero, LinIsing.UISDC.RealSpin.Curve.Fan.mix_coeff, LinIsing.UISDC.RealSpin.Curve.Fan.mix_half_sum, LinIsing.UISDC.RealSpin.Curve.Fan.mixedRest, LinIsing.UISDC.RealSpin.Curve.Fan.mixed_extract, LinIsing.UISDC.RealSpin.Curve.Fan.mixing_identity, LinIsing.UISDC.RealSpin.Curve.Fan.mixing_sum, LinIsing.UISDC.RealSpin.Curve.Fan.neg, LinIsing.UISDC.RealSpin.Curve.Fan.node_formula, LinIsing.UISDC.RealSpin.Curve.Fan.node_transformed, LinIsing.UISDC.RealSpin.Curve.Fan.nonsingular, LinIsing.UISDC.RealSpin.Curve.Fan.normalized_det, LinIsing.UISDC.RealSpin.Curve.Fan.odd_sum, LinIsing.UISDC.RealSpin.Curve.Fan.pX, LinIsing.UISDC.RealSpin.Curve.Fan.pair_cross, LinIsing.UISDC.RealSpin.Curve.Fan.physB, LinIsing.UISDC.RealSpin.Curve.Fan.physB_det, LinIsing.UISDC.RealSpin.Curve.Fan.pi, LinIsing.UISDC.RealSpin.Curve.Fan.point_pref, LinIsing.UISDC.RealSpin.Curve.Fan.points, LinIsing.UISDC.RealSpin.Curve.Fan.positiveTerm, LinIsing.UISDC.RealSpin.Curve.Fan.pref_zero, LinIsing.UISDC.RealSpin.Curve.Fan.prefactor, LinIsing.UISDC.RealSpin.Curve.Fan.prod_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.prod_rx, LinIsing.UISDC.RealSpin.Curve.Fan.r, LinIsing.UISDC.RealSpin.Curve.Fan.ra, LinIsing.UISDC.RealSpin.Curve.Fan.raProd_pos, LinIsing.UISDC.RealSpin.Curve.Fan.ra_eq, LinIsing.UISDC.RealSpin.Curve.Fan.ra_function, LinIsing.UISDC.RealSpin.Curve.Fan.ra_mem, LinIsing.UISDC.RealSpin.Curve.Fan.ra_pos, LinIsing.UISDC.RealSpin.Curve.Fan.ra_prod, LinIsing.UISDC.RealSpin.Curve.Fan.ra_rev, LinIsing.UISDC.RealSpin.Curve.Fan.ra_small, LinIsing.UISDC.RealSpin.Curve.Fan.ratio, LinIsing.UISDC.RealSpin.Curve.Fan.ratio_pos, LinIsing.UISDC.RealSpin.Curve.Fan.reduced, LinIsing.UISDC.RealSpin.Curve.Fan.reduced_mul, LinIsing.UISDC.RealSpin.Curve.Fan.reduced_pos, LinIsing.UISDC.RealSpin.Curve.Fan.reduced_small, LinIsing.UISDC.RealSpin.Curve.Fan.refB, LinIsing.UISDC.RealSpin.Curve.Fan.refB_det, LinIsing.UISDC.RealSpin.Curve.Fan.reference, LinIsing.UISDC.RealSpin.Curve.Fan.rest, LinIsing.UISDC.RealSpin.Curve.Fan.restProd, LinIsing.UISDC.RealSpin.Curve.Fan.rest_card, LinIsing.UISDC.RealSpin.Curve.Fan.rest_even, LinIsing.UISDC.RealSpin.Curve.Fan.rest_pos, LinIsing.UISDC.RealSpin.Curve.Fan.rest_rt, LinIsing.UISDC.RealSpin.Curve.Fan.revQ_pos, LinIsing.UISDC.RealSpin.Curve.Fan.rev_ratio, LinIsing.UISDC.RealSpin.Curve.Fan.rev_rx, LinIsing.UISDC.RealSpin.Curve.Fan.rev_signed, LinIsing.UISDC.RealSpin.Curve.Fan.rev_true, LinIsing.UISDC.RealSpin.Curve.Fan.rinj, LinIsing.UISDC.RealSpin.Curve.Fan.rneg, LinIsing.UISDC.RealSpin.Curve.Fan.rotL, LinIsing.UISDC.RealSpin.Curve.Fan.rotR, LinIsing.UISDC.RealSpin.Curve.Fan.rotateBlocks, LinIsing.UISDC.RealSpin.Curve.Fan.rotate_det, LinIsing.UISDC.RealSpin.Curve.Fan.rotate_expand, LinIsing.UISDC.RealSpin.Curve.Fan.rotationDet, LinIsing.UISDC.RealSpin.Curve.Fan.row, LinIsing.UISDC.RealSpin.Curve.Fan.row_mul, LinIsing.UISDC.RealSpin.Curve.Fan.row_support, LinIsing.UISDC.RealSpin.Curve.Fan.rp, LinIsing.UISDC.RealSpin.Curve.Fan.rp_pos, LinIsing.UISDC.RealSpin.Curve.Fan.rp_prod, LinIsing.UISDC.RealSpin.Curve.Fan.rp_rev, LinIsing.UISDC.RealSpin.Curve.Fan.rp_zero, LinIsing.UISDC.RealSpin.Curve.Fan.rpr, LinIsing.UISDC.RealSpin.Curve.Fan.rt, LinIsing.UISDC.RealSpin.Curve.Fan.rt_function, LinIsing.UISDC.RealSpin.Curve.Fan.rt_pos, LinIsing.UISDC.RealSpin.Curve.Fan.rt_rp, LinIsing.UISDC.RealSpin.Curve.Fan.rt_small, LinIsing.UISDC.RealSpin.Curve.Fan.rt_zero, LinIsing.UISDC.RealSpin.Curve.Fan.rx, LinIsing.UISDC.RealSpin.Curve.Fan.rx_common, LinIsing.UISDC.RealSpin.Curve.Fan.rx_inj, LinIsing.UISDC.RealSpin.Curve.Fan.rx_ry_ne, LinIsing.UISDC.RealSpin.Curve.Fan.rx_zero, LinIsing.UISDC.RealSpin.Curve.Fan.ry, LinIsing.UISDC.RealSpin.Curve.Fan.ry_inj, LinIsing.UISDC.RealSpin.Curve.Fan.rzero, LinIsing.UISDC.RealSpin.Curve.Fan.scale_eq, LinIsing.UISDC.RealSpin.Curve.Fan.scale_mul, LinIsing.UISDC.RealSpin.Curve.Fan.scale_pos, LinIsing.UISDC.RealSpin.Curve.Fan.scale_switch, LinIsing.UISDC.RealSpin.Curve.Fan.selfRest, LinIsing.UISDC.RealSpin.Curve.Fan.self_extract, LinIsing.UISDC.RealSpin.Curve.Fan.side_pair, LinIsing.UISDC.RealSpin.Curve.Fan.side_sum, LinIsing.UISDC.RealSpin.Curve.Fan.signedTerm, LinIsing.UISDC.RealSpin.Curve.Fan.signed_low, LinIsing.UISDC.RealSpin.Curve.Fan.skew, LinIsing.UISDC.RealSpin.Curve.Fan.skew_eq, LinIsing.UISDC.RealSpin.Curve.Fan.split_prod, LinIsing.UISDC.RealSpin.Curve.Fan.split_sum, LinIsing.UISDC.RealSpin.Curve.Fan.summand, LinIsing.UISDC.RealSpin.Curve.Fan.summand_neg, LinIsing.UISDC.RealSpin.Curve.Fan.theta_ne, LinIsing.UISDC.RealSpin.Curve.Fan.two_pref, LinIsing.UISDC.RealSpin.Curve.Fan.vacuumScale, LinIsing.UISDC.RealSpin.Curve.Fan.vacuum_switch, LinIsing.UISDC.RealSpin.Curve.Fan.wave_off, LinIsing.UISDC.RealSpin.Curve.Fan.wave_on, LinIsing.UISDC.RealSpin.Curve.Fan.weight_off, LinIsing.UISDC.RealSpin.Curve.Fan.weight_on, LinIsing.UISDC.RealSpin.Curve.Fan.weighted_scale, LinIsing.UISDC.RealSpin.Curve.Fan.wt_positive, LinIsing.UISDC.RealSpin.Curve.Fan.z, LinIsing.UISDC.RealSpin.Curve.Fan.z_inv, LinIsing.UISDC.RealSpin.Curve.Fan.zero, LinIsing.UISDC.RealSpin.Curve.Fan.zero_product, LinIsing.UISDC.RealSpin.Curve.G, LinIsing.UISDC.RealSpin.Curve.H, LinIsing.UISDC.RealSpin.Curve.J, LinIsing.UISDC.RealSpin.Curve.L, LinIsing.UISDC.RealSpin.Curve.LR, LinIsing.UISDC.RealSpin.Curve.L_factor, LinIsing.UISDC.RealSpin.Curve.Ldiff, LinIsing.UISDC.RealSpin.Curve.R, LinIsing.UISDC.RealSpin.Curve.R_cont, LinIsing.UISDC.RealSpin.Curve.R_deriv, LinIsing.UISDC.RealSpin.Curve.R_ends, LinIsing.UISDC.RealSpin.Curve.R_factor, LinIsing.UISDC.RealSpin.Curve.Rdiff, LinIsing.UISDC.RealSpin.Curve.U, LinIsing.UISDC.RealSpin.Curve.UV_unit, LinIsing.UISDC.RealSpin.Curve.U_congr, LinIsing.UISDC.RealSpin.Curve.U_endpoint, LinIsing.UISDC.RealSpin.Curve.U_neg, LinIsing.UISDC.RealSpin.Curve.U_pos, LinIsing.UISDC.RealSpin.Curve.U_sq, LinIsing.UISDC.RealSpin.Curve.V, LinIsing.UISDC.RealSpin.Curve.V_sq, LinIsing.UISDC.RealSpin.Curve.Vc, LinIsing.UISDC.RealSpin.Curve.Vs, LinIsing.UISDC.RealSpin.Curve.W_cont, LinIsing.UISDC.RealSpin.Curve.W_eq, LinIsing.UISDC.RealSpin.Curve.aAngle, LinIsing.UISDC.RealSpin.Curve.a_inj, LinIsing.UISDC.RealSpin.Curve.a_pair, LinIsing.UISDC.RealSpin.Curve.a_pow, LinIsing.UISDC.RealSpin.Curve.all_widths, LinIsing.UISDC.RealSpin.Curve.alpha, LinIsing.UISDC.RealSpin.Curve.alpha_nonreal, LinIsing.UISDC.RealSpin.Curve.alpha_unit, LinIsing.UISDC.RealSpin.Curve.angle, LinIsing.UISDC.RealSpin.Curve.angle_inj, LinIsing.UISDC.RealSpin.Curve.angle_pow, LinIsing.UISDC.RealSpin.Curve.antiGrid, LinIsing.UISDC.RealSpin.Curve.antiIndex, LinIsing.UISDC.RealSpin.Curve.anti_grid, LinIsing.UISDC.RealSpin.Curve.anti_small, LinIsing.UISDC.RealSpin.Curve.axes_mass, LinIsing.UISDC.RealSpin.Curve.axis_high, LinIsing.UISDC.RealSpin.Curve.axis_low, LinIsing.UISDC.RealSpin.Curve.basis_entry, LinIsing.UISDC.RealSpin.Curve.beta_eq, LinIsing.UISDC.RealSpin.Curve.beta_pos, LinIsing.UISDC.RealSpin.Curve.bottom, LinIsing.UISDC.RealSpin.Curve.bottom_pos, LinIsing.UISDC.RealSpin.Curve.c, LinIsing.UISDC.RealSpin.Curve.cReal, LinIsing.UISDC.RealSpin.Curve.c_pi, LinIsing.UISDC.RealSpin.Curve.c_real, LinIsing.UISDC.RealSpin.Curve.c_sq, LinIsing.UISDC.RealSpin.Curve.c_zero, LinIsing.UISDC.RealSpin.Curve.cblock, LinIsing.UISDC.RealSpin.Curve.corr, LinIsing.UISDC.RealSpin.Curve.corr_fourth, LinIsing.UISDC.RealSpin.Curve.corr_limit, LinIsing.UISDC.RealSpin.Curve.cos_collision, LinIsing.UISDC.RealSpin.Curve.cos_opposite, LinIsing.UISDC.RealSpin.Curve.creal_eq, LinIsing.UISDC.RealSpin.Curve.cross_base, LinIsing.UISDC.RealSpin.Curve.cross_pos, LinIsing.UISDC.RealSpin.Curve.ctermF, LinIsing.UISDC.RealSpin.Curve.ctermJ, LinIsing.UISDC.RealSpin.Curve.cylinder_readout, LinIsing.UISDC.RealSpin.Curve.cylinder_spectrum, LinIsing.UISDC.RealSpin.Curve.dReal, LinIsing.UISDC.RealSpin.Curve.d_real, LinIsing.UISDC.RealSpin.Curve.d_ref, LinIsing.UISDC.RealSpin.Curve.dblock, LinIsing.UISDC.RealSpin.Curve.density, LinIsing.UISDC.RealSpin.Curve.diag_ne, LinIsing.UISDC.RealSpin.Curve.diagonal_term, LinIsing.UISDC.RealSpin.Curve.difference, LinIsing.UISDC.RealSpin.Curve.dreal_eq, LinIsing.UISDC.RealSpin.Curve.dterm, LinIsing.UISDC.RealSpin.Curve.ell, LinIsing.UISDC.RealSpin.Curve.ell_pos, LinIsing.UISDC.RealSpin.Curve.endFactor, LinIsing.UISDC.RealSpin.Curve.endFactor_neg, LinIsing.UISDC.RealSpin.Curve.endRad, LinIsing.UISDC.RealSpin.Curve.endSign, LinIsing.UISDC.RealSpin.Curve.end_congr, LinIsing.UISDC.RealSpin.Curve.end_mul, LinIsing.UISDC.RealSpin.Curve.end_pos, LinIsing.UISDC.RealSpin.Curve.end_pref, LinIsing.UISDC.RealSpin.Curve.endpoint_mul, LinIsing.UISDC.RealSpin.Curve.endpoints, LinIsing.UISDC.RealSpin.Curve.endpoints_ne, LinIsing.UISDC.RealSpin.Curve.endpoints_prefix, LinIsing.UISDC.RealSpin.Curve.eta, LinIsing.UISDC.RealSpin.Curve.eta_exp, LinIsing.UISDC.RealSpin.Curve.eta_limit, LinIsing.UISDC.RealSpin.Curve.evenFan, LinIsing.UISDC.RealSpin.Curve.f, LinIsing.UISDC.RealSpin.Curve.factor_end, LinIsing.UISDC.RealSpin.Curve.fan, LinIsing.UISDC.RealSpin.Curve.first_limit, LinIsing.UISDC.RealSpin.Curve.fourier, LinIsing.UISDC.RealSpin.Curve.frame, LinIsing.UISDC.RealSpin.Curve.g, LinIsing.UISDC.RealSpin.Curve.gPrime, LinIsing.UISDC.RealSpin.Curve.gPrime_cont, LinIsing.UISDC.RealSpin.Curve.gamma_cont, LinIsing.UISDC.RealSpin.Curve.gamma_delta, LinIsing.UISDC.RealSpin.Curve.gamma_deriv, LinIsing.UISDC.RealSpin.Curve.gamma_ends, LinIsing.UISDC.RealSpin.Curve.gap, LinIsing.UISDC.RealSpin.Curve.gap_eq, LinIsing.UISDC.RealSpin.Curve.gap_mass, LinIsing.UISDC.RealSpin.Curve.gap_pos, LinIsing.UISDC.RealSpin.Curve.halfBasis, LinIsing.UISDC.RealSpin.Curve.halfBasis_sq, LinIsing.UISDC.RealSpin.Curve.half_cos, LinIsing.UISDC.RealSpin.Curve.hb_neg, LinIsing.UISDC.RealSpin.Curve.kappa, LinIsing.UISDC.RealSpin.Curve.kappa_pos, LinIsing.UISDC.RealSpin.Curve.lambda_ratio, LinIsing.UISDC.RealSpin.Curve.leg_cont, LinIsing.UISDC.RealSpin.Curve.leg_delta, LinIsing.UISDC.RealSpin.Curve.leg_sq, LinIsing.UISDC.RealSpin.Curve.len_even, LinIsing.UISDC.RealSpin.Curve.logLeg, LinIsing.UISDC.RealSpin.Curve.logLegD, LinIsing.UISDC.RealSpin.Curve.logPair, LinIsing.UISDC.RealSpin.Curve.logPairD, LinIsing.UISDC.RealSpin.Curve.logPairM, LinIsing.UISDC.RealSpin.Curve.log_corr, LinIsing.UISDC.RealSpin.Curve.log_cross, LinIsing.UISDC.RealSpin.Curve.log_leg_deriv, LinIsing.UISDC.RealSpin.Curve.log_pair_deriv, LinIsing.UISDC.RealSpin.Curve.log_radii, LinIsing.UISDC.RealSpin.Curve.log_reverse, LinIsing.UISDC.RealSpin.Curve.log_transfer, LinIsing.UISDC.RealSpin.Curve.low_rad, LinIsing.UISDC.RealSpin.Curve.mass, LinIsing.UISDC.RealSpin.Curve.mass_formula, LinIsing.UISDC.RealSpin.Curve.mass_ne, LinIsing.UISDC.RealSpin.Curve.mass_sq, LinIsing.UISDC.RealSpin.Curve.mass_u, LinIsing.UISDC.RealSpin.Curve.matrixPair, LinIsing.UISDC.RealSpin.Curve.minus, LinIsing.UISDC.RealSpin.Curve.minus_cross, LinIsing.UISDC.RealSpin.Curve.mixed_cont, LinIsing.UISDC.RealSpin.Curve.mixed_deriv, LinIsing.UISDC.RealSpin.Curve.mult, LinIsing.UISDC.RealSpin.Curve.no_pole, LinIsing.UISDC.RealSpin.Curve.pAngle, LinIsing.UISDC.RealSpin.Curve.p_inj, LinIsing.UISDC.RealSpin.Curve.p_left, LinIsing.UISDC.RealSpin.Curve.p_pow, LinIsing.UISDC.RealSpin.Curve.p_right, LinIsing.UISDC.RealSpin.Curve.pair, LinIsing.UISDC.RealSpin.Curve.pair_delta, LinIsing.UISDC.RealSpin.Curve.pair_kernel, LinIsing.UISDC.RealSpin.Curve.pair_zero, LinIsing.UISDC.RealSpin.Curve.parity, LinIsing.UISDC.RealSpin.Curve.perGrid, LinIsing.UISDC.RealSpin.Curve.periodic_grid, LinIsing.UISDC.RealSpin.Curve.phase, LinIsing.UISDC.RealSpin.Curve.phase_as_exp, LinIsing.UISDC.RealSpin.Curve.phase_congr, LinIsing.UISDC.RealSpin.Curve.phase_neg_pi, LinIsing.UISDC.RealSpin.Curve.phase_one, LinIsing.UISDC.RealSpin.Curve.phase_sep, LinIsing.UISDC.RealSpin.Curve.phase_star, LinIsing.UISDC.RealSpin.Curve.phase_term, LinIsing.UISDC.RealSpin.Curve.phase_unit, LinIsing.UISDC.RealSpin.Curve.physBlock, LinIsing.UISDC.RealSpin.Curve.physBlock_left, LinIsing.UISDC.RealSpin.Curve.physBlock_right, LinIsing.UISDC.RealSpin.Curve.plus, LinIsing.UISDC.RealSpin.Curve.plus_cross, LinIsing.UISDC.RealSpin.Curve.plus_minus, LinIsing.UISDC.RealSpin.Curve.point, LinIsing.UISDC.RealSpin.Curve.point_law, LinIsing.UISDC.RealSpin.Curve.point_pos, LinIsing.UISDC.RealSpin.Curve.pole, LinIsing.UISDC.RealSpin.Curve.pole_bottom, LinIsing.UISDC.RealSpin.Curve.pole_end, LinIsing.UISDC.RealSpin.Curve.pole_positive, LinIsing.UISDC.RealSpin.Curve.pole_small, LinIsing.UISDC.RealSpin.Curve.pole_top, LinIsing.UISDC.RealSpin.Curve.posIndex, LinIsing.UISDC.RealSpin.Curve.pref, LinIsing.UISDC.RealSpin.Curve.pref_pair, LinIsing.UISDC.RealSpin.Curve.prefix_fourth, LinIsing.UISDC.RealSpin.Curve.prefix_pos, LinIsing.UISDC.RealSpin.Curve.rPrime, LinIsing.UISDC.RealSpin.Curve.rPrime_cont, LinIsing.UISDC.RealSpin.Curve.rad, LinIsing.UISDC.RealSpin.Curve.rad_cross, LinIsing.UISDC.RealSpin.Curve.rad_eq_of_cos_eq, LinIsing.UISDC.RealSpin.Curve.rad_neg, LinIsing.UISDC.RealSpin.Curve.rad_pi, LinIsing.UISDC.RealSpin.Curve.rad_pos, LinIsing.UISDC.RealSpin.Curve.rad_sep, LinIsing.UISDC.RealSpin.Curve.rad_small, LinIsing.UISDC.RealSpin.Curve.rad_zero, LinIsing.UISDC.RealSpin.Curve.radialSet, LinIsing.UISDC.RealSpin.Curve.radial_H, LinIsing.UISDC.RealSpin.Curve.radial_W, LinIsing.UISDC.RealSpin.Curve.radial_mem, LinIsing.UISDC.RealSpin.Curve.radial_pole, LinIsing.UISDC.RealSpin.Curve.ratio_gt, LinIsing.UISDC.RealSpin.Curve.reciprocal_amplitude, LinIsing.UISDC.RealSpin.Curve.refBlock, LinIsing.UISDC.RealSpin.Curve.refMat, LinIsing.UISDC.RealSpin.Curve.refReal, LinIsing.UISDC.RealSpin.Curve.ref_abs_det, LinIsing.UISDC.RealSpin.Curve.ref_entry, LinIsing.UISDC.RealSpin.Curve.ref_nonzero, LinIsing.UISDC.RealSpin.Curve.ref_opposite, LinIsing.UISDC.RealSpin.Curve.ref_orthogonal, LinIsing.UISDC.RealSpin.Curve.reflect_alpha, LinIsing.UISDC.RealSpin.Curve.reva_pos, LinIsing.UISDC.RealSpin.Curve.rotate, LinIsing.UISDC.RealSpin.Curve.rotate_star, LinIsing.UISDC.RealSpin.Curve.s, LinIsing.UISDC.RealSpin.Curve.s_pi, LinIsing.UISDC.RealSpin.Curve.s_sq, LinIsing.UISDC.RealSpin.Curve.s_zero, LinIsing.UISDC.RealSpin.Curve.sc, LinIsing.UISDC.RealSpin.Curve.scaleRatio, LinIsing.UISDC.RealSpin.Curve.shell, LinIsing.UISDC.RealSpin.Curve.sign_axis, LinIsing.UISDC.RealSpin.Curve.signedWave, LinIsing.UISDC.RealSpin.Curve.signed_spectrum, LinIsing.UISDC.RealSpin.Curve.slope, LinIsing.UISDC.RealSpin.Curve.splitEquiv, LinIsing.UISDC.RealSpin.Curve.split_delta, LinIsing.UISDC.RealSpin.Curve.split_left, LinIsing.UISDC.RealSpin.Curve.split_right, LinIsing.UISDC.RealSpin.Curve.toggle_sum, LinIsing.UISDC.RealSpin.Curve.top, LinIsing.UISDC.RealSpin.Curve.top_inv, LinIsing.UISDC.RealSpin.Curve.top_pos, LinIsing.UISDC.RealSpin.Curve.transfer_limit, LinIsing.UISDC.RealSpin.Curve.trueH, LinIsing.UISDC.RealSpin.Curve.trueH_pos, LinIsing.UISDC.RealSpin.Curve.trueMass, LinIsing.UISDC.RealSpin.Curve.trueR, LinIsing.UISDC.RealSpin.Curve.trueR_lt, LinIsing.UISDC.RealSpin.Curve.trueR_pos, LinIsing.UISDC.RealSpin.Curve.trueW, LinIsing.UISDC.RealSpin.Curve.turn, LinIsing.UISDC.RealSpin.Curve.turn_square, LinIsing.UISDC.RealSpin.Curve.turn_star, LinIsing.UISDC.RealSpin.Curve.turn_unit, LinIsing.UISDC.RealSpin.Curve.u_factor, LinIsing.UISDC.RealSpin.Curve.unitary, LinIsing.UISDC.RealSpin.Curve.vacuum_cancel, LinIsing.UISDC.RealSpin.Curve.waveTerm, LinIsing.UISDC.RealSpin.Curve.weightTerm, LinIsing.UISDC.RealSpin.Curve.wick_grid, LinIsing.UISDC.RealSpin.Edges.all_pairs, LinIsing.UISDC.RealSpin.Edges.anchors, LinIsing.UISDC.RealSpin.Edges.atPlus, LinIsing.UISDC.RealSpin.Edges.atPlus_anti, LinIsing.UISDC.RealSpin.Edges.atPlus_eq, LinIsing.UISDC.RealSpin.Edges.atPlus_tendsto, LinIsing.UISDC.RealSpin.Edges.avg_dir, LinIsing.UISDC.RealSpin.Edges.avg_twoAt, LinIsing.UISDC.RealSpin.Edges.bond, LinIsing.UISDC.RealSpin.Edges.bond_pos, LinIsing.UISDC.RealSpin.Edges.cast_eq_small, LinIsing.UISDC.RealSpin.Edges.collar, LinIsing.UISDC.RealSpin.Edges.collar_in_window, LinIsing.UISDC.RealSpin.Edges.collar_next, LinIsing.UISDC.RealSpin.Edges.comparison_at_increased, LinIsing.UISDC.RealSpin.Edges.cutIneq, LinIsing.UISDC.RealSpin.Edges.cut_bound, LinIsing.UISDC.RealSpin.Edges.cut_limit, LinIsing.UISDC.RealSpin.Edges.deleted_pos, LinIsing.UISDC.RealSpin.Edges.density, LinIsing.UISDC.RealSpin.Edges.density_limit, LinIsing.UISDC.RealSpin.Edges.density_window, LinIsing.UISDC.RealSpin.Edges.dir, LinIsing.UISDC.RealSpin.Edges.dir_pos, LinIsing.UISDC.RealSpin.Edges.direction, LinIsing.UISDC.RealSpin.Edges.east, LinIsing.UISDC.RealSpin.Edges.east_anchors, LinIsing.UISDC.RealSpin.Edges.edge_eq, LinIsing.UISDC.RealSpin.Edges.erase_bond, LinIsing.UISDC.RealSpin.Edges.eventual_collar, LinIsing.UISDC.RealSpin.Edges.extra_pos, LinIsing.UISDC.RealSpin.Edges.fee, LinIsing.UISDC.RealSpin.Edges.fixed, LinIsing.UISDC.RealSpin.Edges.fixed_eq, LinIsing.UISDC.RealSpin.Edges.free, LinIsing.UISDC.RealSpin.Edges.freePart, LinIsing.UISDC.RealSpin.Edges.freePart_pos, LinIsing.UISDC.RealSpin.Edges.freePart_pull, LinIsing.UISDC.RealSpin.Edges.free_pos, LinIsing.UISDC.RealSpin.Edges.free_weight, LinIsing.UISDC.RealSpin.Edges.incl, LinIsing.UISDC.RealSpin.Edges.increased, LinIsing.UISDC.RealSpin.Edges.increased_periodic, LinIsing.UISDC.RealSpin.Edges.inj_window, LinIsing.UISDC.RealSpin.Edges.inner, LinIsing.UISDC.RealSpin.Edges.inside, LinIsing.UISDC.RealSpin.Edges.inside_collar, LinIsing.UISDC.RealSpin.Edges.mem_anchors, LinIsing.UISDC.RealSpin.Edges.multiply_twoAt, LinIsing.UISDC.RealSpin.Edges.north, LinIsing.UISDC.RealSpin.Edges.north_anchors, LinIsing.UISDC.RealSpin.Edges.omitted, LinIsing.UISDC.RealSpin.Edges.outside_anti, LinIsing.UISDC.RealSpin.Edges.outside_card, LinIsing.UISDC.RealSpin.Edges.pair_le_atPlus, LinIsing.UISDC.RealSpin.Edges.pair_le_one, LinIsing.UISDC.RealSpin.Edges.pair_neg, LinIsing.UISDC.RealSpin.Edges.pass_cut, LinIsing.UISDC.RealSpin.Edges.paste_value, LinIsing.UISDC.RealSpin.Edges.periodic, LinIsing.UISDC.RealSpin.Edges.periodic_bounds, LinIsing.UISDC.RealSpin.Edges.periodic_eq, LinIsing.UISDC.RealSpin.Edges.periodic_pos, LinIsing.UISDC.RealSpin.Edges.periodic_twoAt, LinIsing.UISDC.RealSpin.Edges.pinned_dir, LinIsing.UISDC.RealSpin.Edges.pinned_observable, LinIsing.UISDC.RealSpin.Edges.pinned_periodic, LinIsing.UISDC.RealSpin.Edges.pinned_twoAt, LinIsing.UISDC.RealSpin.Edges.plane_le_plus, LinIsing.UISDC.RealSpin.Edges.plane_neg, LinIsing.UISDC.RealSpin.Edges.plusPart, LinIsing.UISDC.RealSpin.Edges.plus_eq, LinIsing.UISDC.RealSpin.Edges.positive_cut, LinIsing.UISDC.RealSpin.Edges.pull_spin, LinIsing.UISDC.RealSpin.Edges.reduce, LinIsing.UISDC.RealSpin.Edges.strength, LinIsing.UISDC.RealSpin.Edges.surround, LinIsing.UISDC.RealSpin.Edges.tShift, LinIsing.UISDC.RealSpin.Edges.torus_pressure, LinIsing.UISDC.RealSpin.Edges.total_lower, LinIsing.UISDC.RealSpin.Edges.translate_dir, LinIsing.UISDC.RealSpin.Edges.translate_periodic, LinIsing.UISDC.RealSpin.Edges.twoAt, LinIsing.UISDC.RealSpin.Edges.twoAt_pm, LinIsing.UISDC.RealSpin.Edges.twoAt_pos, LinIsing.UISDC.RealSpin.Edges.window, LinIsing.UISDC.RealSpin.Edges.Λ, LinIsing.UISDC.RealSpin.FormFactor.Dispersion, LinIsing.UISDC.RealSpin.FormFactor.Dispersion.norm, LinIsing.UISDC.RealSpin.FormFactor.Dispersion.rel, LinIsing.UISDC.RealSpin.FormFactor.Dispersion.wt, LinIsing.UISDC.RealSpin.FormFactor.K, LinIsing.UISDC.RealSpin.FormFactor.Point, LinIsing.UISDC.RealSpin.FormFactor.Q, LinIsing.UISDC.RealSpin.FormFactor.condense, LinIsing.UISDC.RealSpin.FormFactor.den, LinIsing.UISDC.RealSpin.FormFactor.diff, LinIsing.UISDC.RealSpin.FormFactor.diff_antisymm, LinIsing.UISDC.RealSpin.FormFactor.four, LinIsing.UISDC.RealSpin.FormFactor.kernel, LinIsing.UISDC.RealSpin.FormFactor.kernel_antisymm, LinIsing.UISDC.RealSpin.FormFactor.mixing, LinIsing.UISDC.RealSpin.FormFactor.mixing_eq, LinIsing.UISDC.RealSpin.FormFactor.mixing_skew, LinIsing.UISDC.RealSpin.FormFactor.norm_omega, LinIsing.UISDC.RealSpin.FormFactor.omega, LinIsing.UISDC.RealSpin.FormFactor.omega_sq, LinIsing.UISDC.RealSpin.FormFactor.pair_norm, LinIsing.UISDC.RealSpin.FormFactor.paired, LinIsing.UISDC.RealSpin.FormFactor.prod_norm, LinIsing.UISDC.RealSpin.FormFactor.signed_weight, LinIsing.UISDC.RealSpin.FormFactor.six, LinIsing.UISDC.RealSpin.FormFactor.spectral, LinIsing.UISDC.RealSpin.FormFactor.vandermonde, LinIsing.UISDC.RealSpin.FormFactor.vertex, LinIsing.UISDC.RealSpin.FormFactor.vertex_norm, LinIsing.UISDC.RealSpin.FormFactor.weight, LinIsing.UISDC.RealSpin.FormFactor.weight_norm, LinIsing.UISDC.RealSpin.FormFactor.Δ, LinIsing.UISDC.RealSpin.Four.Local, LinIsing.UISDC.RealSpin.Four.Quad, LinIsing.UISDC.RealSpin.Four.Row, LinIsing.UISDC.RealSpin.Four.W, LinIsing.UISDC.RealSpin.Four.X, LinIsing.UISDC.RealSpin.Four.Y, LinIsing.UISDC.RealSpin.Four.Z, LinIsing.UISDC.RealSpin.Four.b, LinIsing.UISDC.RealSpin.Four.b_not, LinIsing.UISDC.RealSpin.Four.b_sq, LinIsing.UISDC.RealSpin.Four.bond, LinIsing.UISDC.RealSpin.Four.bond_acts, LinIsing.UISDC.RealSpin.Four.bond_expansion, LinIsing.UISDC.RealSpin.Four.box_ghs, LinIsing.UISDC.RealSpin.Four.finite_graph_ghs, LinIsing.UISDC.RealSpin.Four.localW, LinIsing.UISDC.RealSpin.Four.localX, LinIsing.UISDC.RealSpin.Four.localY, LinIsing.UISDC.RealSpin.Four.localZ, LinIsing.UISDC.RealSpin.Four.local_one, LinIsing.UISDC.RealSpin.Four.local_pos, LinIsing.UISDC.RealSpin.Four.mono, LinIsing.UISDC.RealSpin.Four.pack, LinIsing.UISDC.RealSpin.Four.parities, LinIsing.UISDC.RealSpin.Four.rows_nonneg, LinIsing.UISDC.RealSpin.Four.simple_graph_ghs, LinIsing.UISDC.RealSpin.Four.swapW, LinIsing.UISDC.RealSpin.Four.swapW_on, LinIsing.UISDC.RealSpin.Four.swapY, LinIsing.UISDC.RealSpin.Four.swapY_on, LinIsing.UISDC.RealSpin.Four.swapZ, LinIsing.UISDC.RealSpin.Four.swapZ_on, LinIsing.UISDC.RealSpin.Four.total, LinIsing.UISDC.RealSpin.Four.total_acts, LinIsing.UISDC.RealSpin.Four.total_pack, LinIsing.UISDC.RealSpin.Four.weight_pack, LinIsing.UISDC.RealSpin.Mesh.a_bij, LinIsing.UISDC.RealSpin.Mesh.a_coords, LinIsing.UISDC.RealSpin.Mesh.a_eq, LinIsing.UISDC.RealSpin.Mesh.a_sum, LinIsing.UISDC.RealSpin.Mesh.atNode, LinIsing.UISDC.RealSpin.Mesh.at_first, LinIsing.UISDC.RealSpin.Mesh.at_last, LinIsing.UISDC.RealSpin.Mesh.at_strict, LinIsing.UISDC.RealSpin.Mesh.average, LinIsing.UISDC.RealSpin.Mesh.block, LinIsing.UISDC.RealSpin.Mesh.block_cover, LinIsing.UISDC.RealSpin.Mesh.block_disjoint, LinIsing.UISDC.RealSpin.Mesh.block_dist, LinIsing.UISDC.RealSpin.Mesh.block_error, LinIsing.UISDC.RealSpin.Mesh.block_finite, LinIsing.UISDC.RealSpin.Mesh.block_mass, LinIsing.UISDC.RealSpin.Mesh.block_measure, LinIsing.UISDC.RealSpin.Mesh.block_subset, LinIsing.UISDC.RealSpin.Mesh.bound_sum, LinIsing.UISDC.RealSpin.Mesh.box, LinIsing.UISDC.RealSpin.Mesh.cell, LinIsing.UISDC.RealSpin.Mesh.cell_cover, LinIsing.UISDC.RealSpin.Mesh.cell_mem, LinIsing.UISDC.RealSpin.Mesh.cell_mvt, LinIsing.UISDC.RealSpin.Mesh.cell_points, LinIsing.UISDC.RealSpin.Mesh.cell_unique, LinIsing.UISDC.RealSpin.Mesh.centered_bound, LinIsing.UISDC.RealSpin.Mesh.closed, LinIsing.UISDC.RealSpin.Mesh.closed_compact, LinIsing.UISDC.RealSpin.Mesh.cube_subset, LinIsing.UISDC.RealSpin.Mesh.delta, LinIsing.UISDC.RealSpin.Mesh.delta_sub, LinIsing.UISDC.RealSpin.Mesh.delta_uniform, LinIsing.UISDC.RealSpin.Mesh.delta_zero, LinIsing.UISDC.RealSpin.Mesh.double_bound, LinIsing.UISDC.RealSpin.Mesh.double_zero, LinIsing.UISDC.RealSpin.Mesh.endpoint_sum, LinIsing.UISDC.RealSpin.Mesh.forward_bound, LinIsing.UISDC.RealSpin.Mesh.grid_reindex, LinIsing.UISDC.RealSpin.Mesh.idxA, LinIsing.UISDC.RealSpin.Mesh.idxP, LinIsing.UISDC.RealSpin.Mesh.integralMean, LinIsing.UISDC.RealSpin.Mesh.integral_cells, LinIsing.UISDC.RealSpin.Mesh.left, LinIsing.UISDC.RealSpin.Mesh.len_step, LinIsing.UISDC.RealSpin.Mesh.len_top, LinIsing.UISDC.RealSpin.Mesh.measurable_block, LinIsing.UISDC.RealSpin.Mesh.mesh_zero, LinIsing.UISDC.RealSpin.Mesh.mid, LinIsing.UISDC.RealSpin.Mesh.node_bounds, LinIsing.UISDC.RealSpin.Mesh.nodes_lt, LinIsing.UISDC.RealSpin.Mesh.p_bij, LinIsing.UISDC.RealSpin.Mesh.p_coords, LinIsing.UISDC.RealSpin.Mesh.p_eq, LinIsing.UISDC.RealSpin.Mesh.p_sum, LinIsing.UISDC.RealSpin.Mesh.riemann_bound, LinIsing.UISDC.RealSpin.Mesh.right, LinIsing.UISDC.RealSpin.Mesh.right_eq, LinIsing.UISDC.RealSpin.Mesh.right_mem, LinIsing.UISDC.RealSpin.Mesh.sample, LinIsing.UISDC.RealSpin.Mesh.sample_mem, LinIsing.UISDC.RealSpin.Mesh.step, LinIsing.UISDC.RealSpin.Mesh.step_mul, LinIsing.UISDC.RealSpin.Mesh.step_pos, LinIsing.UISDC.RealSpin.Mesh.varying_riemann, LinIsing.UISDC.RealSpin.Mesh.width, LinIsing.UISDC.RealSpin.Particles.abs_prod_bound, LinIsing.UISDC.RealSpin.Particles.active, LinIsing.UISDC.RealSpin.Particles.actual_tuple, LinIsing.UISDC.RealSpin.Particles.all_sites, LinIsing.UISDC.RealSpin.Particles.average_bound, LinIsing.UISDC.RealSpin.Particles.base_bound, LinIsing.UISDC.RealSpin.Particles.budget, LinIsing.UISDC.RealSpin.Particles.budget_pos, LinIsing.UISDC.RealSpin.Particles.cap, LinIsing.UISDC.RealSpin.Particles.cap_sum, LinIsing.UISDC.RealSpin.Particles.common, LinIsing.UISDC.RealSpin.Particles.continuous_weighted, LinIsing.UISDC.RealSpin.Particles.continuum, LinIsing.UISDC.RealSpin.Particles.continuum_K, LinIsing.UISDC.RealSpin.Particles.continuum_W, LinIsing.UISDC.RealSpin.Particles.continuum_neg, LinIsing.UISDC.RealSpin.Particles.corrected, LinIsing.UISDC.RealSpin.Particles.corrected_average, LinIsing.UISDC.RealSpin.Particles.corrected_limit, LinIsing.UISDC.RealSpin.Particles.cylinder_eq, LinIsing.UISDC.RealSpin.Particles.fiber_card, LinIsing.UISDC.RealSpin.Particles.grid_budget, LinIsing.UISDC.RealSpin.Particles.hyperbolic_squared, LinIsing.UISDC.RealSpin.Particles.leg, LinIsing.UISDC.RealSpin.Particles.leg_budget, LinIsing.UISDC.RealSpin.Particles.leg_limit, LinIsing.UISDC.RealSpin.Particles.leg_product, LinIsing.UISDC.RealSpin.Particles.one_body, LinIsing.UISDC.RealSpin.Particles.pair_diag, LinIsing.UISDC.RealSpin.Particles.pair_swap, LinIsing.UISDC.RealSpin.Particles.pair_symm, LinIsing.UISDC.RealSpin.Particles.pair_tuple, LinIsing.UISDC.RealSpin.Particles.physical_mean, LinIsing.UISDC.RealSpin.Particles.plane_series, LinIsing.UISDC.RealSpin.Particles.positive_diag, LinIsing.UISDC.RealSpin.Particles.positive_perm, LinIsing.UISDC.RealSpin.Particles.positive_series, LinIsing.UISDC.RealSpin.Particles.residue_power, LinIsing.UISDC.RealSpin.Particles.sector, LinIsing.UISDC.RealSpin.Particles.sector_exists, LinIsing.UISDC.RealSpin.Particles.sector_formula, LinIsing.UISDC.RealSpin.Particles.sector_mem, LinIsing.UISDC.RealSpin.Particles.sector_nd, LinIsing.UISDC.RealSpin.Particles.sector_unique, LinIsing.UISDC.RealSpin.Particles.sine_bound, LinIsing.UISDC.RealSpin.Particles.sine_half, LinIsing.UISDC.RealSpin.Particles.site_pair_bound, LinIsing.UISDC.RealSpin.Particles.term, LinIsing.UISDC.RealSpin.Particles.term_budget, LinIsing.UISDC.RealSpin.Particles.term_limit, LinIsing.UISDC.RealSpin.Particles.tuple_sector, LinIsing.UISDC.RealSpin.Particles.vacuum, LinIsing.UISDC.RealSpin.Particles.wave_cos, LinIsing.UISDC.RealSpin.Particles.weighted, LinIsing.UISDC.RealSpin.Particles.weighted_bound, LinIsing.UISDC.RealSpin.Particles.width_limit, LinIsing.UISDC.RealSpin.Particles.zero_particle, LinIsing.UISDC.RealSpin.Plane.periodic_onsite, LinIsing.UISDC.RealSpin.Plane.plane_onsite, LinIsing.UISDC.RealSpin.Plane.real_open, LinIsing.UISDC.RealSpin.Plane.scalar_continuity, LinIsing.UISDC.RealSpin.Plane.seriesAt, LinIsing.UISDC.RealSpin.Plane.sumAt, LinIsing.UISDC.RealSpin.Plane.sumAt_continuous, LinIsing.UISDC.RealSpin.Plane.sumAt_real, LinIsing.UISDC.RealSpin.Plus.Cylinder, LinIsing.UISDC.RealSpin.Plus.Cylinder.cont, LinIsing.UISDC.RealSpin.Plus.Cylinder.ker, LinIsing.UISDC.RealSpin.Plus.Cylinder.shift, LinIsing.UISDC.RealSpin.Plus.FunctionOnSpins, LinIsing.UISDC.RealSpin.Plus.Realizes, LinIsing.UISDC.RealSpin.Plus.Realizes.cylinder, LinIsing.UISDC.RealSpin.Plus.Realizes.dlr, LinIsing.UISDC.RealSpin.Plus.Realizes.integral_ker, LinIsing.UISDC.RealSpin.Plus.Realizes.pair_eq, LinIsing.UISDC.RealSpin.Plus.Realizes.shift_eq, LinIsing.UISDC.RealSpin.Plus.Realizes.shift_upper, LinIsing.UISDC.RealSpin.Plus.Realizes.stationary, LinIsing.UISDC.RealSpin.Plus.boxMeasure, LinIsing.UISDC.RealSpin.Plus.boxMeasure_integral, LinIsing.UISDC.RealSpin.Plus.boxPMF, LinIsing.UISDC.RealSpin.Plus.cluster_aux, LinIsing.UISDC.RealSpin.Plus.cluster_axis, LinIsing.UISDC.RealSpin.Plus.conditional_twice, LinIsing.UISDC.RealSpin.Plus.cylinder_converges, LinIsing.UISDC.RealSpin.Plus.cylinder_of_support, LinIsing.UISDC.RealSpin.Plus.extMean, LinIsing.UISDC.RealSpin.Plus.extMean_1, LinIsing.UISDC.RealSpin.Plus.extMean_add, LinIsing.UISDC.RealSpin.Plus.extMean_ker, LinIsing.UISDC.RealSpin.Plus.extMean_pair, LinIsing.UISDC.RealSpin.Plus.extMean_pos, LinIsing.UISDC.RealSpin.Plus.extMean_scale, LinIsing.UISDC.RealSpin.Plus.extMean_spin, LinIsing.UISDC.RealSpin.Plus.extMean_sub, LinIsing.UISDC.RealSpin.Plus.extend_pullback, LinIsing.UISDC.RealSpin.Plus.finite_cluster_aux, LinIsing.UISDC.RealSpin.Plus.hit, LinIsing.UISDC.RealSpin.Plus.ker, LinIsing.UISDC.RealSpin.Plus.ker_eq, LinIsing.UISDC.RealSpin.Plus.ker_splice, LinIsing.UISDC.RealSpin.Plus.localEvents, LinIsing.UISDC.RealSpin.Plus.localEvents_gen, LinIsing.UISDC.RealSpin.Plus.localEvents_pi, LinIsing.UISDC.RealSpin.Plus.local_of_splice, LinIsing.UISDC.RealSpin.Plus.move_ext, LinIsing.UISDC.RealSpin.Plus.pair, LinIsing.UISDC.RealSpin.Plus.pair_cylinder, LinIsing.UISDC.RealSpin.Plus.plus_mean_limit, LinIsing.UISDC.RealSpin.Plus.plus_pair_limit, LinIsing.UISDC.RealSpin.Plus.splice_twice, LinIsing.UISDC.RealSpin.Plus.state_and_cluster, LinIsing.UISDC.RealSpin.Plus.state_exists, LinIsing.UISDC.RealSpin.Replica.Acts, LinIsing.UISDC.RealSpin.Replica.Acts.add, LinIsing.UISDC.RealSpin.Replica.Acts.at_site, LinIsing.UISDC.RealSpin.Replica.Acts.const, LinIsing.UISDC.RealSpin.Replica.Acts.exp, LinIsing.UISDC.RealSpin.Replica.Acts.finset_sum, LinIsing.UISDC.RealSpin.Replica.Acts.mul, LinIsing.UISDC.RealSpin.Replica.Acts.of_limit, LinIsing.UISDC.RealSpin.Replica.Acts.pow, LinIsing.UISDC.RealSpin.Replica.Acts.sum_nonneg, LinIsing.UISDC.RealSpin.Replica.Cone, LinIsing.UISDC.RealSpin.Replica.avg_add, LinIsing.UISDC.RealSpin.Replica.avg_l, LinIsing.UISDC.RealSpin.Replica.avg_minus, LinIsing.UISDC.RealSpin.Replica.avg_minus_minus, LinIsing.UISDC.RealSpin.Replica.avg_neg, LinIsing.UISDC.RealSpin.Replica.avg_one, LinIsing.UISDC.RealSpin.Replica.avg_plus, LinIsing.UISDC.RealSpin.Replica.avg_r, LinIsing.UISDC.RealSpin.Replica.avg_split, LinIsing.UISDC.RealSpin.Replica.avg_three, LinIsing.UISDC.RealSpin.Replica.four_to_cumulant, LinIsing.UISDC.RealSpin.Replica.minus, LinIsing.UISDC.RealSpin.Replica.norm_square, LinIsing.UISDC.RealSpin.Replica.norm_weight, LinIsing.UISDC.RealSpin.Replica.plus, LinIsing.UISDC.RealSpin.Replica.square, LinIsing.UISDC.RealSpin.ScalarExpansion, LinIsing.UISDC.RealSpin.Spin.Boost, LinIsing.UISDC.RealSpin.Spin.Boost.c, LinIsing.UISDC.RealSpin.Spin.Boost.cs, LinIsing.UISDC.RealSpin.Spin.Boost.double, LinIsing.UISDC.RealSpin.Spin.Boost.inv, LinIsing.UISDC.RealSpin.Spin.Boost.inv_inv, LinIsing.UISDC.RealSpin.Spin.Boost.layer, LinIsing.UISDC.RealSpin.Spin.Boost.layer_adj, LinIsing.UISDC.RealSpin.Spin.Boost.layer_inv, LinIsing.UISDC.RealSpin.Spin.Boost.layer_parity, LinIsing.UISDC.RealSpin.Spin.Boost.layer_reverse, LinIsing.UISDC.RealSpin.Spin.Boost.norm, LinIsing.UISDC.RealSpin.Spin.Boost.ru, LinIsing.UISDC.RealSpin.Spin.Boost.rv, LinIsing.UISDC.RealSpin.Spin.Boost.s, LinIsing.UISDC.RealSpin.Spin.Boost.star_c, LinIsing.UISDC.RealSpin.Spin.Boost.star_s, LinIsing.UISDC.RealSpin.Spin.Character, LinIsing.UISDC.RealSpin.Spin.Character.eigen, LinIsing.UISDC.RealSpin.Spin.Character.momentum, LinIsing.UISDC.RealSpin.Spin.Character.parity, LinIsing.UISDC.RealSpin.Spin.Dominates, LinIsing.UISDC.RealSpin.Spin.Dominates.mul, LinIsing.UISDC.RealSpin.Spin.Dominates.norm, LinIsing.UISDC.RealSpin.Spin.Dominates.pow, LinIsing.UISDC.RealSpin.Spin.Dominates.vanish, LinIsing.UISDC.RealSpin.Spin.Frame, LinIsing.UISDC.RealSpin.Spin.Frame.aligned, LinIsing.UISDC.RealSpin.Spin.Frame.constantI, LinIsing.UISDC.RealSpin.Spin.Frame.diff, LinIsing.UISDC.RealSpin.Spin.Frame.injective, LinIsing.UISDC.RealSpin.Spin.Frame.phase, LinIsing.UISDC.RealSpin.Spin.Frame.pos, LinIsing.UISDC.RealSpin.Spin.Frame.reflected, LinIsing.UISDC.RealSpin.Spin.Frame.roots, LinIsing.UISDC.RealSpin.Spin.Frame.system, LinIsing.UISDC.RealSpin.Spin.Frame.unit, LinIsing.UISDC.RealSpin.Spin.Frame.vanish, LinIsing.UISDC.RealSpin.Spin.Grid, LinIsing.UISDC.RealSpin.Spin.Grid.char, LinIsing.UISDC.RealSpin.Spin.Grid.character, LinIsing.UISDC.RealSpin.Spin.Grid.charge, LinIsing.UISDC.RealSpin.Spin.Grid.cycle_pair, LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_eq, LinIsing.UISDC.RealSpin.Spin.Grid.cylinder_trace, LinIsing.UISDC.RealSpin.Spin.Grid.dispersion, LinIsing.UISDC.RealSpin.Spin.Grid.eigen, LinIsing.UISDC.RealSpin.Spin.Grid.even, LinIsing.UISDC.RealSpin.Spin.Grid.even_limit, LinIsing.UISDC.RealSpin.Spin.Grid.frame, LinIsing.UISDC.RealSpin.Spin.Grid.full_limit, LinIsing.UISDC.RealSpin.Spin.Grid.hx, LinIsing.UISDC.RealSpin.Spin.Grid.mat, LinIsing.UISDC.RealSpin.Spin.Grid.momentum, LinIsing.UISDC.RealSpin.Spin.Grid.move_spin, LinIsing.UISDC.RealSpin.Spin.Grid.occ, LinIsing.UISDC.RealSpin.Spin.Grid.occ_nil, LinIsing.UISDC.RealSpin.Spin.Grid.occ_self, LinIsing.UISDC.RealSpin.Spin.Grid.odd_occ, LinIsing.UISDC.RealSpin.Spin.Grid.parity, LinIsing.UISDC.RealSpin.Spin.Grid.parity_insert, LinIsing.UISDC.RealSpin.Spin.Grid.parity_vac, LinIsing.UISDC.RealSpin.Spin.Grid.radial, LinIsing.UISDC.RealSpin.Spin.Grid.readout, LinIsing.UISDC.RealSpin.Spin.Grid.readout_term, LinIsing.UISDC.RealSpin.Spin.Grid.resolution, LinIsing.UISDC.RealSpin.Spin.Grid.rpos, LinIsing.UISDC.RealSpin.Spin.Grid.rprod_bounds, LinIsing.UISDC.RealSpin.Spin.Grid.scaled, LinIsing.UISDC.RealSpin.Spin.Grid.scaled_comm, LinIsing.UISDC.RealSpin.Spin.Grid.scaled_eigen, LinIsing.UISDC.RealSpin.Spin.Grid.scaled_periodic, LinIsing.UISDC.RealSpin.Spin.Grid.scaled_pos, LinIsing.UISDC.RealSpin.Spin.Grid.shift_vac, LinIsing.UISDC.RealSpin.Spin.Grid.signed_readout, LinIsing.UISDC.RealSpin.Spin.Grid.trace_limit, LinIsing.UISDC.RealSpin.Spin.Grid.trace_vac, LinIsing.UISDC.RealSpin.Spin.Grid.twisted, LinIsing.UISDC.RealSpin.Spin.Grid.vac, LinIsing.UISDC.RealSpin.Spin.Grid.vacuumTrace, LinIsing.UISDC.RealSpin.Spin.Matching, LinIsing.UISDC.RealSpin.Spin.Matching.Twist, LinIsing.UISDC.RealSpin.Spin.Matching.Twist.real, LinIsing.UISDC.RealSpin.Spin.Matching.Twist.sq, LinIsing.UISDC.RealSpin.Spin.Matching.across, LinIsing.UISDC.RealSpin.Spin.Matching.across_op, LinIsing.UISDC.RealSpin.Spin.Matching.actP, LinIsing.UISDC.RealSpin.Spin.Matching.actQ, LinIsing.UISDC.RealSpin.Spin.Matching.adj, LinIsing.UISDC.RealSpin.Spin.Matching.along, LinIsing.UISDC.RealSpin.Spin.Matching.along_inside, LinIsing.UISDC.RealSpin.Spin.Matching.along_phase, LinIsing.UISDC.RealSpin.Spin.Matching.along_seam, LinIsing.UISDC.RealSpin.Spin.Matching.anti, LinIsing.UISDC.RealSpin.Spin.Matching.commP, LinIsing.UISDC.RealSpin.Spin.Matching.commQ, LinIsing.UISDC.RealSpin.Spin.Matching.commute, LinIsing.UISDC.RealSpin.Spin.Matching.op, LinIsing.UISDC.RealSpin.Spin.Matching.parity, LinIsing.UISDC.RealSpin.Spin.Matching.periodic, LinIsing.UISDC.RealSpin.Spin.Matching.real, LinIsing.UISDC.RealSpin.Spin.Matching.reverse, LinIsing.UISDC.RealSpin.Spin.Matching.skewP, LinIsing.UISDC.RealSpin.Spin.Matching.skewQ, LinIsing.UISDC.RealSpin.Spin.Matching.sq, LinIsing.UISDC.RealSpin.Spin.Matching.square, LinIsing.UISDC.RealSpin.Spin.Matching.step, LinIsing.UISDC.RealSpin.Spin.Matching.stepP, LinIsing.UISDC.RealSpin.Spin.Matching.stepQ, LinIsing.UISDC.RealSpin.Spin.Matching.wave_eq, LinIsing.UISDC.RealSpin.Spin.Matching.wave_step, LinIsing.UISDC.RealSpin.Spin.Reversal, LinIsing.UISDC.RealSpin.Spin.Reversal.adj_mem, LinIsing.UISDC.RealSpin.Spin.Reversal.first, LinIsing.UISDC.RealSpin.Spin.Reversal.inv, LinIsing.UISDC.RealSpin.Spin.Reversal.p_mem, LinIsing.UISDC.RealSpin.Spin.Reversal.q_mem, LinIsing.UISDC.RealSpin.Spin.Reversal.reverser, LinIsing.UISDC.RealSpin.Spin.Reversal.second, LinIsing.UISDC.RealSpin.Spin.Reversal.unit, LinIsing.UISDC.RealSpin.Spin.Row, LinIsing.UISDC.RealSpin.Spin.Shell, LinIsing.UISDC.RealSpin.Spin.Shell.diag, LinIsing.UISDC.RealSpin.Spin.Shell.eigen, LinIsing.UISDC.RealSpin.Spin.Shell.evalP, LinIsing.UISDC.RealSpin.Spin.Shell.evalQ, LinIsing.UISDC.RealSpin.Spin.Shell.half, LinIsing.UISDC.RealSpin.Spin.Shell.ne, LinIsing.UISDC.RealSpin.Spin.Shell.real, LinIsing.UISDC.RealSpin.Spin.X, LinIsing.UISDC.RealSpin.Spin.X_string, LinIsing.UISDC.RealSpin.Spin.Xs, LinIsing.UISDC.RealSpin.Spin.Xs_adj, LinIsing.UISDC.RealSpin.Spin.Xs_comm, LinIsing.UISDC.RealSpin.Spin.Xs_empty, LinIsing.UISDC.RealSpin.Spin.Xs_inv, LinIsing.UISDC.RealSpin.Spin.Xs_transpose, LinIsing.UISDC.RealSpin.Spin.Xs_xor, LinIsing.UISDC.RealSpin.Spin.Z, LinIsing.UISDC.RealSpin.Spin.ZZ_cat, LinIsing.UISDC.RealSpin.Spin.ZZ_same, LinIsing.UISDC.RealSpin.Spin.Z_Xs, LinIsing.UISDC.RealSpin.Spin.Z_Xs_neg, LinIsing.UISDC.RealSpin.Spin.Z_Xs_pos, LinIsing.UISDC.RealSpin.Spin.Z_adj, LinIsing.UISDC.RealSpin.Spin.Z_comm, LinIsing.UISDC.RealSpin.Spin.Z_inv, LinIsing.UISDC.RealSpin.Spin.Z_transpose, LinIsing.UISDC.RealSpin.Spin.across_entry, LinIsing.UISDC.RealSpin.Spin.agreesOff, LinIsing.UISDC.RealSpin.Spin.allFlip, LinIsing.UISDC.RealSpin.Spin.allFlip_Z, LinIsing.UISDC.RealSpin.Spin.allFlip_p, LinIsing.UISDC.RealSpin.Spin.allFlip_q, LinIsing.UISDC.RealSpin.Spin.ann, LinIsing.UISDC.RealSpin.Spin.ann_adj, LinIsing.UISDC.RealSpin.Spin.anti_character, LinIsing.UISDC.RealSpin.Spin.atom, LinIsing.UISDC.RealSpin.Spin.before, LinIsing.UISDC.RealSpin.Spin.betweenSum, LinIsing.UISDC.RealSpin.Spin.boost, LinIsing.UISDC.RealSpin.Spin.boost_act, LinIsing.UISDC.RealSpin.Spin.boost_comm, LinIsing.UISDC.RealSpin.Spin.boost_inv, LinIsing.UISDC.RealSpin.Spin.boost_move, LinIsing.UISDC.RealSpin.Spin.boost_square, LinIsing.UISDC.RealSpin.Spin.cat, LinIsing.UISDC.RealSpin.Spin.cat_mode, LinIsing.UISDC.RealSpin.Spin.cat_ne, LinIsing.UISDC.RealSpin.Spin.cat_op, LinIsing.UISDC.RealSpin.Spin.cat_pq, LinIsing.UISDC.RealSpin.Spin.chain, LinIsing.UISDC.RealSpin.Spin.chain_const, LinIsing.UISDC.RealSpin.Spin.characters, LinIsing.UISDC.RealSpin.Spin.complex_prod, LinIsing.UISDC.RealSpin.Spin.conj_phaseTerm, LinIsing.UISDC.RealSpin.Spin.contraction, LinIsing.UISDC.RealSpin.Spin.coupleX, LinIsing.UISDC.RealSpin.Spin.coupleX_c, LinIsing.UISDC.RealSpin.Spin.coupleX_half, LinIsing.UISDC.RealSpin.Spin.coupleX_s, LinIsing.UISDC.RealSpin.Spin.coupleY, LinIsing.UISDC.RealSpin.Spin.coupleY_c, LinIsing.UISDC.RealSpin.Spin.coupleY_s, LinIsing.UISDC.RealSpin.Spin.couple_between, LinIsing.UISDC.RealSpin.Spin.couple_edge, LinIsing.UISDC.RealSpin.Spin.couple_pair, LinIsing.UISDC.RealSpin.Spin.couple_side, LinIsing.UISDC.RealSpin.Spin.cycleEnergy, LinIsing.UISDC.RealSpin.Spin.cycleEnergy_eq, LinIsing.UISDC.RealSpin.Spin.cyclePair, LinIsing.UISDC.RealSpin.Spin.cycle_insert, LinIsing.UISDC.RealSpin.Spin.cycle_marked, LinIsing.UISDC.RealSpin.Spin.cycle_product, LinIsing.UISDC.RealSpin.Spin.cycle_trace, LinIsing.UISDC.RealSpin.Spin.diagonalTerm, LinIsing.UISDC.RealSpin.Spin.edgeValue, LinIsing.UISDC.RealSpin.Spin.entry, LinIsing.UISDC.RealSpin.Spin.entry_pos, LinIsing.UISDC.RealSpin.Spin.exp_sq, LinIsing.UISDC.RealSpin.Spin.flip, LinIsing.UISDC.RealSpin.Spin.flip_cat, LinIsing.UISDC.RealSpin.Spin.flip_flip, LinIsing.UISDC.RealSpin.Spin.flip_same, LinIsing.UISDC.RealSpin.Spin.gate, LinIsing.UISDC.RealSpin.Spin.gate_charge, LinIsing.UISDC.RealSpin.Spin.gate_inside, LinIsing.UISDC.RealSpin.Spin.gate_string, LinIsing.UISDC.RealSpin.Spin.gate_wrap, LinIsing.UISDC.RealSpin.Spin.geometric, LinIsing.UISDC.RealSpin.Spin.geometric_odd, LinIsing.UISDC.RealSpin.Spin.geometric_one, LinIsing.UISDC.RealSpin.Spin.geometric_zero, LinIsing.UISDC.RealSpin.Spin.gram, LinIsing.UISDC.RealSpin.Spin.ground, LinIsing.UISDC.RealSpin.Spin.half_exists, LinIsing.UISDC.RealSpin.Spin.idx, LinIsing.UISDC.RealSpin.Spin.idx_add, LinIsing.UISDC.RealSpin.Spin.idx_cast_val, LinIsing.UISDC.RealSpin.Spin.idx_small, LinIsing.UISDC.RealSpin.Spin.insertSpin, LinIsing.UISDC.RealSpin.Spin.insertSpin_adj, LinIsing.UISDC.RealSpin.Spin.insertSpin_eq, LinIsing.UISDC.RealSpin.Spin.insertSpin_lin, LinIsing.UISDC.RealSpin.Spin.insertSpin_mem, LinIsing.UISDC.RealSpin.Spin.insertSpin_mul, LinIsing.UISDC.RealSpin.Spin.insertSpin_vacuum, LinIsing.UISDC.RealSpin.Spin.inserted_system, LinIsing.UISDC.RealSpin.Spin.lambda, LinIsing.UISDC.RealSpin.Spin.lambda_pos, LinIsing.UISDC.RealSpin.Spin.lambda_unique, LinIsing.UISDC.RealSpin.Spin.layer_square, LinIsing.UISDC.RealSpin.Spin.len, LinIsing.UISDC.RealSpin.Spin.len_limit, LinIsing.UISDC.RealSpin.Spin.lin, LinIsing.UISDC.RealSpin.Spin.lin_adj, LinIsing.UISDC.RealSpin.Spin.lin_lin, LinIsing.UISDC.RealSpin.Spin.lin_mem, LinIsing.UISDC.RealSpin.Spin.lists, LinIsing.UISDC.RealSpin.Spin.lists_nodup, LinIsing.UISDC.RealSpin.Spin.marked, LinIsing.UISDC.RealSpin.Spin.marked_chain, LinIsing.UISDC.RealSpin.Spin.mixP, LinIsing.UISDC.RealSpin.Spin.mixP_eq, LinIsing.UISDC.RealSpin.Spin.mixQ, LinIsing.UISDC.RealSpin.Spin.mixQ_eq, LinIsing.UISDC.RealSpin.Spin.mixedC, LinIsing.UISDC.RealSpin.Spin.mixedD, LinIsing.UISDC.RealSpin.Spin.modes, LinIsing.UISDC.RealSpin.Spin.nil_mem_lists, LinIsing.UISDC.RealSpin.Spin.normX, LinIsing.UISDC.RealSpin.Spin.normX_pos, LinIsing.UISDC.RealSpin.Spin.normX_relation, LinIsing.UISDC.RealSpin.Spin.normX_sq, LinIsing.UISDC.RealSpin.Spin.oddSpace, LinIsing.UISDC.RealSpin.Spin.op_tendsto, LinIsing.UISDC.RealSpin.Spin.open_chain, LinIsing.UISDC.RealSpin.Spin.p, LinIsing.UISDC.RealSpin.Spin.p_adj, LinIsing.UISDC.RealSpin.Spin.p_atom, LinIsing.UISDC.RealSpin.Spin.p_lin, LinIsing.UISDC.RealSpin.Spin.p_q_next, LinIsing.UISDC.RealSpin.Spin.p_q_wrap, LinIsing.UISDC.RealSpin.Spin.p_skew, LinIsing.UISDC.RealSpin.Spin.p_sq, LinIsing.UISDC.RealSpin.Spin.p_transpose, LinIsing.UISDC.RealSpin.Spin.p_unitary, LinIsing.UISDC.RealSpin.Spin.pairFactor, LinIsing.UISDC.RealSpin.Spin.pairing, LinIsing.UISDC.RealSpin.Spin.parity_action, LinIsing.UISDC.RealSpin.Spin.periodic_character, LinIsing.UISDC.RealSpin.Spin.periodic_neg, LinIsing.UISDC.RealSpin.Spin.perm, LinIsing.UISDC.RealSpin.Spin.perm_comp, LinIsing.UISDC.RealSpin.Spin.perm_inv, LinIsing.UISDC.RealSpin.Spin.perm_mul, LinIsing.UISDC.RealSpin.Spin.perm_real, LinIsing.UISDC.RealSpin.Spin.perm_transpose, LinIsing.UISDC.RealSpin.Spin.phaseTerm, LinIsing.UISDC.RealSpin.Spin.phys_eigen, LinIsing.UISDC.RealSpin.Spin.physical, LinIsing.UISDC.RealSpin.Spin.physical_agrees, LinIsing.UISDC.RealSpin.Spin.physical_entry, LinIsing.UISDC.RealSpin.Spin.physical_parity, LinIsing.UISDC.RealSpin.Spin.plate, LinIsing.UISDC.RealSpin.Spin.plate_F, LinIsing.UISDC.RealSpin.Spin.plate_comm, LinIsing.UISDC.RealSpin.Spin.plate_cross, LinIsing.UISDC.RealSpin.Spin.plate_idem, LinIsing.UISDC.RealSpin.Spin.plate_opposite, LinIsing.UISDC.RealSpin.Spin.plate_pow, LinIsing.UISDC.RealSpin.Spin.plate_same, LinIsing.UISDC.RealSpin.Spin.plate_split, LinIsing.UISDC.RealSpin.Spin.positive_limit, LinIsing.UISDC.RealSpin.Spin.pow_action, LinIsing.UISDC.RealSpin.Spin.pow_subdominant, LinIsing.UISDC.RealSpin.Spin.pq_anticomm, LinIsing.UISDC.RealSpin.Spin.pq_skew, LinIsing.UISDC.RealSpin.Spin.projected_trace, LinIsing.UISDC.RealSpin.Spin.q, LinIsing.UISDC.RealSpin.Spin.q_adj, LinIsing.UISDC.RealSpin.Spin.q_atom, LinIsing.UISDC.RealSpin.Spin.q_lin, LinIsing.UISDC.RealSpin.Spin.q_p, LinIsing.UISDC.RealSpin.Spin.q_skew, LinIsing.UISDC.RealSpin.Spin.q_sq, LinIsing.UISDC.RealSpin.Spin.q_transpose, LinIsing.UISDC.RealSpin.Spin.realBoost, LinIsing.UISDC.RealSpin.Spin.realEntry, LinIsing.UISDC.RealSpin.Spin.rectangle_energy, LinIsing.UISDC.RealSpin.Spin.rectangle_pair, LinIsing.UISDC.RealSpin.Spin.rectangle_trace, LinIsing.UISDC.RealSpin.Spin.refWeight, LinIsing.UISDC.RealSpin.Spin.reference_overlap, LinIsing.UISDC.RealSpin.Spin.reversal, LinIsing.UISDC.RealSpin.Spin.rotP, LinIsing.UISDC.RealSpin.Spin.rotQ, LinIsing.UISDC.RealSpin.Spin.rotate_cases, LinIsing.UISDC.RealSpin.Spin.rowEnergy, LinIsing.UISDC.RealSpin.Spin.rows, LinIsing.UISDC.RealSpin.Spin.same, LinIsing.UISDC.RealSpin.Spin.scale, LinIsing.UISDC.RealSpin.Spin.scale_sq, LinIsing.UISDC.RealSpin.Spin.scale_star, LinIsing.UISDC.RealSpin.Spin.seam, LinIsing.UISDC.RealSpin.Spin.shell_action, LinIsing.UISDC.RealSpin.Spin.shell_normalization, LinIsing.UISDC.RealSpin.Spin.shell_vacuum, LinIsing.UISDC.RealSpin.Spin.shift, LinIsing.UISDC.RealSpin.Spin.shift_Xs, LinIsing.UISDC.RealSpin.Spin.shift_Z, LinIsing.UISDC.RealSpin.Spin.shift_cat, LinIsing.UISDC.RealSpin.Spin.shift_inv, LinIsing.UISDC.RealSpin.Spin.shift_iterate, LinIsing.UISDC.RealSpin.Spin.shift_p, LinIsing.UISDC.RealSpin.Spin.shift_parity, LinIsing.UISDC.RealSpin.Spin.shift_q, LinIsing.UISDC.RealSpin.Spin.shift_same, LinIsing.UISDC.RealSpin.Spin.side, LinIsing.UISDC.RealSpin.Spin.sideValue, LinIsing.UISDC.RealSpin.Spin.side_agrees', LinIsing.UISDC.RealSpin.Spin.side_eq, LinIsing.UISDC.RealSpin.Spin.side_parity, LinIsing.UISDC.RealSpin.Spin.spin, LinIsing.UISDC.RealSpin.Spin.spin_C, LinIsing.UISDC.RealSpin.Spin.spin_D, LinIsing.UISDC.RealSpin.Spin.spin_wave, LinIsing.UISDC.RealSpin.Spin.spin_weight, LinIsing.UISDC.RealSpin.Spin.spin_zero, LinIsing.UISDC.RealSpin.Spin.spins_card, LinIsing.UISDC.RealSpin.Spin.strict_ratio, LinIsing.UISDC.RealSpin.Spin.string_skew, LinIsing.UISDC.RealSpin.Spin.strings_under_shift, LinIsing.UISDC.RealSpin.Spin.sum_rows, LinIsing.UISDC.RealSpin.Spin.sweep, LinIsing.UISDC.RealSpin.Spin.sweep_across, LinIsing.UISDC.RealSpin.Spin.sweep_adj, LinIsing.UISDC.RealSpin.Spin.sweep_along, LinIsing.UISDC.RealSpin.Spin.sweep_comm, LinIsing.UISDC.RealSpin.Spin.sweep_inv, LinIsing.UISDC.RealSpin.Spin.sweep_local, LinIsing.UISDC.RealSpin.Spin.sweep_move, LinIsing.UISDC.RealSpin.Spin.sweep_square, LinIsing.UISDC.RealSpin.Spin.tends_trace, LinIsing.UISDC.RealSpin.Spin.through, LinIsing.UISDC.RealSpin.Spin.tracePair, LinIsing.UISDC.RealSpin.Spin.trace_pair_eq, LinIsing.UISDC.RealSpin.Spin.transfer, LinIsing.UISDC.RealSpin.Spin.transfer_adj, LinIsing.UISDC.RealSpin.Spin.transfer_inv, LinIsing.UISDC.RealSpin.Spin.transfer_inv', LinIsing.UISDC.RealSpin.Spin.transfer_parity, LinIsing.UISDC.RealSpin.Spin.transfer_reverse, LinIsing.UISDC.RealSpin.Spin.transfer_wave, LinIsing.UISDC.RealSpin.Spin.twisted, LinIsing.UISDC.RealSpin.Spin.twisted_action, LinIsing.UISDC.RealSpin.Spin.twisted_agrees, LinIsing.UISDC.RealSpin.Spin.twisted_p, LinIsing.UISDC.RealSpin.Spin.twisted_q, LinIsing.UISDC.RealSpin.Spin.twisted_wave, LinIsing.UISDC.RealSpin.Spin.uniform, LinIsing.UISDC.RealSpin.Spin.uniform_mode, LinIsing.UISDC.RealSpin.Spin.uniform_ne, LinIsing.UISDC.RealSpin.Spin.uniform_perm, LinIsing.UISDC.RealSpin.Spin.uniform_pq, LinIsing.UISDC.RealSpin.Spin.value, LinIsing.UISDC.RealSpin.Spin.value_cast, LinIsing.UISDC.RealSpin.Spin.vertical, LinIsing.UISDC.RealSpin.Spin.verticalSum, LinIsing.UISDC.RealSpin.Spin.vertical_agrees, LinIsing.UISDC.RealSpin.Spin.vertical_parity, LinIsing.UISDC.RealSpin.Spin.wave, LinIsing.UISDC.RealSpin.Spin.waveFun, LinIsing.UISDC.RealSpin.Spin.wave_adj, LinIsing.UISDC.RealSpin.Spin.wave_pair, LinIsing.UISDC.RealSpin.Spin.wave_smul, LinIsing.UISDC.RealSpin.Spin.wave_wave, LinIsing.UISDC.RealSpin.Spin.word_pp, LinIsing.UISDC.RealSpin.Spin.word_pq, LinIsing.UISDC.RealSpin.Two.Local, LinIsing.UISDC.RealSpin.Two.M, LinIsing.UISDC.RealSpin.Two.Obs, LinIsing.UISDC.RealSpin.Two.Outside, LinIsing.UISDC.RealSpin.Two.P, LinIsing.UISDC.RealSpin.Two.Positive, LinIsing.UISDC.RealSpin.Two.Positive.add, LinIsing.UISDC.RealSpin.Two.Positive.const, LinIsing.UISDC.RealSpin.Two.Positive.exp, LinIsing.UISDC.RealSpin.Two.Positive.mul, LinIsing.UISDC.RealSpin.Two.Positive.pow, LinIsing.UISDC.RealSpin.Two.Positive.prod, LinIsing.UISDC.RealSpin.Two.Positive.spin, LinIsing.UISDC.RealSpin.Two.Positive.sum, LinIsing.UISDC.RealSpin.Two.Row, LinIsing.UISDC.RealSpin.Two.X, LinIsing.UISDC.RealSpin.Two.Y, LinIsing.UISDC.RealSpin.Two.act_sum, LinIsing.UISDC.RealSpin.Two.alpha, LinIsing.UISDC.RealSpin.Two.alpha_gt, LinIsing.UISDC.RealSpin.Two.avg, LinIsing.UISDC.RealSpin.Two.avg_add', LinIsing.UISDC.RealSpin.Two.avg_const, LinIsing.UISDC.RealSpin.Two.avg_eq, LinIsing.UISDC.RealSpin.Two.avg_mono, LinIsing.UISDC.RealSpin.Two.avg_mono_sub, LinIsing.UISDC.RealSpin.Two.avg_pin_le, LinIsing.UISDC.RealSpin.Two.avg_scale, LinIsing.UISDC.RealSpin.Two.avg_sum, LinIsing.UISDC.RealSpin.Two.beta, LinIsing.UISDC.RealSpin.Two.beta_pos, LinIsing.UISDC.RealSpin.Two.covariance_nonneg, LinIsing.UISDC.RealSpin.Two.cut, LinIsing.UISDC.RealSpin.Two.cut_comparison, LinIsing.UISDC.RealSpin.Two.cut_den_pos, LinIsing.UISDC.RealSpin.Two.cut_equality, LinIsing.UISDC.RealSpin.Two.cut_exp, LinIsing.UISDC.RealSpin.Two.cut_numerator, LinIsing.UISDC.RealSpin.Two.gks_one, LinIsing.UISDC.RealSpin.Two.localX, LinIsing.UISDC.RealSpin.Two.localY, LinIsing.UISDC.RealSpin.Two.local_one, LinIsing.UISDC.RealSpin.Two.local_pos, LinIsing.UISDC.RealSpin.Two.neg_pair, LinIsing.UISDC.RealSpin.Two.new_weight, LinIsing.UISDC.RealSpin.Two.numerator, LinIsing.UISDC.RealSpin.Two.numerator_pin_pos, LinIsing.UISDC.RealSpin.Two.outside, LinIsing.UISDC.RealSpin.Two.pack, LinIsing.UISDC.RealSpin.Two.pair_gks, LinIsing.UISDC.RealSpin.Two.partition, LinIsing.UISDC.RealSpin.Two.partition_pos, LinIsing.UISDC.RealSpin.Two.paste, LinIsing.UISDC.RealSpin.Two.paste_comp, LinIsing.UISDC.RealSpin.Two.paste_inner, LinIsing.UISDC.RealSpin.Two.paste_outer, LinIsing.UISDC.RealSpin.Two.pin, LinIsing.UISDC.RealSpin.Two.pin_avg_pos, LinIsing.UISDC.RealSpin.Two.pin_empty, LinIsing.UISDC.RealSpin.Two.pin_eq, LinIsing.UISDC.RealSpin.Two.pin_fuse, LinIsing.UISDC.RealSpin.Two.pin_le, LinIsing.UISDC.RealSpin.Two.pin_lower, LinIsing.UISDC.RealSpin.Two.pin_mono, LinIsing.UISDC.RealSpin.Two.pin_nonneg, LinIsing.UISDC.RealSpin.Two.pin_paste, LinIsing.UISDC.RealSpin.Two.pin_positive, LinIsing.UISDC.RealSpin.Two.pinned_avg, LinIsing.UISDC.RealSpin.Two.pinned_inequality, LinIsing.UISDC.RealSpin.Two.pinned_sum, LinIsing.UISDC.RealSpin.Two.pressure, LinIsing.UISDC.RealSpin.Two.pressure_empty, LinIsing.UISDC.RealSpin.Two.pressure_lower, LinIsing.UISDC.RealSpin.Two.pressure_sandwich, LinIsing.UISDC.RealSpin.Two.pressure_tangent, LinIsing.UISDC.RealSpin.Two.pressure_upper, LinIsing.UISDC.RealSpin.Two.splitSpins, LinIsing.UISDC.RealSpin.Two.subsystem, LinIsing.UISDC.RealSpin.Two.sum_split, LinIsing.UISDC.RealSpin.Two.tilt_cut, LinIsing.UISDC.RealSpin.Two.tilt_empty, LinIsing.UISDC.RealSpin.Two.tilt_exp, LinIsing.UISDC.RealSpin.Two.tilt_mono, LinIsing.UISDC.RealSpin.Two.tilt_scale, LinIsing.UISDC.RealSpin.Two.tilt_sum, LinIsing.UISDC.RealSpin.Two.tilted, LinIsing.UISDC.RealSpin.Two.tilted_eq, LinIsing.UISDC.RealSpin.Two.tilted_nonneg, LinIsing.UISDC.RealSpin.Two.transfer_equality, LinIsing.UISDC.RealSpin.Two.transfer_limits, LinIsing.UISDC.RealSpin.Two.twin, LinIsing.UISDC.RealSpin.Two.twin_pin, LinIsing.UISDC.RealSpin.Two.unpinned, LinIsing.UISDC.RealSpin.Wick.Four, LinIsing.UISDC.RealSpin.Wick.Four.diag, LinIsing.UISDC.RealSpin.Wick.Four.flip, LinIsing.UISDC.RealSpin.Wick.Four.four, LinIsing.UISDC.RealSpin.Wick.Four.offdiag, LinIsing.UISDC.RealSpin.Wick.Modes, LinIsing.UISDC.RealSpin.Wick.Modes.cross, LinIsing.UISDC.RealSpin.Wick.Modes.left, LinIsing.UISDC.RealSpin.Wick.Modes.nilp, LinIsing.UISDC.RealSpin.Wick.Modes.right, LinIsing.UISDC.RealSpin.Wick.Modes.skew, LinIsing.UISDC.RealSpin.Wick.moment, LinIsing.UISDC.RealSpin.Wick.nextM, LinIsing.UISDC.RealSpin.Wick.nextW, LinIsing.UISDC.RealSpin.Wick.nextY, LinIsing.UISDC.RealSpin.Wick.next_cross, LinIsing.UISDC.RealSpin.Wick.next_form, LinIsing.UISDC.RealSpin.Wick.next_left, LinIsing.UISDC.RealSpin.Wick.next_modes, LinIsing.UISDC.RealSpin.Wick.next_one, LinIsing.UISDC.RealSpin.Wick.nextφ, LinIsing.UISDC.RealSpin.Wick.pairProd, LinIsing.UISDC.RealSpin.Wick.product_rule, LinIsing.UISDC.RealSpin.diagonal_phase, LinIsing.UISDC.RealSpin.field_of_scalar, LinIsing.UISDC.RealSpin.iso_boundary, LinIsing.UISDC.RealSpin.iso_ff, LinIsing.UISDC.RealSpin.isotropic_sites_and_response, LinIsing.UISDC.RealSpin.manuscript_isotropic, LinIsing.UISDC.RealSpin.physical_magnetic_response, LinIsing.UISDC.RealSpin.physical_seed, LinIsing.UISDC.RealSpin.physical_temperature_slice, LinIsing.UISDC.RealSpin.real_plane_expansion, LinIsing.UISDC.RealSpin.real_spin_identification, LinIsing.UISDC.RealSpin.scalar_axis_limit, LinIsing.UISDC.RealSpin.scalar_expansion, LinIsing.UISDC.RealSpin.scalar_ff, LinIsing.UISDC.RealSpin.short_of_scalar, LinIsing.UISDC.RealSpin.slice_of_scalar]
