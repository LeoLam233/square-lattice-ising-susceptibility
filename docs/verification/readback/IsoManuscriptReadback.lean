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
    for n in ordered do
      let some info := env.checked.get.find? n | throwError "Unknown compiled constant {n}"
      let some id := indices[n]? | throwError "Missing index for {n}"
      let origin := match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx.toNat]!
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
#paper_dependency_graph "ISO.graph.jsonl" [Complex.hasSum_deriv_of_summable_norm, Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le, Filter.EventuallyEq.deriv_eq, LinIsing.ISO.actual_constrained_damping_sum, LinIsing.ISO.actual_full_jet_uniform, LinIsing.ISO.actual_lower_poles_uniform, LinIsing.ISO.actual_particle_site_sum, LinIsing.ISO.actual_section_homotopy_tube, LinIsing.ISO.admitted_constrained_center, LinIsing.ISO.admitted_energy_interval, LinIsing.ISO.admitted_grid_has_least_order, LinIsing.ISO.admitted_grid_integral, LinIsing.ISO.admitted_near_energy, LinIsing.ISO.affine_graph_stokes, LinIsing.ISO.all_collision_annuli, LinIsing.ISO.all_section_angles_ae_off_walls, LinIsing.ISO.all_tail_site_jet_bounds, LinIsing.ISO.analytic_angular_integral, LinIsing.ISO.analytic_disk_submean, LinIsing.ISO.analytic_energy_derivative, LinIsing.ISO.analytic_exp_dslope, LinIsing.ISO.analytic_glue_real_axis, LinIsing.ISO.analytic_graph_cubature, LinIsing.ISO.analytic_product_chain_jet, LinIsing.ISO.analytic_weighted_compact_graph, LinIsing.ISO.angularDenominatorLine_analyticAt_zero, LinIsing.ISO.angularDenominatorLine_eq_exp, LinIsing.ISO.angularDenominatorLine_real_jet, LinIsing.ISO.angularEntry_area, LinIsing.ISO.angularGap_inverse_area, LinIsing.ISO.angularPartial_analytic, LinIsing.ISO.angularPartial_hasDerivAt, LinIsing.ISO.angularRowNorm_area, LinIsing.ISO.angular_integral_neg, LinIsing.ISO.angular_mass_pos, LinIsing.ISO.angular_row_log_mean, LinIsing.ISO.angular_taylor_coeffs, LinIsing.ISO.annulus_profile_le, LinIsing.ISO.below_critical_actual_jet_uniform, LinIsing.ISO.boundaryPhase_le_endpoint, LinIsing.ISO.boundary_coordinate_trace, LinIsing.ISO.boundary_for_real_continued_beta, LinIsing.ISO.boundary_reciprocal_roots, LinIsing.ISO.bounded_analytic_ray, LinIsing.ISO.bounded_section_tube, LinIsing.ISO.canceled_pair_analyticAt, LinIsing.ISO.canceled_pair_eq_H, LinIsing.ISO.carry_zero_to_collar, LinIsing.ISO.cauchy_det, LinIsing.ISO.cellGraph_eq_physical, LinIsing.ISO.centered_profile_sum, LinIsing.ISO.chain_coefficient_analytic, LinIsing.ISO.chain_coefficient_leading, LinIsing.ISO.chartB_analytic, LinIsing.ISO.chartD_analytic, LinIsing.ISO.chartNumerator_at_center, LinIsing.ISO.chartRoot_regular, LinIsing.ISO.chart_angle_difference, LinIsing.ISO.chart_pair_factor, LinIsing.ISO.chart_pole_uniform_majorant, LinIsing.ISO.chart_product_factor, LinIsing.ISO.chart_recovers_temperature, LinIsing.ISO.chebyshev_root_real_interval, LinIsing.ISO.clear_reciprocal_relation, LinIsing.ISO.cleared_jet_identity, LinIsing.ISO.cleared_jet_nonzero, LinIsing.ISO.closed_form_box_boundary, LinIsing.ISO.collisionCenters_mem, LinIsing.ISO.collisionCutoff_inside, LinIsing.ISO.collisionCutoff_smooth, LinIsing.ISO.collisionDenominator_axis_jet, LinIsing.ISO.collision_chart_mean, LinIsing.ISO.collision_graph_angular_jet, LinIsing.ISO.collision_joint_expansion, LinIsing.ISO.collision_mem_finite_energies, LinIsing.ISO.collision_order_one_impossible, LinIsing.ISO.collision_quadratic_constants_pos, LinIsing.ISO.collision_sector_bound, LinIsing.ISO.commonCenterPhase_formula, LinIsing.ISO.commonCenterPhase_ne_zero, LinIsing.ISO.compact_common_translation, LinIsing.ISO.compact_graph_nonvanishing, LinIsing.ISO.compact_graph_phase, LinIsing.ISO.compact_mixed_graph, LinIsing.ISO.compact_regular_bulk_tube, LinIsing.ISO.compact_site_first_bound, LinIsing.ISO.compact_slit_factors, LinIsing.ISO.compact_two_parameter_estimate, LinIsing.ISO.complete_chart_section, LinIsing.ISO.complete_critical_chart_divergence, LinIsing.ISO.complete_critical_particle_divergence, LinIsing.ISO.complete_subcritical_chart_bound, LinIsing.ISO.complete_subcritical_particle_bound, LinIsing.ISO.constant_graph_pole_iff, LinIsing.ISO.constrainedCenterFamily_compact, LinIsing.ISO.constrainedPoints_shift, LinIsing.ISO.constrained_center_strict, LinIsing.ISO.constrained_density_factor, LinIsing.ISO.constrained_graph_character, LinIsing.ISO.constrained_graph_imaginary_sum, LinIsing.ISO.constrained_pole_exclusion, LinIsing.ISO.constrained_real_pole_locus, LinIsing.ISO.continued_phase_endpoint, LinIsing.ISO.continued_phase_exterior, LinIsing.ISO.continued_phase_interior, LinIsing.ISO.continuous_zero_from_high_collisions, LinIsing.ISO.contourProfile_abs_le, LinIsing.ISO.contourProfile_circle_endpoints, LinIsing.ISO.contourProfile_inner, LinIsing.ISO.contourProfile_left_line, LinIsing.ISO.contourProfile_right, LinIsing.ISO.contourProfile_right_line, LinIsing.ISO.coordinate_on_region, LinIsing.ISO.cosineSite_eq_siteCoefficient, LinIsing.ISO.criticalAnnulus_diverges, LinIsing.ISO.criticalOrder_even, LinIsing.ISO.criticalOrder_exceeds, LinIsing.ISO.criticalOrder_le_iff, LinIsing.ISO.criticalOrder_odd, LinIsing.ISO.critical_profile_radial, LinIsing.ISO.cube_time_swap_integrable, LinIsing.ISO.cutoff_jet_split, LinIsing.ISO.deformedSpectral_im, LinIsing.ISO.dense_arbitrarily_high_first_order, LinIsing.ISO.derivativePhase_formula, LinIsing.ISO.derivativePhase_ne_zero, LinIsing.ISO.diagonal_is_collision, LinIsing.ISO.diskRoot_analytic_offSegment, LinIsing.ISO.diskRoot_spec, LinIsing.ISO.diskRoot_unique, LinIsing.ISO.disk_row_jensen, LinIsing.ISO.distinct_direction_exists, LinIsing.ISO.divergent_norm_add_bounded, LinIsing.ISO.dividedPair_at_center, LinIsing.ISO.doubleCircleCoefficient_swap, LinIsing.ISO.doubleCircle_eq_physical_site, LinIsing.ISO.doubleDensity_swap, LinIsing.ISO.endpoint_damping_dominates, LinIsing.ISO.endpoint_im_lower, LinIsing.ISO.endpoint_im_over_damping, LinIsing.ISO.endpoint_phase_inequality, LinIsing.ISO.endpoint_profile_product, LinIsing.ISO.energyPartial_analytic, LinIsing.ISO.energyQuotient_deriv, LinIsing.ISO.energy_derivative_nonzero, LinIsing.ISO.energy_im_sign, LinIsing.ISO.energy_mem_slit, LinIsing.ISO.energy_real_gt_two, LinIsing.ISO.energy_taylor_coeff, LinIsing.ISO.even_annulus_value, LinIsing.ISO.even_critical_radialExponent, LinIsing.ISO.eventual_chart_separation, LinIsing.ISO.every_angle_interval_hits, LinIsing.ISO.every_collision_center, LinIsing.ISO.exact_collision_homotopy_germ, LinIsing.ISO.exists_least_of_hit, LinIsing.ISO.exponential_real_initial, LinIsing.ISO.extended_tail_site_continuous, LinIsing.ISO.extension_neighborhood, LinIsing.ISO.exterior_beta_sheet_of_continuation, LinIsing.ISO.exterior_beta_unit_germ, LinIsing.ISO.exterior_phase_inequality, LinIsing.ISO.exterior_spectral_gt_one, LinIsing.ISO.finite_chart_piece_identity, LinIsing.ISO.finite_collision_angles, LinIsing.ISO.finite_head_formula, LinIsing.ISO.finite_minus_magnetization, LinIsing.ISO.finite_particle_cutoff_germ, LinIsing.ISO.finite_particle_ray_formula, LinIsing.ISO.finite_sum_norm_bounded, LinIsing.ISO.first_order_is_in_finite_head, LinIsing.ISO.first_separant_derivative, LinIsing.ISO.fixed_graph_pair_bound, LinIsing.ISO.fixed_phase_character, LinIsing.ISO.fixed_regular_constrained_graph, LinIsing.ISO.fixed_site_disk_from_gap, LinIsing.ISO.fullEnergy_analytic, LinIsing.ISO.full_energy_conj, LinIsing.ISO.full_energy_reflection, LinIsing.ISO.full_jet_at_one_head_index, LinIsing.ISO.gaussian_cube, LinIsing.ISO.gaussian_window, LinIsing.ISO.geometric_integral_compact, LinIsing.ISO.graphCubature_snoc, LinIsing.ISO.graphDerivativeMatrix_eq, LinIsing.ISO.graphEnergyAngle_continuousAt, LinIsing.ISO.graph_agrees_off_walls, LinIsing.ISO.graph_endpoint_inside, LinIsing.ISO.graph_factor_norm, LinIsing.ISO.graph_gaussian_integral, LinIsing.ISO.graph_jacobian, LinIsing.ISO.graph_pair_nonvanishing_near, LinIsing.ISO.graph_tube_transfer_bounds, LinIsing.ISO.grid_hits_avoiding_finite, LinIsing.ISO.grid_temperature_growth, LinIsing.ISO.head_index_of_order, LinIsing.ISO.highBeta_real_physical, LinIsing.ISO.high_beta_unit, LinIsing.ISO.high_near_origin_split, LinIsing.ISO.high_reduced_continuous_origin, LinIsing.ISO.high_root_factor_analytic, LinIsing.ISO.higher_orders_integrable_exponent, LinIsing.ISO.higher_particle_actual_jet_uniform, LinIsing.ISO.highest_energy_pole, LinIsing.ISO.highest_jet_argument, LinIsing.ISO.holomorphic_jet_of_real_axis, LinIsing.ISO.holomorphic_volume_closed, LinIsing.ISO.independent_critical_period_diverges, LinIsing.ISO.independent_polynomial_not_relation, LinIsing.ISO.independent_to_plane_integral, LinIsing.ISO.inner_physical_residue, LinIsing.ISO.inner_quadratic_factor, LinIsing.ISO.insidePhase_at_angle_deriv, LinIsing.ISO.insidePhase_boundary, LinIsing.ISO.insidePhase_eq_actual_upper, LinIsing.ISO.inside_damping_vertical_deriv, LinIsing.ISO.integral_interior_chebyshev_zero, LinIsing.ISO.interior_phase_inequality, LinIsing.ISO.interior_phase_linear_bound, LinIsing.ISO.inverse_energy_chart, LinIsing.ISO.iterated_deriv_normal_sum, LinIsing.ISO.iterated_weighted_graph_derivative, LinIsing.ISO.jetGrowth_congr_germs, LinIsing.ISO.jetGrowth_congr_path, LinIsing.ISO.jetGrowth_obstructs_extension, LinIsing.ISO.jet_arguments_analytic, LinIsing.ISO.jet_arguments_hasDeriv, LinIsing.ISO.jet_velocity_eval, LinIsing.ISO.least_order_at_least_two, LinIsing.ISO.least_order_unique, LinIsing.ISO.least_particle_bounds, LinIsing.ISO.least_relation_exists, LinIsing.ISO.least_relation_top_degree, LinIsing.ISO.least_resonance_all_annuli, LinIsing.ISO.least_separant_germ_nonzero, LinIsing.ISO.lift_jet_evaluation, LinIsing.ISO.liftedAngle_at_real, LinIsing.ISO.liftedAngle_first_jet, LinIsing.ISO.liftedAngle_second_jet, LinIsing.ISO.liftedBulkDensity_analytic, LinIsing.ISO.lifted_bulk_int_periods, LinIsing.ISO.local_center_angle_concavity, LinIsing.ISO.local_chart_window_analytic, LinIsing.ISO.local_energy_damping, LinIsing.ISO.local_vertical_cubic, LinIsing.ISO.log_norm_hasDerivAt, LinIsing.ISO.low_exp_analytic_outside, LinIsing.ISO.lower_poles_integrable_exponent, LinIsing.ISO.lower_polynomial_same_ray, LinIsing.ISO.minus_bond_reversed, LinIsing.ISO.minus_gibbs_flip, LinIsing.ISO.minus_spin_reversed, LinIsing.ISO.multiplier_unit, LinIsing.ISO.near_chart_quotient_analytic, LinIsing.ISO.no_grid_endpoint_any_order, LinIsing.ISO.nonempty_finite_sum_diverges, LinIsing.ISO.norm_diverges_of_rotated_real, LinIsing.ISO.normalization_inverse_at_zero, LinIsing.ISO.normalized_fourth_roots, LinIsing.ISO.normalized_no_germ_relation, LinIsing.ISO.normalized_reduced_formula, LinIsing.ISO.normalized_series_analytic_zero, LinIsing.ISO.normalized_statistical_identity, LinIsing.ISO.observable_multiplier_eq, LinIsing.ISO.odd_annulus_value, LinIsing.ISO.odd_critical_radialExponent, LinIsing.ISO.off_axes_energy_data, LinIsing.ISO.off_axes_ne_zero, LinIsing.ISO.off_axes_near_unit, LinIsing.ISO.onGrid_exp_iff, LinIsing.ISO.on_translated_piece, LinIsing.ISO.oneBody_at_interior_angle, LinIsing.ISO.oneBody_exp_neg, LinIsing.ISO.one_particle_exact, LinIsing.ISO.opposite_shared_faces_cancel, LinIsing.ISO.order_without_collision_extension, LinIsing.ISO.ordered_minus_connected_sum, LinIsing.ISO.ordered_physical_tail_sum, LinIsing.ISO.ordered_site_identity, LinIsing.ISO.originalGraphJacobian_ae_bound, LinIsing.ISO.originalGraphJacobian_measurable, LinIsing.ISO.original_coordinate_ray_limit, LinIsing.ISO.original_physical_coordinate, LinIsing.ISO.original_section_stokes, LinIsing.ISO.original_spatial_integrable, LinIsing.ISO.other_particle_bound, LinIsing.ISO.outer_pair_inner_circle, LinIsing.ISO.parityCharacter_value, LinIsing.ISO.particle_majorant_summable, LinIsing.ISO.particle_one_quotient, LinIsing.ISO.particle_reflection, LinIsing.ISO.partition_of_graph_integrals, LinIsing.ISO.periodic_graph_in_section, LinIsing.ISO.perturbed_site_weight, LinIsing.ISO.phaseCurvature_neg, LinIsing.ISO.phaseExponential_collision, LinIsing.ISO.phaseSlope_hasDerivAt, LinIsing.ISO.phase_damping_imaginary_formula, LinIsing.ISO.phase_graph_pointwise, LinIsing.ISO.phase_hasDerivAt, LinIsing.ISO.physicalDamping_continuousAt, LinIsing.ISO.physicalDamping_pos, LinIsing.ISO.physicalPlaneMeasure_haar, LinIsing.ISO.physical_angular_reciprocals, LinIsing.ISO.physical_beta_exponentials, LinIsing.ISO.physical_center_energyPartial, LinIsing.ISO.physical_center_phase, LinIsing.ISO.physical_chart_denominator_gap, LinIsing.ISO.physical_chart_density_germ, LinIsing.ISO.physical_collision_chart_jacobian, LinIsing.ISO.physical_complete_top_cutoff, LinIsing.ISO.physical_constrained_damping, LinIsing.ISO.physical_constrained_graph_factors, LinIsing.ISO.physical_constrained_graph_integral, LinIsing.ISO.physical_constrained_homotopy_analytic, LinIsing.ISO.physical_contour_gaps, LinIsing.ISO.physical_cosine_site_input, LinIsing.ISO.physical_cutoff_complement, LinIsing.ISO.physical_det_row_bound, LinIsing.ISO.physical_determinant_identity, LinIsing.ISO.physical_diskRoot_tendsto_endpoint, LinIsing.ISO.physical_domains, LinIsing.ISO.physical_double_residues, LinIsing.ISO.physical_energyPartial_ray_rate, LinIsing.ISO.physical_field_boundary, LinIsing.ISO.physical_field_dt, LinIsing.ISO.physical_field_identification, LinIsing.ISO.physical_first_resonance, LinIsing.ISO.physical_fixed_graph_germ, LinIsing.ISO.physical_fixed_graph_upper_tube, LinIsing.ISO.physical_fourier_site_input, LinIsing.ISO.physical_gamma_root, LinIsing.ISO.physical_graph_line_integral, LinIsing.ISO.physical_head_analytic, LinIsing.ISO.physical_head_tail_split, LinIsing.ISO.physical_highest_pole, LinIsing.ISO.physical_initial_section_ae, LinIsing.ISO.physical_jet_head_tail_split, LinIsing.ISO.physical_local_chart_jets, LinIsing.ISO.physical_main, LinIsing.ISO.physical_no_germ_relation, LinIsing.ISO.physical_observable_jet, LinIsing.ISO.physical_observable_resonance, LinIsing.ISO.physical_observable_traces, LinIsing.ISO.physical_order_site_absolute, LinIsing.ISO.physical_pair_bound, LinIsing.ISO.physical_pair_eq_H, LinIsing.ISO.physical_particle_conj, LinIsing.ISO.physical_particle_of_site_summable, LinIsing.ISO.physical_particle_slit_analytic, LinIsing.ISO.physical_phase_estimate, LinIsing.ISO.physical_phase_order_positive, LinIsing.ISO.physical_polar_formula, LinIsing.ISO.physical_polynomial_trace, LinIsing.ISO.physical_prefactor_unit, LinIsing.ISO.physical_prolongation_collar, LinIsing.ISO.physical_pullback_closed, LinIsing.ISO.physical_real_section_density, LinIsing.ISO.physical_reduced_analytic_off_zero, LinIsing.ISO.physical_reduced_boundary, LinIsing.ISO.physical_reduced_dt, LinIsing.ISO.physical_reduced_identification, LinIsing.ISO.physical_regular_energy_traces, LinIsing.ISO.physical_regular_graph_integral, LinIsing.ISO.physical_regular_section_tube, LinIsing.ISO.physical_root_joint_analytic, LinIsing.ISO.physical_separant, LinIsing.ISO.physical_series_dt, LinIsing.ISO.physical_series_germ, LinIsing.ISO.physical_signed_jet_norm, LinIsing.ISO.physical_site_analytic, LinIsing.ISO.physical_site_derivative_bound, LinIsing.ISO.physical_site_disk_bound, LinIsing.ISO.physical_site_disk_density, LinIsing.ISO.physical_site_disk_germs, LinIsing.ISO.physical_site_interchange, LinIsing.ISO.physical_site_max_bound, LinIsing.ISO.physical_site_real_interchange, LinIsing.ISO.physical_site_sum_first_coordinate, LinIsing.ISO.physical_site_sum_second_coordinate, LinIsing.ISO.physical_site_tail, LinIsing.ISO.physical_site_upperJet_continuous, LinIsing.ISO.physical_tail_same_ray, LinIsing.ISO.physical_top_annulus_diverges, LinIsing.ISO.physical_top_pole_limit, LinIsing.ISO.physical_top_pole_radial_rates, LinIsing.ISO.physical_top_pole_rates, LinIsing.ISO.physical_total_angle_integral, LinIsing.ISO.physical_transcendence_over_rational_functions, LinIsing.ISO.physical_unit_root_arg, LinIsing.ISO.physical_upper_graph_analytic, LinIsing.ISO.physical_vandermonde_on_plane, LinIsing.ISO.planeVandermonde_nonneg, LinIsing.ISO.planeVandermonde_smul, LinIsing.ISO.polar_vandermonde_integral, LinIsing.ISO.poleNumerator_analytic, LinIsing.ISO.poleNumerator_split, LinIsing.ISO.pole_in_double_disk_area, LinIsing.ISO.polynomial_curve_analytic, LinIsing.ISO.polynomial_curve_derivative, LinIsing.ISO.polynomial_evaluation_limit, LinIsing.ISO.polynomial_of_rational_germ, LinIsing.ISO.polynomial_ray_bound, LinIsing.ISO.positive_collision_section_germ, LinIsing.ISO.positive_degree_partial, LinIsing.ISO.positive_region_geometry, LinIsing.ISO.positive_section_graph_analytic, LinIsing.ISO.product_graph_stokes, LinIsing.ISO.profileHomotopy_axis_period, LinIsing.ISO.profileHomotopy_distance, LinIsing.ISO.profileHomotopy_fderiv, LinIsing.ISO.profileHomotopy_physical, LinIsing.ISO.profileHomotopy_smooth, LinIsing.ISO.profile_endpoint_rigid, LinIsing.ISO.profiles_agree_off_walls, LinIsing.ISO.rational_germ_iff_cleared, LinIsing.ISO.rational_germ_of_polynomial, LinIsing.ISO.rational_of_attached_evaluation, LinIsing.ISO.raw_pair_squared, LinIsing.ISO.raw_site_integral_eq, LinIsing.ISO.ray_bound_from_upper_extension, LinIsing.ISO.ray_denominator_ratio, LinIsing.ISO.ray_relative_error, LinIsing.ISO.ray_taylor_coeff, LinIsing.ISO.realTangentEquiv, LinIsing.ISO.real_circle_root, LinIsing.ISO.real_double_gap, LinIsing.ISO.real_double_radius, LinIsing.ISO.real_site_expansion_raw, LinIsing.ISO.realize_finite_jet, LinIsing.ISO.reciprocal_analytic, LinIsing.ISO.reciprocal_derivative, LinIsing.ISO.reciprocal_gap_in_disk, LinIsing.ISO.reciprocal_involutive, LinIsing.ISO.reciprocal_jet_evaluation, LinIsing.ISO.reciprocal_relation_nonzero, LinIsing.ISO.reflect_at_lower, LinIsing.ISO.reflect_at_upper, LinIsing.ISO.reflect_continuous_on_axis, LinIsing.ISO.reflected_constrained_density, LinIsing.ISO.regularChartRegion_excludes, LinIsing.ISO.regularCutoff_properties, LinIsing.ISO.regular_finite_head_disk, LinIsing.ISO.regular_partition_on_cube, LinIsing.ISO.relative_transfer_bound, LinIsing.ISO.remove_unused_last, LinIsing.ISO.repeated_separant_identity, LinIsing.ISO.residue_circleMean, LinIsing.ISO.resonant_upperRoot_power, LinIsing.ISO.rotated_top_integral, LinIsing.ISO.rotated_top_pole_lower, LinIsing.ISO.schwarz_reflect_zero_trace, LinIsing.ISO.second_derivative_phase, LinIsing.ISO.sectionBulk_axis_period, LinIsing.ISO.section_bulk_int_periods, LinIsing.ISO.selected_energy_analytic, LinIsing.ISO.selected_site_sum, LinIsing.ISO.separant_collar_analytic, LinIsing.ISO.series_transcendence_over_rational_functions, LinIsing.ISO.shared_face_tangent, LinIsing.ISO.sheetRoot_at_oscillator, LinIsing.ISO.shell_weight_summable, LinIsing.ISO.shifted_homotopy_volume, LinIsing.ISO.signed_approach, LinIsing.ISO.signed_resonance_growth, LinIsing.ISO.sine_half_difference, LinIsing.ISO.sinh_half_sum, LinIsing.ISO.siteBase_continuous, LinIsing.ISO.siteBase_continuous_slit, LinIsing.ISO.siteCoefficient_as_fourier, LinIsing.ISO.siteCoefficient_eq_marginal, LinIsing.ISO.siteLiftDensity_analytic, LinIsing.ISO.siteLiftDensity_periodic, LinIsing.ISO.siteOuterDensity_analytic, LinIsing.ISO.siteOuter_unit, LinIsing.ISO.site_cauchy_envelope, LinIsing.ISO.site_centers_full_slope, LinIsing.ISO.site_even_second, LinIsing.ISO.site_factor_Gaussian, LinIsing.ISO.site_fourierCoefficient, LinIsing.ISO.site_gaussian_with_origin, LinIsing.ISO.site_graph_physical, LinIsing.ISO.site_particle_majorant_summable, LinIsing.ISO.site_shell_card_succ, LinIsing.ISO.site_shell_radius_factor, LinIsing.ISO.small_bulk_density, LinIsing.ISO.small_full_energy_bound, LinIsing.ISO.small_oneBody, LinIsing.ISO.small_pairSquared, LinIsing.ISO.small_particle_bound, LinIsing.ISO.small_physical_root, LinIsing.ISO.smaller_orders_nonresonant, LinIsing.ISO.smoothContourProfile_uniform_deriv, LinIsing.ISO.smoothPeriodicProfile_deriv, LinIsing.ISO.smoothPeriodicProfile_error, LinIsing.ISO.smoothPeriodicProfile_smooth, LinIsing.ISO.smooth_jacobian_bound, LinIsing.ISO.smooth_periodic_graph_stokes, LinIsing.ISO.spectator_pair_analytic, LinIsing.ISO.split_independent_evaluation, LinIsing.ISO.stable_transfer_gap, LinIsing.ISO.subcritical_profile_integrable, LinIsing.ISO.tailEnergy_analytic, LinIsing.ISO.tail_lattice_majorant_summable, LinIsing.ISO.tangentPhaseSlope_deriv_zero, LinIsing.ISO.tangentPlane_finrank, LinIsing.ISO.tangent_norm_sq_le, LinIsing.ISO.taylor_mixed_uniform, LinIsing.ISO.temperature_chart_upper_limit, LinIsing.ISO.temperature_domain_open, LinIsing.ISO.tilted_offset_germ, LinIsing.ISO.tilted_ray_upper, LinIsing.ISO.torusMean_annular, LinIsing.ISO.torusMean_pi_shift, LinIsing.ISO.torusMean_snoc, LinIsing.ISO.torus_physical_residues, LinIsing.ISO.totalAngleMarginal_continuous, LinIsing.ISO.total_jet_derivative, LinIsing.ISO.trace_norm_annulus, LinIsing.ISO.trace_zero_on_selected_ray, LinIsing.ISO.transfer_log_energy_line, LinIsing.ISO.translated_pairs_analytic, LinIsing.ISO.true_grid_in_unit_neighborhood, LinIsing.ISO.twice_pairCount_add, LinIsing.ISO.two_sided_geometric, LinIsing.ISO.uniform_cutoff_integral_bound, LinIsing.ISO.uniform_graph_velocity, LinIsing.ISO.unit_pullback_growth, LinIsing.ISO.unit_trace_chebyshev, LinIsing.ISO.unrestricted_collar_trace, LinIsing.ISO.upperJet_from_germ, LinIsing.ISO.upperJet_site_value, LinIsing.ISO.upperRoot_at_angle_exp, LinIsing.ISO.upperRoot_eq_diskRoot_near_angle, LinIsing.ISO.upperRoot_hasDerivAt_angle, LinIsing.ISO.upper_axis_identity, LinIsing.ISO.upper_disk_identification, LinIsing.ISO.upper_disk_siteJets, LinIsing.ISO.upper_local_equality, LinIsing.ISO.upper_quadratic_coercive, LinIsing.ISO.upper_temperature_chart_germ, LinIsing.ISO.vandermonde_upper, LinIsing.ISO.vertical_imaginary_cubic, LinIsing.ISO.volume_approximation_ae_eventually, LinIsing.ISO.wrapped_collision_implies_independent_constant, LinIsing.ISO.wrapped_constrained_mem, LinIsing.ISO.zero_collar_returns, LinIsing.ISO.zero_field_pair_pure_phases, LinIsing.ISO.zero_magnetization_square_limit, LinIsing.ISO.zero_upper_interval_returns, LinIsing.ManuscriptCauchy.kernel_cauchy, LinIsing.ManuscriptCauchy.two_alternants, LinIsing.ManuscriptCauchy.two_family_cauchy, LinIsing.ManuscriptContours.annular_angle_integral, LinIsing.ManuscriptContours.annular_circle_average, LinIsing.ManuscriptHadamard.row_hadamard, LinIsing.UISDC.CircleLogs.analytic_log_submean, LinIsing.UISDC.EnergyField.genuine_local_slope, LinIsing.UISDC.EnergyField.negative_local_upper, LinIsing.UISDC.EnergyField.physical_box_covariance, LinIsing.UISDC.EnergyField.plus_uniform_secant, LinIsing.UISDC.EnergyField.reflected_plus_order, LinIsing.UISDC.EnergyField.signed_box_limit, LinIsing.UISDC.EnergyField.two_sided_from_flip, LinIsing.UISDC.EqualRatio.diagonal_published_site, LinIsing.UISDC.IsotropicResponse.energy_response, LinIsing.UISDC.IsotropicResponse.fixed_field_slope, LinIsing.UISDC.IsotropicResponse.isotropic_plane_series, LinIsing.UISDC.IsotropicResponse.manuscript_from_sources, LinIsing.UISDC.IsotropicResponse.physical_identifications, LinIsing.UISDC.IsotropicResponse.site_expansion, LinIsing.UISDC.RealPlane.unordered_plane_series]
