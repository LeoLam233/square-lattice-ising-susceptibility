import BoundaryJetsManuscript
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
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_analytic"
#check @BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_analytic
#print axioms BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_zero"
#check @BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_zero
#print axioms BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.collision_angular_stieltjes_reduction"
#check @BoundaryJets.Appendix.collision_angular_stieltjes_reduction
#print axioms BoundaryJets.Appendix.collision_angular_stieltjes_reduction
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.collision_angular_stieltjes_reduction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.full_angular_square_profile"
#check @BoundaryJets.Appendix.full_angular_square_profile
#print axioms BoundaryJets.Appendix.full_angular_square_profile
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.full_angular_square_profile"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.gaussian_period_arbitrary_retention"
#check @BoundaryJets.Appendix.gaussian_period_arbitrary_retention
#print axioms BoundaryJets.Appendix.gaussian_period_arbitrary_retention
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.gaussian_period_arbitrary_retention"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.local_collision_half_decomposition"
#check @BoundaryJets.Appendix.local_collision_half_decomposition
#print axioms BoundaryJets.Appendix.local_collision_half_decomposition
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.local_collision_half_decomposition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.local_collision_integer_decomposition"
#check @BoundaryJets.Appendix.local_collision_integer_decomposition
#print axioms BoundaryJets.Appendix.local_collision_integer_decomposition
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.local_collision_integer_decomposition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.local_collision_stieltjes"
#check @BoundaryJets.Appendix.local_collision_stieltjes
#print axioms BoundaryJets.Appendix.local_collision_stieltjes
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.local_collision_stieltjes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.local_period"
#check @BoundaryJets.Appendix.local_period
#print axioms BoundaryJets.Appendix.local_period
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.local_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Appendix.ordinary_partial_gaussian_integral"
#check @BoundaryJets.Appendix.ordinary_partial_gaussian_integral
#print axioms BoundaryJets.Appendix.ordinary_partial_gaussian_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Appendix.ordinary_partial_gaussian_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Differential.exists_analytic_implicit_branch"
#check @BoundaryJets.Differential.exists_analytic_implicit_branch
#print axioms BoundaryJets.Differential.exists_analytic_implicit_branch
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Differential.exists_analytic_implicit_branch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.NegativeEdge.entropyPart_step_sharp"
#check @BoundaryJets.NegativeEdge.entropyPart_step_sharp
#print axioms BoundaryJets.NegativeEdge.entropyPart_step_sharp
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.NegativeEdge.entropyPart_step_sharp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds"
#check @BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds
#print axioms BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.NegativeEdge.manuscript_nearest_saddle_orders"
#check @BoundaryJets.NegativeEdge.manuscript_nearest_saddle_orders
#print axioms BoundaryJets.NegativeEdge.manuscript_nearest_saddle_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.NegativeEdge.manuscript_nearest_saddle_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.NegativeEdge.physical_model_midpoint_bounded"
#check @BoundaryJets.NegativeEdge.physical_model_midpoint_bounded
#print axioms BoundaryJets.NegativeEdge.physical_model_midpoint_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.NegativeEdge.physical_model_midpoint_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Physical.finite_ising_covariance_antitone"
#check @BoundaryJets.Physical.finite_ising_covariance_antitone
#print axioms BoundaryJets.Physical.finite_ising_covariance_antitone
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Physical.finite_ising_covariance_antitone"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Physical.finite_ising_covariance_derivative"
#check @BoundaryJets.Physical.finite_ising_covariance_derivative
#print axioms BoundaryJets.Physical.finite_ising_covariance_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Physical.finite_ising_covariance_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Physical.finite_ising_uniform_concave"
#check @BoundaryJets.Physical.finite_ising_uniform_concave
#print axioms BoundaryJets.Physical.finite_ising_uniform_concave
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Physical.finite_ising_uniform_concave"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Physical.finite_ising_uniform_response"
#check @BoundaryJets.Physical.finite_ising_uniform_response
#print axioms BoundaryJets.Physical.finite_ising_uniform_response
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Physical.finite_ising_uniform_response"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Physical.finite_ising_uniform_secant_bound"
#check @BoundaryJets.Physical.finite_ising_uniform_secant_bound
#print axioms BoundaryJets.Physical.finite_ising_uniform_secant_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Physical.finite_ising_uniform_secant_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.boundaryJet_log_modulus"
#check @BoundaryJets.Tails.TransferCollarInput.boundaryJet_log_modulus
#print axioms BoundaryJets.Tails.TransferCollarInput.boundaryJet_log_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.boundaryJet_log_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.boundaryJet_sqrt_modulus"
#check @BoundaryJets.Tails.TransferCollarInput.boundaryJet_sqrt_modulus
#print axioms BoundaryJets.Tails.TransferCollarInput.boundaryJet_sqrt_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.boundaryJet_sqrt_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.continuous_closed_collar_jet"
#check @BoundaryJets.Tails.TransferCollarInput.continuous_closed_collar_jet
#print axioms BoundaryJets.Tails.TransferCollarInput.continuous_closed_collar_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.continuous_closed_collar_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.exists_uniform_jet_majorant"
#check @BoundaryJets.Tails.TransferCollarInput.exists_uniform_jet_majorant
#print axioms BoundaryJets.Tails.TransferCollarInput.exists_uniform_jet_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.exists_uniform_jet_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.fullSum_analytic"
#check @BoundaryJets.Tails.TransferCollarInput.fullSum_analytic
#print axioms BoundaryJets.Tails.TransferCollarInput.fullSum_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.fullSum_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferCollarInput.lower_boundaryJet_lipschitz"
#check @BoundaryJets.Tails.TransferCollarInput.lower_boundaryJet_lipschitz
#print axioms BoundaryJets.Tails.TransferCollarInput.lower_boundaryJet_lipschitz
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferCollarInput.lower_boundaryJet_lipschitz"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferDiskInput.coefficient_jet_explicit"
#check @BoundaryJets.Tails.TransferDiskInput.coefficient_jet_explicit
#print axioms BoundaryJets.Tails.TransferDiskInput.coefficient_jet_explicit
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferDiskInput.coefficient_jet_explicit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.TransferDiskInput.coefficient_norm_local"
#check @BoundaryJets.Tails.TransferDiskInput.coefficient_norm_local
#print axioms BoundaryJets.Tails.TransferDiskInput.coefficient_norm_local
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.TransferDiskInput.coefficient_norm_local"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk"
#check @BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk
#print axioms BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.liftedDensity_integral"
#check @BoundaryJets.Tails.liftedDensity_integral
#print axioms BoundaryJets.Tails.liftedDensity_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.liftedDensity_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.quantitative_transfer_rate"
#check @BoundaryJets.Tails.quantitative_transfer_rate
#print axioms BoundaryJets.Tails.quantitative_transfer_rate
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.quantitative_transfer_rate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.torus_gaussian_all_lifts"
#check @BoundaryJets.Tails.torus_gaussian_all_lifts
#print axioms BoundaryJets.Tails.torus_gaussian_all_lifts
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.torus_gaussian_all_lifts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.transfer_double_log_modulus"
#check @BoundaryJets.Tails.transfer_double_log_modulus
#print axioms BoundaryJets.Tails.transfer_double_log_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.transfer_double_log_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.transfer_double_sqrt_modulus"
#check @BoundaryJets.Tails.transfer_double_sqrt_modulus
#print axioms BoundaryJets.Tails.transfer_double_sqrt_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.transfer_double_sqrt_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|BoundaryJets.Tails.transfer_pseries_summable"
#check @BoundaryJets.Tails.transfer_pseries_summable
#print axioms BoundaryJets.Tails.transfer_pseries_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|BoundaryJets.Tails.transfer_pseries_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsPreconnected.subset_connectedComponentIn"
#check @IsPreconnected.subset_connectedComponentIn
#print axioms IsPreconnected.subset_connectedComponentIn
run_cmd Lean.logInfo "PAPER_ITEM_END|IsPreconnected.subset_connectedComponentIn"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.affineCoordinates_total"
#check @IsingManuscript.UISDC.Shape.affineCoordinates_total
#print axioms IsingManuscript.UISDC.Shape.affineCoordinates_total
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.affineCoordinates_total"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.mixedPair_identity"
#check @IsingManuscript.UISDC.Shape.mixedPair_identity
#print axioms IsingManuscript.UISDC.Shape.mixedPair_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.mixedPair_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.pair_squareDifferences"
#check @IsingManuscript.UISDC.Shape.pair_squareDifferences
#print axioms IsingManuscript.UISDC.Shape.pair_squareDifferences
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.pair_squareDifferences"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.quadratic_translate"
#check @IsingManuscript.UISDC.Shape.quadratic_translate
#print axioms IsingManuscript.UISDC.Shape.quadratic_translate
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.quadratic_translate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.quadratic_translate_centered"
#check @IsingManuscript.UISDC.Shape.quadratic_translate_centered
#print axioms IsingManuscript.UISDC.Shape.quadratic_translate_centered
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.quadratic_translate_centered"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.quarticFlux"
#check @IsingManuscript.UISDC.Shape.quarticFlux
#print axioms IsingManuscript.UISDC.Shape.quarticFlux
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.quarticFlux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.sum_append_last"
#check @IsingManuscript.UISDC.Shape.sum_append_last
#print axioms IsingManuscript.UISDC.Shape.sum_append_last
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.sum_append_last"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.Shape.vandermondeSq_translate"
#check @IsingManuscript.UISDC.Shape.vandermondeSq_translate
#print axioms IsingManuscript.UISDC.Shape.vandermondeSq_translate
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.Shape.vandermondeSq_translate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.adjacent_resonant_index_step"
#check @IsingManuscript.UISDC.adjacent_resonant_index_step
#print axioms IsingManuscript.UISDC.adjacent_resonant_index_step
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.adjacent_resonant_index_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.fullBlock_shapeExponent"
#check @IsingManuscript.UISDC.fullBlock_shapeExponent
#print axioms IsingManuscript.UISDC.fullBlock_shapeExponent
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.fullBlock_shapeExponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.highestTailDerivative_spec"
#check @IsingManuscript.UISDC.highestTailDerivative_spec
#print axioms IsingManuscript.UISDC.highestTailDerivative_spec
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.highestTailDerivative_spec"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.localPeriod_singular_order_gap"
#check @IsingManuscript.UISDC.localPeriod_singular_order_gap
#print axioms IsingManuscript.UISDC.localPeriod_singular_order_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.localPeriod_singular_order_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.odd_resonant_indices"
#check @IsingManuscript.UISDC.odd_resonant_indices
#print axioms IsingManuscript.UISDC.odd_resonant_indices
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.odd_resonant_indices"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.radialOrder_admissible_in_higher_tail"
#check @IsingManuscript.UISDC.radialOrder_admissible_in_higher_tail
#print axioms IsingManuscript.UISDC.radialOrder_admissible_in_higher_tail
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.radialOrder_admissible_in_higher_tail"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.radialOrder_eq_highestTail_add"
#check @IsingManuscript.UISDC.radialOrder_eq_highestTail_add
#print axioms IsingManuscript.UISDC.radialOrder_eq_highestTail_add
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.radialOrder_eq_highestTail_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.shapeExponent_retained_monotone"
#check @IsingManuscript.UISDC.shapeExponent_retained_monotone
#print axioms IsingManuscript.UISDC.shapeExponent_retained_monotone
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.shapeExponent_retained_monotone"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|IsingManuscript.UISDC.sharpTail_exponent_gap"
#check @IsingManuscript.UISDC.sharpTail_exponent_gap
#print axioms IsingManuscript.UISDC.sharpTail_exponent_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|IsingManuscript.UISDC.sharpTail_exponent_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.actual_particle_site_sum"
#check @LinIsing.ISO.actual_particle_site_sum
#print axioms LinIsing.ISO.actual_particle_site_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.actual_particle_site_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.analytic_product_chain_jet"
#check @LinIsing.ISO.analytic_product_chain_jet
#print axioms LinIsing.ISO.analytic_product_chain_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.analytic_product_chain_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.angular_taylor_coeffs"
#check @LinIsing.ISO.angular_taylor_coeffs
#print axioms LinIsing.ISO.angular_taylor_coeffs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.angular_taylor_coeffs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.diskRoot_spec"
#check @LinIsing.ISO.diskRoot_spec
#print axioms LinIsing.ISO.diskRoot_spec
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.diskRoot_spec"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.endpoint_phase_inequality"
#check @LinIsing.ISO.endpoint_phase_inequality
#print axioms LinIsing.ISO.endpoint_phase_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.endpoint_phase_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.iterated_conjugated"
#check @LinIsing.ISO.iterated_conjugated
#print axioms LinIsing.ISO.iterated_conjugated
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.iterated_conjugated"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_relation_exists"
#check @LinIsing.ISO.least_relation_exists
#print axioms LinIsing.ISO.least_relation_exists
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_relation_exists"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.least_separant_germ_nonzero"
#check @LinIsing.ISO.least_separant_germ_nonzero
#print axioms LinIsing.ISO.least_separant_germ_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.least_separant_germ_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.order_without_collision_extension"
#check @LinIsing.ISO.order_without_collision_extension
#print axioms LinIsing.ISO.order_without_collision_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.order_without_collision_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.particle_reflection"
#check @LinIsing.ISO.particle_reflection
#print axioms LinIsing.ISO.particle_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.particle_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.phase_graph_pointwise"
#check @LinIsing.ISO.phase_graph_pointwise
#print axioms LinIsing.ISO.phase_graph_pointwise
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.phase_graph_pointwise"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_contour_gaps"
#check @LinIsing.ISO.physical_contour_gaps
#print axioms LinIsing.ISO.physical_contour_gaps
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_contour_gaps"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_phase_estimate"
#check @LinIsing.ISO.physical_phase_estimate
#print axioms LinIsing.ISO.physical_phase_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_phase_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.physical_site_disk_germs"
#check @LinIsing.ISO.physical_site_disk_germs
#print axioms LinIsing.ISO.physical_site_disk_germs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.physical_site_disk_germs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rational_germ_iff_cleared"
#check @LinIsing.ISO.rational_germ_iff_cleared
#print axioms LinIsing.ISO.rational_germ_iff_cleared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rational_germ_iff_cleared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.rational_germ_of_polynomial"
#check @LinIsing.ISO.rational_germ_of_polynomial
#print axioms LinIsing.ISO.rational_germ_of_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.rational_germ_of_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.schwarz_reflect_zero_trace"
#check @LinIsing.ISO.schwarz_reflect_zero_trace
#print axioms LinIsing.ISO.schwarz_reflect_zero_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.schwarz_reflect_zero_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.small_particle_bound"
#check @LinIsing.ISO.small_particle_bound
#print axioms LinIsing.ISO.small_particle_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.small_particle_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.stable_transfer_gap"
#check @LinIsing.ISO.stable_transfer_gap
#print axioms LinIsing.ISO.stable_transfer_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.stable_transfer_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torusMean_annular"
#check @LinIsing.ISO.torusMean_annular
#print axioms LinIsing.ISO.torusMean_annular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torusMean_annular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.torus_physical_residues"
#check @LinIsing.ISO.torus_physical_residues
#print axioms LinIsing.ISO.torus_physical_residues
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.torus_physical_residues"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ISO.twice_pairCount_add"
#check @LinIsing.ISO.twice_pairCount_add
#print axioms LinIsing.ISO.twice_pairCount_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ISO.twice_pairCount_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.cleared_formula"
#check @LinIsing.ManuscriptCauchy.cleared_formula
#print axioms LinIsing.ManuscriptCauchy.cleared_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.cleared_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.column_degree"
#check @LinIsing.ManuscriptCauchy.column_degree
#print axioms LinIsing.ManuscriptCauchy.column_degree
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.column_degree"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.evaluation_matrix"
#check @LinIsing.ManuscriptCauchy.evaluation_matrix
#print axioms LinIsing.ManuscriptCauchy.evaluation_matrix
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.evaluation_matrix"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.kernel_cauchy"
#check @LinIsing.ManuscriptCauchy.kernel_cauchy
#print axioms LinIsing.ManuscriptCauchy.kernel_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.kernel_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.reciprocal_step"
#check @LinIsing.ManuscriptCauchy.reciprocal_step
#print axioms LinIsing.ManuscriptCauchy.reciprocal_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.reciprocal_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.two_alternants"
#check @LinIsing.ManuscriptCauchy.two_alternants
#print axioms LinIsing.ManuscriptCauchy.two_alternants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.two_alternants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptCauchy.two_family_cauchy"
#check @LinIsing.ManuscriptCauchy.two_family_cauchy
#print axioms LinIsing.ManuscriptCauchy.two_family_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptCauchy.two_family_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.all_coordinate_change"
#check @LinIsing.ManuscriptContours.all_coordinate_change
#print axioms LinIsing.ManuscriptContours.all_coordinate_change
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.all_coordinate_change"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.angleBox_independent"
#check @LinIsing.ManuscriptContours.angleBox_independent
#print axioms LinIsing.ManuscriptContours.angleBox_independent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.angleBox_independent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.annular_angle_integral"
#check @LinIsing.ManuscriptContours.annular_angle_integral
#print axioms LinIsing.ManuscriptContours.annular_angle_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.annular_angle_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.annular_circle_average"
#check @LinIsing.ManuscriptContours.annular_circle_average
#print axioms LinIsing.ManuscriptContours.annular_circle_average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.annular_circle_average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptContours.coordinate_change"
#check @LinIsing.ManuscriptContours.coordinate_change
#print axioms LinIsing.ManuscriptContours.coordinate_change
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptContours.coordinate_change"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptHadamard.row_bound_by_entry"
#check @LinIsing.ManuscriptHadamard.row_bound_by_entry
#print axioms LinIsing.ManuscriptHadamard.row_bound_by_entry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptHadamard.row_bound_by_entry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.ManuscriptHadamard.row_hadamard"
#check @LinIsing.ManuscriptHadamard.row_hadamard
#print axioms LinIsing.ManuscriptHadamard.row_hadamard
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.ManuscriptHadamard.row_hadamard"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.AnalyticDivision.divide_coordinate"
#check @LinIsing.UISDC.AnalyticDivision.divide_coordinate
#print axioms LinIsing.UISDC.AnalyticDivision.divide_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.AnalyticDivision.divide_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.AnalyticDivision.factor_along_root"
#check @LinIsing.UISDC.AnalyticDivision.factor_along_root
#print axioms LinIsing.UISDC.AnalyticDivision.factor_along_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.AnalyticDivision.factor_along_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Angular.pair_eq_sinh"
#check @LinIsing.UISDC.Angular.pair_eq_sinh
#print axioms LinIsing.UISDC.Angular.pair_eq_sinh
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Angular.pair_eq_sinh"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Angular.root_of_decaying"
#check @LinIsing.UISDC.Angular.root_of_decaying
#print axioms LinIsing.UISDC.Angular.root_of_decaying
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Angular.root_of_decaying"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Beta.radial_integral_positive"
#check @LinIsing.UISDC.Beta.radial_integral_positive
#print axioms LinIsing.UISDC.Beta.radial_integral_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Beta.radial_integral_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Beta.slitIntegral_analytic"
#check @LinIsing.UISDC.Beta.slitIntegral_analytic
#print axioms LinIsing.UISDC.Beta.slitIntegral_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Beta.slitIntegral_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Beta.slitIntegral_differentiableAt"
#check @LinIsing.UISDC.Beta.slitIntegral_differentiableAt
#print axioms LinIsing.UISDC.Beta.slitIntegral_differentiableAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Beta.slitIntegral_differentiableAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Beta.slitIntegral_formula"
#check @LinIsing.UISDC.Beta.slitIntegral_formula
#print axioms LinIsing.UISDC.Beta.slitIntegral_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Beta.slitIntegral_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Beta.slit_compact_denominator"
#check @LinIsing.UISDC.Beta.slit_compact_denominator
#print axioms LinIsing.UISDC.Beta.slit_compact_denominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Beta.slit_compact_denominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.high_axis_zeros"
#check @LinIsing.UISDC.Branches.high_axis_zeros
#print axioms LinIsing.UISDC.Branches.high_axis_zeros
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.high_axis_zeros"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.low_axis_nonzero"
#check @LinIsing.UISDC.Branches.low_axis_nonzero
#print axioms LinIsing.UISDC.Branches.low_axis_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.low_axis_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.positive_restriction"
#check @LinIsing.UISDC.Branches.positive_restriction
#print axioms LinIsing.UISDC.Branches.positive_restriction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.positive_restriction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.prefix_analytic"
#check @LinIsing.UISDC.Branches.prefix_analytic
#print axioms LinIsing.UISDC.Branches.prefix_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.prefix_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.prefix_fourth_power"
#check @LinIsing.UISDC.Branches.prefix_fourth_power
#print axioms LinIsing.UISDC.Branches.prefix_fourth_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.prefix_fourth_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Branches.radicand_in_right_halfplane"
#check @LinIsing.UISDC.Branches.radicand_in_right_halfplane
#print axioms LinIsing.UISDC.Branches.radicand_in_right_halfplane
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Branches.radicand_in_right_halfplane"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.analytic_log_submean"
#check @LinIsing.UISDC.CircleLogs.analytic_log_submean
#print axioms LinIsing.UISDC.CircleLogs.analytic_log_submean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.analytic_log_submean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.deleted_numerator_lower"
#check @LinIsing.UISDC.CircleLogs.deleted_numerator_lower
#print axioms LinIsing.UISDC.CircleLogs.deleted_numerator_lower
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.deleted_numerator_lower"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.denominator_mean"
#check @LinIsing.UISDC.CircleLogs.denominator_mean
#print axioms LinIsing.UISDC.CircleLogs.denominator_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.denominator_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.numerator_mean"
#check @LinIsing.UISDC.CircleLogs.numerator_mean
#print axioms LinIsing.UISDC.CircleLogs.numerator_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.numerator_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.CircleLogs.restore_numerators"
#check @LinIsing.UISDC.CircleLogs.restore_numerators
#print axioms LinIsing.UISDC.CircleLogs.restore_numerators
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.CircleLogs.restore_numerators"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.absorb_row_gaussian"
#check @LinIsing.UISDC.Cluster.absorb_row_gaussian
#print axioms LinIsing.UISDC.Cluster.absorb_row_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.absorb_row_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.angular_row_absorption"
#check @LinIsing.UISDC.Cluster.angular_row_absorption
#print axioms LinIsing.UISDC.Cluster.angular_row_absorption
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.angular_row_absorption"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.cluster_decay"
#check @LinIsing.UISDC.Cluster.cluster_decay
#print axioms LinIsing.UISDC.Cluster.cluster_decay
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.cluster_decay"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.complete_all_hadamard"
#check @LinIsing.UISDC.Cluster.complete_all_hadamard
#print axioms LinIsing.UISDC.Cluster.complete_all_hadamard
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.complete_all_hadamard"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.complete_gaussian"
#check @LinIsing.UISDC.Cluster.complete_gaussian
#print axioms LinIsing.UISDC.Cluster.complete_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.complete_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.deleted_root_gaussian"
#check @LinIsing.UISDC.Cluster.deleted_root_gaussian
#print axioms LinIsing.UISDC.Cluster.deleted_root_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.deleted_root_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.deletion_on_polydisk"
#check @LinIsing.UISDC.Cluster.deletion_on_polydisk
#print axioms LinIsing.UISDC.Cluster.deletion_on_polydisk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.deletion_on_polydisk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.divided_block_identity"
#check @LinIsing.UISDC.Cluster.divided_block_identity
#print axioms LinIsing.UISDC.Cluster.divided_block_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.divided_block_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.divided_block_quotient"
#check @LinIsing.UISDC.Cluster.divided_block_quotient
#print axioms LinIsing.UISDC.Cluster.divided_block_quotient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.divided_block_quotient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.manuscript_pair_estimate"
#check @LinIsing.UISDC.Cluster.manuscript_pair_estimate
#print axioms LinIsing.UISDC.Cluster.manuscript_pair_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.manuscript_pair_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.norm_complete_det"
#check @LinIsing.UISDC.Cluster.norm_complete_det
#print axioms LinIsing.UISDC.Cluster.norm_complete_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.norm_complete_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.ordinary_complete_gaussian"
#check @LinIsing.UISDC.Cluster.ordinary_complete_gaussian
#print axioms LinIsing.UISDC.Cluster.ordinary_complete_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.ordinary_complete_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.ordinary_is_pair_limit"
#check @LinIsing.UISDC.Cluster.ordinary_is_pair_limit
#print axioms LinIsing.UISDC.Cluster.ordinary_is_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.ordinary_is_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.ordinary_pair_square"
#check @LinIsing.UISDC.Cluster.ordinary_pair_square
#print axioms LinIsing.UISDC.Cluster.ordinary_pair_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.ordinary_pair_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.pair_limit_allowed"
#check @LinIsing.UISDC.Cluster.pair_limit_allowed
#print axioms LinIsing.UISDC.Cluster.pair_limit_allowed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.pair_limit_allowed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.physical_pair_estimate"
#check @LinIsing.UISDC.Cluster.physical_pair_estimate
#print axioms LinIsing.UISDC.Cluster.physical_pair_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.physical_pair_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.root_gaussian"
#check @LinIsing.UISDC.Cluster.root_gaussian
#print axioms LinIsing.UISDC.Cluster.root_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.root_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.subarray_allowed"
#check @LinIsing.UISDC.Cluster.subarray_allowed
#print axioms LinIsing.UISDC.Cluster.subarray_allowed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.subarray_allowed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Cluster.unordered_block"
#check @LinIsing.UISDC.Cluster.unordered_block
#print axioms LinIsing.UISDC.Cluster.unordered_block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Cluster.unordered_block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Collar.exceptional_grid_value"
#check @LinIsing.UISDC.Collar.exceptional_grid_value
#print axioms LinIsing.UISDC.Collar.exceptional_grid_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Collar.exceptional_grid_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Collar.excluded_head_finite"
#check @LinIsing.UISDC.Collar.excluded_head_finite
#print axioms LinIsing.UISDC.Collar.excluded_head_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Collar.excluded_head_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Collar.horizontal_double_derivative"
#check @LinIsing.UISDC.Collar.horizontal_double_derivative
#print axioms LinIsing.UISDC.Collar.horizontal_double_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Collar.horizontal_double_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Collar.physical_horizontal_tail_derivative"
#check @LinIsing.UISDC.Collar.physical_horizontal_tail_derivative
#print axioms LinIsing.UISDC.Collar.physical_horizontal_tail_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Collar.physical_horizontal_tail_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.chart_agreement"
#check @LinIsing.UISDC.Components.chart_agreement
#print axioms LinIsing.UISDC.Components.chart_agreement
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.chart_agreement"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.dense_obstructions"
#check @LinIsing.UISDC.Components.dense_obstructions
#print axioms LinIsing.UISDC.Components.dense_obstructions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.dense_obstructions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.high_frontier_spectral"
#check @LinIsing.UISDC.Components.high_frontier_spectral
#print axioms LinIsing.UISDC.Components.high_frontier_spectral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.high_frontier_spectral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.inward_component"
#check @LinIsing.UISDC.Components.inward_component
#print axioms LinIsing.UISDC.Components.inward_component
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.inward_component"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.joint_components"
#check @LinIsing.UISDC.Components.joint_components
#print axioms LinIsing.UISDC.Components.joint_components
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.joint_components"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.joint_dense_obstructions"
#check @LinIsing.UISDC.Components.joint_dense_obstructions
#print axioms LinIsing.UISDC.Components.joint_dense_obstructions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.joint_dense_obstructions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.joint_high_inward"
#check @LinIsing.UISDC.Components.joint_high_inward
#print axioms LinIsing.UISDC.Components.joint_high_inward
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.joint_high_inward"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.local_agreement_closure"
#check @LinIsing.UISDC.Components.local_agreement_closure
#print axioms LinIsing.UISDC.Components.local_agreement_closure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.local_agreement_closure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.low_frontier_spectral"
#check @LinIsing.UISDC.Components.low_frontier_spectral
#print axioms LinIsing.UISDC.Components.low_frontier_spectral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.low_frontier_spectral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.no_unramified_first_exit"
#check @LinIsing.UISDC.Components.no_unramified_first_exit
#print axioms LinIsing.UISDC.Components.no_unramified_first_exit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.no_unramified_first_exit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.physical_component"
#check @LinIsing.UISDC.Components.physical_component
#print axioms LinIsing.UISDC.Components.physical_component
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.physical_component"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.real_point_out"
#check @LinIsing.UISDC.Components.real_point_out
#print axioms LinIsing.UISDC.Components.real_point_out
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.real_point_out"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.slice_components"
#check @LinIsing.UISDC.Components.slice_components
#print axioms LinIsing.UISDC.Components.slice_components
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.slice_components"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Components.slice_dense_obstructions"
#check @LinIsing.UISDC.Components.slice_dense_obstructions
#print axioms LinIsing.UISDC.Components.slice_dense_obstructions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Components.slice_dense_obstructions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.DomainTopology.high_contractible"
#check @LinIsing.UISDC.DomainTopology.high_contractible
#print axioms LinIsing.UISDC.DomainTopology.high_contractible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.DomainTopology.high_contractible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.DomainTopology.high_open"
#check @LinIsing.UISDC.DomainTopology.high_open
#print axioms LinIsing.UISDC.DomainTopology.high_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.DomainTopology.high_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.DomainTopology.high_star"
#check @LinIsing.UISDC.DomainTopology.high_star
#print axioms LinIsing.UISDC.DomainTopology.high_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.DomainTopology.high_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.DomainTopology.low_contractible"
#check @LinIsing.UISDC.DomainTopology.low_contractible
#print axioms LinIsing.UISDC.DomainTopology.low_contractible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.DomainTopology.low_contractible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.DomainTopology.low_open"
#check @LinIsing.UISDC.DomainTopology.low_open
#print axioms LinIsing.UISDC.DomainTopology.low_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.DomainTopology.low_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EdgeSymmetry.reflected_prefix"
#check @LinIsing.UISDC.EdgeSymmetry.reflected_prefix
#print axioms LinIsing.UISDC.EdgeSymmetry.reflected_prefix
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EdgeSymmetry.reflected_prefix"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EdgeSymmetry.reflected_sites"
#check @LinIsing.UISDC.EdgeSymmetry.reflected_sites
#print axioms LinIsing.UISDC.EdgeSymmetry.reflected_sites
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EdgeSymmetry.reflected_sites"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EdgeSymmetry.reflected_susceptibility"
#check @LinIsing.UISDC.EdgeSymmetry.reflected_susceptibility
#print axioms LinIsing.UISDC.EdgeSymmetry.reflected_susceptibility
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EdgeSymmetry.reflected_susceptibility"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EdgeSymmetry.swapped_sites"
#check @LinIsing.UISDC.EdgeSymmetry.swapped_sites
#print axioms LinIsing.UISDC.EdgeSymmetry.swapped_sites
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EdgeSymmetry.swapped_sites"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EdgeSymmetry.swapped_susceptibility"
#check @LinIsing.UISDC.EdgeSymmetry.swapped_susceptibility
#print axioms LinIsing.UISDC.EdgeSymmetry.swapped_susceptibility
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EdgeSymmetry.swapped_susceptibility"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Endpoint.endpoint_mem_spectrum"
#check @LinIsing.UISDC.Endpoint.endpoint_mem_spectrum
#print axioms LinIsing.UISDC.Endpoint.endpoint_mem_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Endpoint.endpoint_mem_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Endpoint.full_endpoint_equivalence"
#check @LinIsing.UISDC.Endpoint.full_endpoint_equivalence
#print axioms LinIsing.UISDC.Endpoint.full_endpoint_equivalence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Endpoint.full_endpoint_equivalence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Endpoint.positive_incidence"
#check @LinIsing.UISDC.Endpoint.positive_incidence
#print axioms LinIsing.UISDC.Endpoint.positive_incidence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Endpoint.positive_incidence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.energy_field_derivative"
#check @LinIsing.UISDC.EnergyField.energy_field_derivative
#print axioms LinIsing.UISDC.EnergyField.energy_field_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.energy_field_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.negative_local_upper"
#check @LinIsing.UISDC.EnergyField.negative_local_upper
#print axioms LinIsing.UISDC.EnergyField.negative_local_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.negative_local_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.physical_plus_right_derivative"
#check @LinIsing.UISDC.EnergyField.physical_plus_right_derivative
#print axioms LinIsing.UISDC.EnergyField.physical_plus_right_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.physical_plus_right_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.reflected_plus_order"
#check @LinIsing.UISDC.EnergyField.reflected_plus_order
#print axioms LinIsing.UISDC.EnergyField.reflected_plus_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.reflected_plus_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.temperature_slice_energy"
#check @LinIsing.UISDC.EnergyField.temperature_slice_energy
#print axioms LinIsing.UISDC.EnergyField.temperature_slice_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.temperature_slice_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EnergyField.two_sided_from_flip"
#check @LinIsing.UISDC.EnergyField.two_sided_from_flip
#print axioms LinIsing.UISDC.EnergyField.two_sided_from_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EnergyField.two_sided_from_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.angular_abs_sum_square_le"
#check @LinIsing.UISDC.EqualRatio.Fourier.angular_abs_sum_square_le
#print axioms LinIsing.UISDC.EqualRatio.Fourier.angular_abs_sum_square_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.angular_abs_sum_square_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejerEndpointGroups_card"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejerEndpointGroups_card
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejerEndpointGroups_card
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejerEndpointGroups_card"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_finite"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_finite
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_periodDistance"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_periodDistance
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_periodDistance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_periodDistance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_sine"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_sine
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_sine
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_sine"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_sine"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_sine
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_sine
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_sine"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_actual_site_density_group"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_actual_site_density_group
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_actual_site_density_group
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_actual_site_density_group"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_center_weight_sum"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_center_weight_sum
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_center_weight_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_center_weight_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_direction_grouping"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_direction_grouping
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_direction_grouping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_direction_grouping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_endpoints_norm_bound"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_endpoints_norm_bound
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_endpoints_norm_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_endpoints_norm_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_gaussian_localization"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_gaussian_localization
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_gaussian_localization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_gaussian_localization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_periodic_separated_sum"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_periodic_separated_sum
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_periodic_separated_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_periodic_separated_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.fejer_sector_sum_bound"
#check @LinIsing.UISDC.EqualRatio.Fourier.fejer_sector_sum_bound
#print axioms LinIsing.UISDC.EqualRatio.Fourier.fejer_sector_sum_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.fejer_sector_sum_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.graph_density_integrable"
#check @LinIsing.UISDC.EqualRatio.Fourier.graph_density_integrable
#print axioms LinIsing.UISDC.EqualRatio.Fourier.graph_density_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.graph_density_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.periodDistance_sine_bound"
#check @LinIsing.UISDC.EqualRatio.Fourier.periodDistance_sine_bound
#print axioms LinIsing.UISDC.EqualRatio.Fourier.periodDistance_sine_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.periodDistance_sine_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.physical_center_weight_sum"
#check @LinIsing.UISDC.EqualRatio.Fourier.physical_center_weight_sum
#print axioms LinIsing.UISDC.EqualRatio.Fourier.physical_center_weight_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.physical_center_weight_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.physical_centers_exist"
#check @LinIsing.UISDC.EqualRatio.Fourier.physical_centers_exist
#print axioms LinIsing.UISDC.EqualRatio.Fourier.physical_centers_exist
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.physical_centers_exist"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.physical_group_graph"
#check @LinIsing.UISDC.EqualRatio.Fourier.physical_group_graph
#print axioms LinIsing.UISDC.EqualRatio.Fourier.physical_group_graph
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.physical_group_graph"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.physical_slope_lipschitz"
#check @LinIsing.UISDC.EqualRatio.Fourier.physical_slope_lipschitz
#print axioms LinIsing.UISDC.EqualRatio.Fourier.physical_slope_lipschitz
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.physical_slope_lipschitz"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.round_phase_mem_transferLiftIndices"
#check @LinIsing.UISDC.EqualRatio.Fourier.round_phase_mem_transferLiftIndices
#print axioms LinIsing.UISDC.EqualRatio.Fourier.round_phase_mem_transferLiftIndices
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.round_phase_mem_transferLiftIndices"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.signed_group_graph"
#check @LinIsing.UISDC.EqualRatio.Fourier.signed_group_graph
#print axioms LinIsing.UISDC.EqualRatio.Fourier.signed_group_graph
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.signed_group_graph"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.stationary_fejer_nat_group_sum"
#check @LinIsing.UISDC.EqualRatio.Fourier.stationary_fejer_nat_group_sum
#print axioms LinIsing.UISDC.EqualRatio.Fourier.stationary_fejer_nat_group_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.stationary_fejer_nat_group_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Fourier.stationary_group_phase_separation"
#check @LinIsing.UISDC.EqualRatio.Fourier.stationary_group_phase_separation
#print axioms LinIsing.UISDC.EqualRatio.Fourier.stationary_group_phase_separation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Fourier.stationary_group_phase_separation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_log_modulus"
#check @LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_log_modulus
#print axioms LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_log_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_log_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_sqrt_modulus"
#check @LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_sqrt_modulus
#print axioms LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_sqrt_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_sqrt_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.lower_boundaryJet_lipschitz"
#check @LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.lower_boundaryJet_lipschitz
#print axioms LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.lower_boundaryJet_lipschitz
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.lower_boundaryJet_lipschitz"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.particleJet_uniform_gaussian"
#check @LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.particleJet_uniform_gaussian
#print axioms LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.particleJet_uniform_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.particleJet_uniform_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.actual_equal_physical_seeds"
#check @LinIsing.UISDC.EqualRatio.actual_equal_physical_seeds
#print axioms LinIsing.UISDC.EqualRatio.actual_equal_physical_seeds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.actual_equal_physical_seeds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.actual_graph_density_bound"
#check @LinIsing.UISDC.EqualRatio.actual_graph_density_bound
#print axioms LinIsing.UISDC.EqualRatio.actual_graph_density_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.actual_graph_density_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.actual_square_modes"
#check @LinIsing.UISDC.EqualRatio.actual_square_modes
#print axioms LinIsing.UISDC.EqualRatio.actual_square_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.actual_square_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.all_signed_square_shells"
#check @LinIsing.UISDC.EqualRatio.all_signed_square_shells
#print axioms LinIsing.UISDC.EqualRatio.all_signed_square_shells
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.all_signed_square_shells"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.both_circle_reflection"
#check @LinIsing.UISDC.EqualRatio.both_circle_reflection
#print axioms LinIsing.UISDC.EqualRatio.both_circle_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.both_circle_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.both_constrained_shifts"
#check @LinIsing.UISDC.EqualRatio.both_constrained_shifts
#print axioms LinIsing.UISDC.EqualRatio.both_constrained_shifts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.both_constrained_shifts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.both_particle_neg_energy"
#check @LinIsing.UISDC.EqualRatio.both_particle_neg_energy
#print axioms LinIsing.UISDC.EqualRatio.both_particle_neg_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.both_particle_neg_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.both_particle_upper_reflection"
#check @LinIsing.UISDC.EqualRatio.both_particle_upper_reflection
#print axioms LinIsing.UISDC.EqualRatio.both_particle_upper_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.both_particle_upper_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.both_real_identifications"
#check @LinIsing.UISDC.EqualRatio.both_real_identifications
#print axioms LinIsing.UISDC.EqualRatio.both_real_identifications
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.both_real_identifications"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.character_radius_sector"
#check @LinIsing.UISDC.EqualRatio.character_radius_sector
#print axioms LinIsing.UISDC.EqualRatio.character_radius_sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.character_radius_sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.common_coefficient"
#check @LinIsing.UISDC.EqualRatio.common_coefficient
#print axioms LinIsing.UISDC.EqualRatio.common_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.common_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.common_density"
#check @LinIsing.UISDC.EqualRatio.common_density
#print axioms LinIsing.UISDC.EqualRatio.common_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.common_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.common_pair"
#check @LinIsing.UISDC.EqualRatio.common_pair
#print axioms LinIsing.UISDC.EqualRatio.common_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.common_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.common_root"
#check @LinIsing.UISDC.EqualRatio.common_root
#print axioms LinIsing.UISDC.EqualRatio.common_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.common_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.compact_graph_filled"
#check @LinIsing.UISDC.EqualRatio.compact_graph_filled
#print axioms LinIsing.UISDC.EqualRatio.compact_graph_filled
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.compact_graph_filled"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.descended_analytic"
#check @LinIsing.UISDC.EqualRatio.descended_analytic
#print axioms LinIsing.UISDC.EqualRatio.descended_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.descended_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_bond_sum"
#check @LinIsing.UISDC.EqualRatio.diagonal_bond_sum
#print axioms LinIsing.UISDC.EqualRatio.diagonal_bond_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_bond_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_coefficients"
#check @LinIsing.UISDC.EqualRatio.diagonal_coefficients
#print axioms LinIsing.UISDC.EqualRatio.diagonal_coefficients
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_coefficients"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_finite_field"
#check @LinIsing.UISDC.EqualRatio.diagonal_finite_field
#print axioms LinIsing.UISDC.EqualRatio.diagonal_finite_field
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_finite_field"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_finite_pair"
#check @LinIsing.UISDC.EqualRatio.diagonal_finite_pair
#print axioms LinIsing.UISDC.EqualRatio.diagonal_finite_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_finite_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_gibbs_mean"
#check @LinIsing.UISDC.EqualRatio.diagonal_gibbs_mean
#print axioms LinIsing.UISDC.EqualRatio.diagonal_gibbs_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_gibbs_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_published_site"
#check @LinIsing.UISDC.EqualRatio.diagonal_published_site
#print axioms LinIsing.UISDC.EqualRatio.diagonal_published_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_published_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.diagonal_spectral_data"
#check @LinIsing.UISDC.EqualRatio.diagonal_spectral_data
#print axioms LinIsing.UISDC.EqualRatio.diagonal_spectral_data
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.diagonal_spectral_data"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.energy_field_on_cover"
#check @LinIsing.UISDC.EqualRatio.energy_field_on_cover
#print axioms LinIsing.UISDC.EqualRatio.energy_field_on_cover
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.energy_field_on_cover"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_connected_lattice"
#check @LinIsing.UISDC.EqualRatio.equal_connected_lattice
#print axioms LinIsing.UISDC.EqualRatio.equal_connected_lattice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_connected_lattice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_couplings"
#check @LinIsing.UISDC.EqualRatio.equal_couplings
#print axioms LinIsing.UISDC.EqualRatio.equal_couplings
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_couplings"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_particle"
#check @LinIsing.UISDC.EqualRatio.equal_particle
#print axioms LinIsing.UISDC.EqualRatio.equal_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_radius"
#check @LinIsing.UISDC.EqualRatio.equal_radius
#print axioms LinIsing.UISDC.EqualRatio.equal_radius
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_radius"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_real_space_coefficient"
#check @LinIsing.UISDC.EqualRatio.equal_real_space_coefficient
#print axioms LinIsing.UISDC.EqualRatio.equal_real_space_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_real_space_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_regions"
#check @LinIsing.UISDC.EqualRatio.equal_regions
#print axioms LinIsing.UISDC.EqualRatio.equal_regions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_regions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.equal_temperature_field"
#check @LinIsing.UISDC.EqualRatio.equal_temperature_field
#print axioms LinIsing.UISDC.EqualRatio.equal_temperature_field
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.equal_temperature_field"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.exponential_preimage"
#check @LinIsing.UISDC.EqualRatio.exponential_preimage
#print axioms LinIsing.UISDC.EqualRatio.exponential_preimage
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.exponential_preimage"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.exterior_cover_fibers"
#check @LinIsing.UISDC.EqualRatio.exterior_cover_fibers
#print axioms LinIsing.UISDC.EqualRatio.exterior_cover_fibers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.exterior_cover_fibers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.exterior_normalization"
#check @LinIsing.UISDC.EqualRatio.exterior_normalization
#print axioms LinIsing.UISDC.EqualRatio.exterior_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.exterior_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.exterior_on_physical_line"
#check @LinIsing.UISDC.EqualRatio.exterior_on_physical_line
#print axioms LinIsing.UISDC.EqualRatio.exterior_on_physical_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.exterior_on_physical_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.far_two_density"
#check @LinIsing.UISDC.EqualRatio.far_two_density
#print axioms LinIsing.UISDC.EqualRatio.far_two_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.far_two_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.far_two_integral"
#check @LinIsing.UISDC.EqualRatio.far_two_integral
#print axioms LinIsing.UISDC.EqualRatio.far_two_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.far_two_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.field_from_long_input"
#check @LinIsing.UISDC.EqualRatio.field_from_long_input
#print axioms LinIsing.UISDC.EqualRatio.field_from_long_input
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.field_from_long_input"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.finite_head_disk"
#check @LinIsing.UISDC.EqualRatio.finite_head_disk
#print axioms LinIsing.UISDC.EqualRatio.finite_head_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.finite_head_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.full_budget_moduli"
#check @LinIsing.UISDC.EqualRatio.full_budget_moduli
#print axioms LinIsing.UISDC.EqualRatio.full_budget_moduli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.full_budget_moduli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.graph_cubature_gaussian"
#check @LinIsing.UISDC.EqualRatio.graph_cubature_gaussian
#print axioms LinIsing.UISDC.EqualRatio.graph_cubature_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.graph_cubature_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.graph_fejer_localization"
#check @LinIsing.UISDC.EqualRatio.graph_fejer_localization
#print axioms LinIsing.UISDC.EqualRatio.graph_fejer_localization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.graph_fejer_localization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.graph_pair_limit"
#check @LinIsing.UISDC.EqualRatio.graph_pair_limit
#print axioms LinIsing.UISDC.EqualRatio.graph_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.graph_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.graph_retained_zeros"
#check @LinIsing.UISDC.EqualRatio.graph_retained_zeros
#print axioms LinIsing.UISDC.EqualRatio.graph_retained_zeros
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.graph_retained_zeros"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.graph_site_and_group"
#check @LinIsing.UISDC.EqualRatio.graph_site_and_group
#print axioms LinIsing.UISDC.EqualRatio.graph_site_and_group
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.graph_site_and_group"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.high_biholomorphism"
#check @LinIsing.UISDC.EqualRatio.high_biholomorphism
#print axioms LinIsing.UISDC.EqualRatio.high_biholomorphism
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.high_biholomorphism"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.high_frontier_norm"
#check @LinIsing.UISDC.EqualRatio.high_frontier_norm
#print axioms LinIsing.UISDC.EqualRatio.high_frontier_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.high_frontier_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_bound"
#check @LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_bound
#print axioms LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_isBigO"
#check @LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_isBigO
#print axioms LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_isBigO
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_isBigO"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_complete_first"
#check @LinIsing.UISDC.EqualRatio.isotropic_complete_first
#print axioms LinIsing.UISDC.EqualRatio.isotropic_complete_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_complete_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_even_coefficient_reflection"
#check @LinIsing.UISDC.EqualRatio.isotropic_even_coefficient_reflection
#print axioms LinIsing.UISDC.EqualRatio.isotropic_even_coefficient_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_even_coefficient_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_far_tail_bound"
#check @LinIsing.UISDC.EqualRatio.isotropic_far_tail_bound
#print axioms LinIsing.UISDC.EqualRatio.isotropic_far_tail_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_far_tail_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_high_eighth_order"
#check @LinIsing.UISDC.EqualRatio.isotropic_high_eighth_order
#print axioms LinIsing.UISDC.EqualRatio.isotropic_high_eighth_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_high_eighth_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_high_fourth_root_bound"
#check @LinIsing.UISDC.EqualRatio.isotropic_high_fourth_root_bound
#print axioms LinIsing.UISDC.EqualRatio.isotropic_high_fourth_root_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_high_fourth_root_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_high_tail_identity"
#check @LinIsing.UISDC.EqualRatio.isotropic_high_tail_identity
#print axioms LinIsing.UISDC.EqualRatio.isotropic_high_tail_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_high_tail_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_low_even_from_particles"
#check @LinIsing.UISDC.EqualRatio.isotropic_low_even_from_particles
#print axioms LinIsing.UISDC.EqualRatio.isotropic_low_even_from_particles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_low_even_from_particles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_low_sixth_from_haar_and_parity"
#check @LinIsing.UISDC.EqualRatio.isotropic_low_sixth_from_haar_and_parity
#print axioms LinIsing.UISDC.EqualRatio.isotropic_low_sixth_from_haar_and_parity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_low_sixth_from_haar_and_parity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_low_sixth_order"
#check @LinIsing.UISDC.EqualRatio.isotropic_low_sixth_order
#print axioms LinIsing.UISDC.EqualRatio.isotropic_low_sixth_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_low_sixth_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.isotropic_low_tail_identity"
#check @LinIsing.UISDC.EqualRatio.isotropic_low_tail_identity
#print axioms LinIsing.UISDC.EqualRatio.isotropic_low_tail_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.isotropic_low_tail_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.lens_onto_disk"
#check @LinIsing.UISDC.EqualRatio.lens_onto_disk
#print axioms LinIsing.UISDC.EqualRatio.lens_onto_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.lens_onto_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.literal_shell_four_sides"
#check @LinIsing.UISDC.EqualRatio.literal_shell_four_sides
#print axioms LinIsing.UISDC.EqualRatio.literal_shell_four_sides
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.literal_shell_four_sides"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.literal_shell_sector_sum"
#check @LinIsing.UISDC.EqualRatio.literal_shell_sector_sum
#print axioms LinIsing.UISDC.EqualRatio.literal_shell_sector_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.literal_shell_sector_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.literal_signed_site_shell"
#check @LinIsing.UISDC.EqualRatio.literal_signed_site_shell
#print axioms LinIsing.UISDC.EqualRatio.literal_signed_site_shell
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.literal_signed_site_shell"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.low_covering"
#check @LinIsing.UISDC.EqualRatio.low_covering
#print axioms LinIsing.UISDC.EqualRatio.low_covering
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.low_covering"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.manuscript_coefficient"
#check @LinIsing.UISDC.EqualRatio.manuscript_coefficient
#print axioms LinIsing.UISDC.EqualRatio.manuscript_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.manuscript_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.manuscript_equal_cover"
#check @LinIsing.UISDC.EqualRatio.manuscript_equal_cover
#print axioms LinIsing.UISDC.EqualRatio.manuscript_equal_cover
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.manuscript_equal_cover"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget"
#check @LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget
#print axioms LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.manuscript_low_onsite"
#check @LinIsing.UISDC.EqualRatio.manuscript_low_onsite
#print axioms LinIsing.UISDC.EqualRatio.manuscript_low_onsite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.manuscript_low_onsite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.normalized_angular_identity"
#check @LinIsing.UISDC.EqualRatio.normalized_angular_identity
#print axioms LinIsing.UISDC.EqualRatio.normalized_angular_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.normalized_angular_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.normalized_diagonal_phase"
#check @LinIsing.UISDC.EqualRatio.normalized_diagonal_phase
#print axioms LinIsing.UISDC.EqualRatio.normalized_diagonal_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.normalized_diagonal_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.onsite_analytic"
#check @LinIsing.UISDC.EqualRatio.onsite_analytic
#print axioms LinIsing.UISDC.EqualRatio.onsite_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.onsite_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.onsite_real"
#check @LinIsing.UISDC.EqualRatio.onsite_real
#print axioms LinIsing.UISDC.EqualRatio.onsite_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.onsite_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.origin_all_jets"
#check @LinIsing.UISDC.EqualRatio.origin_all_jets
#print axioms LinIsing.UISDC.EqualRatio.origin_all_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.origin_all_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.origin_disk_envelope"
#check @LinIsing.UISDC.EqualRatio.origin_disk_envelope
#print axioms LinIsing.UISDC.EqualRatio.origin_disk_envelope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.origin_disk_envelope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.origin_particle_taylor"
#check @LinIsing.UISDC.EqualRatio.origin_particle_taylor
#print axioms LinIsing.UISDC.EqualRatio.origin_particle_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.origin_particle_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.outside_biholomorphism"
#check @LinIsing.UISDC.EqualRatio.outside_biholomorphism
#print axioms LinIsing.UISDC.EqualRatio.outside_biholomorphism
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.outside_biholomorphism"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.particle_deck"
#check @LinIsing.UISDC.EqualRatio.particle_deck
#print axioms LinIsing.UISDC.EqualRatio.particle_deck
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.particle_deck"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.particle_filter_uniform"
#check @LinIsing.UISDC.EqualRatio.particle_filter_uniform
#print axioms LinIsing.UISDC.EqualRatio.particle_filter_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.particle_filter_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_equal_forms"
#check @LinIsing.UISDC.EqualRatio.physical_equal_forms
#print axioms LinIsing.UISDC.EqualRatio.physical_equal_forms
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_equal_forms"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_equal_universal_cover"
#check @LinIsing.UISDC.EqualRatio.physical_equal_universal_cover
#print axioms LinIsing.UISDC.EqualRatio.physical_equal_universal_cover
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_equal_universal_cover"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_high_origin"
#check @LinIsing.UISDC.EqualRatio.physical_high_origin
#print axioms LinIsing.UISDC.EqualRatio.physical_high_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_high_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_scalar_analytic_identity"
#check @LinIsing.UISDC.EqualRatio.physical_scalar_analytic_identity
#print axioms LinIsing.UISDC.EqualRatio.physical_scalar_analytic_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_scalar_analytic_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_sector_all_jets"
#check @LinIsing.UISDC.EqualRatio.physical_sector_all_jets
#print axioms LinIsing.UISDC.EqualRatio.physical_sector_all_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_sector_all_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.physical_sector_disk_envelope"
#check @LinIsing.UISDC.EqualRatio.physical_sector_disk_envelope
#print axioms LinIsing.UISDC.EqualRatio.physical_sector_disk_envelope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.physical_sector_disk_envelope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.positive_square_modes"
#check @LinIsing.UISDC.EqualRatio.positive_square_modes
#print axioms LinIsing.UISDC.EqualRatio.positive_square_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.positive_square_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.published_equal_seed"
#check @LinIsing.UISDC.EqualRatio.published_equal_seed
#print axioms LinIsing.UISDC.EqualRatio.published_equal_seed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.published_equal_seed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_diagonal_origin"
#check @LinIsing.UISDC.EqualRatio.real_diagonal_origin
#print axioms LinIsing.UISDC.EqualRatio.real_diagonal_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_diagonal_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_diagonal_particle"
#check @LinIsing.UISDC.EqualRatio.real_diagonal_particle
#print axioms LinIsing.UISDC.EqualRatio.real_diagonal_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_diagonal_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_disk_extension_locally"
#check @LinIsing.UISDC.EqualRatio.real_disk_extension_locally
#print axioms LinIsing.UISDC.EqualRatio.real_disk_extension_locally
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_disk_extension_locally"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_graph_gaussian_cube_le"
#check @LinIsing.UISDC.EqualRatio.real_graph_gaussian_cube_le
#print axioms LinIsing.UISDC.EqualRatio.real_graph_gaussian_cube_le
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_graph_gaussian_cube_le"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_graph_gaussian_integral"
#check @LinIsing.UISDC.EqualRatio.real_graph_gaussian_integral
#print axioms LinIsing.UISDC.EqualRatio.real_graph_gaussian_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_graph_gaussian_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.real_reduced_identity"
#check @LinIsing.UISDC.EqualRatio.real_reduced_identity
#print axioms LinIsing.UISDC.EqualRatio.real_reduced_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.real_reduced_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocalLow"
#check @LinIsing.UISDC.EqualRatio.reciprocalLow
#print axioms LinIsing.UISDC.EqualRatio.reciprocalLow
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocalLow"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_analytic"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_analytic
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_even"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_even
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_even_taylor"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_even_taylor
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_even_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_even_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_fourth_bound"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_fourth_bound
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_fourth_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_fourth_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_leading"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_leading
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_odd_derivative"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_odd_derivative
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_odd_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_odd_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_factorization"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_factorization
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_factorization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_factorization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_from_even_taylor"
#check @LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_from_even_taylor
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_from_even_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_from_even_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_parity_normal_taylor"
#check @LinIsing.UISDC.EqualRatio.reciprocal_parity_normal_taylor
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_parity_normal_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_parity_normal_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reciprocal_two_particle_leading"
#check @LinIsing.UISDC.EqualRatio.reciprocal_two_particle_leading
#print axioms LinIsing.UISDC.EqualRatio.reciprocal_two_particle_leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reciprocal_two_particle_leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.reflected_energy_jet"
#check @LinIsing.UISDC.EqualRatio.reflected_energy_jet
#print axioms LinIsing.UISDC.EqualRatio.reflected_energy_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.reflected_energy_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.shell_cauchy_preserving_height"
#check @LinIsing.UISDC.EqualRatio.shell_cauchy_preserving_height
#print axioms LinIsing.UISDC.EqualRatio.shell_cauchy_preserving_height
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.shell_cauchy_preserving_height"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_common_coefficient"
#check @LinIsing.UISDC.EqualRatio.signed_common_coefficient
#print axioms LinIsing.UISDC.EqualRatio.signed_common_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_common_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_common_density"
#check @LinIsing.UISDC.EqualRatio.signed_common_density
#print axioms LinIsing.UISDC.EqualRatio.signed_common_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_common_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_exceptions_eq"
#check @LinIsing.UISDC.EqualRatio.signed_exceptions_eq
#print axioms LinIsing.UISDC.EqualRatio.signed_exceptions_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_exceptions_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_fourier_lattice"
#check @LinIsing.UISDC.EqualRatio.signed_fourier_lattice
#print axioms LinIsing.UISDC.EqualRatio.signed_fourier_lattice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_fourier_lattice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_one_particle"
#check @LinIsing.UISDC.EqualRatio.signed_one_particle
#print axioms LinIsing.UISDC.EqualRatio.signed_one_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_one_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.signed_regular_coefficient"
#check @LinIsing.UISDC.EqualRatio.signed_regular_coefficient
#print axioms LinIsing.UISDC.EqualRatio.signed_regular_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.signed_regular_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.sin_sq_full_circle_complex"
#check @LinIsing.UISDC.EqualRatio.sin_sq_full_circle_complex
#print axioms LinIsing.UISDC.EqualRatio.sin_sq_full_circle_complex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.sin_sq_full_circle_complex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.sinh_fibers"
#check @LinIsing.UISDC.EqualRatio.sinh_fibers
#print axioms LinIsing.UISDC.EqualRatio.sinh_fibers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.sinh_fibers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.site_eq_sector"
#check @LinIsing.UISDC.EqualRatio.site_eq_sector
#print axioms LinIsing.UISDC.EqualRatio.site_eq_sector
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.site_eq_sector"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.squareSidePoint_inj"
#check @LinIsing.UISDC.EqualRatio.squareSidePoint_inj
#print axioms LinIsing.UISDC.EqualRatio.squareSidePoint_inj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.squareSidePoint_inj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.squareSidePoint_surj"
#check @LinIsing.UISDC.EqualRatio.squareSidePoint_surj
#print axioms LinIsing.UISDC.EqualRatio.squareSidePoint_surj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.squareSidePoint_surj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.sum_sinh"
#check @LinIsing.UISDC.EqualRatio.sum_sinh
#print axioms LinIsing.UISDC.EqualRatio.sum_sinh
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.sum_sinh"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.symmetric_integer_natAbs_sum"
#check @LinIsing.UISDC.EqualRatio.symmetric_integer_natAbs_sum
#print axioms LinIsing.UISDC.EqualRatio.symmetric_integer_natAbs_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.symmetric_integer_natAbs_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.twoParticleFactor_second_error"
#check @LinIsing.UISDC.EqualRatio.twoParticleFactor_second_error
#print axioms LinIsing.UISDC.EqualRatio.twoParticleFactor_second_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.twoParticleFactor_second_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.twoParticleHaarMean"
#check @LinIsing.UISDC.EqualRatio.twoParticleHaarMean
#print axioms LinIsing.UISDC.EqualRatio.twoParticleHaarMean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.twoParticleHaarMean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.two_particle_haar_mean_bound"
#check @LinIsing.UISDC.EqualRatio.two_particle_haar_mean_bound
#print axioms LinIsing.UISDC.EqualRatio.two_particle_haar_mean_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.two_particle_haar_mean_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.EqualRatio.uniform_graph_filled"
#check @LinIsing.UISDC.EqualRatio.uniform_graph_filled
#print axioms LinIsing.UISDC.EqualRatio.uniform_graph_filled
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.EqualRatio.uniform_graph_filled"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.clearing_identity"
#check @LinIsing.UISDC.Euler.clearing_identity
#print axioms LinIsing.UISDC.Euler.clearing_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.clearing_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.coefficient_fractions_exist"
#check @LinIsing.UISDC.Euler.coefficient_fractions_exist
#print axioms LinIsing.UISDC.Euler.coefficient_fractions_exist
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.coefficient_fractions_exist"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.euler_iterate_holomorphic"
#check @LinIsing.UISDC.Euler.euler_iterate_holomorphic
#print axioms LinIsing.UISDC.Euler.euler_iterate_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.euler_iterate_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.evaluate_normal_polynomial"
#check @LinIsing.UISDC.Euler.evaluate_normal_polynomial
#print axioms LinIsing.UISDC.Euler.evaluate_normal_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.evaluate_normal_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.evaluate_ordinary_polynomial"
#check @LinIsing.UISDC.Euler.evaluate_ordinary_polynomial
#print axioms LinIsing.UISDC.Euler.evaluate_ordinary_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.evaluate_ordinary_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.flattened_relation_nonzero"
#check @LinIsing.UISDC.Euler.flattened_relation_nonzero
#print axioms LinIsing.UISDC.Euler.flattened_relation_nonzero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.flattened_relation_nonzero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.fraction_value_independent"
#check @LinIsing.UISDC.Euler.fraction_value_independent
#print axioms LinIsing.UISDC.Euler.fraction_value_independent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.fraction_value_independent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.line_cleared_of_rational"
#check @LinIsing.UISDC.Euler.line_cleared_of_rational
#print axioms LinIsing.UISDC.Euler.line_cleared_of_rational
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.line_cleared_of_rational"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.manuscript_radial_derivation"
#check @LinIsing.UISDC.Euler.manuscript_radial_derivation
#print axioms LinIsing.UISDC.Euler.manuscript_radial_derivation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.manuscript_radial_derivation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.manuscript_radial_over_fraction_field"
#check @LinIsing.UISDC.Euler.manuscript_radial_over_fraction_field
#print axioms LinIsing.UISDC.Euler.manuscript_radial_over_fraction_field
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.manuscript_radial_over_fraction_field"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.normal_polynomial_ne_zero"
#check @LinIsing.UISDC.Euler.normal_polynomial_ne_zero
#print axioms LinIsing.UISDC.Euler.normal_polynomial_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.normal_polynomial_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.ordinary_polynomial_ne_zero"
#check @LinIsing.UISDC.Euler.ordinary_polynomial_ne_zero
#print axioms LinIsing.UISDC.Euler.ordinary_polynomial_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.ordinary_polynomial_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.ordinary_to_euler_over_rational_field"
#check @LinIsing.UISDC.Euler.ordinary_to_euler_over_rational_field
#print axioms LinIsing.UISDC.Euler.ordinary_to_euler_over_rational_field
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.ordinary_to_euler_over_rational_field"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.physical_radial_transcendence"
#check @LinIsing.UISDC.Euler.physical_radial_transcendence
#print axioms LinIsing.UISDC.Euler.physical_radial_transcendence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.physical_radial_transcendence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.physical_rational_radial"
#check @LinIsing.UISDC.Euler.physical_rational_radial
#print axioms LinIsing.UISDC.Euler.physical_rational_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.physical_rational_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.physical_slice_euler"
#check @LinIsing.UISDC.Euler.physical_slice_euler
#print axioms LinIsing.UISDC.Euler.physical_slice_euler
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.physical_slice_euler"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.physical_slice_euler_iterates"
#check @LinIsing.UISDC.Euler.physical_slice_euler_iterates
#print axioms LinIsing.UISDC.Euler.physical_slice_euler_iterates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.physical_slice_euler_iterates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.polynomial_frequently_regular"
#check @LinIsing.UISDC.Euler.polynomial_frequently_regular
#print axioms LinIsing.UISDC.Euler.polynomial_frequently_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.polynomial_frequently_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.primitive_identity_on_domain"
#check @LinIsing.UISDC.Euler.primitive_identity_on_domain
#print axioms LinIsing.UISDC.Euler.primitive_identity_on_domain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.primitive_identity_on_domain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.primitive_identity_on_slice"
#check @LinIsing.UISDC.Euler.primitive_identity_on_slice
#print axioms LinIsing.UISDC.Euler.primitive_identity_on_slice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.primitive_identity_on_slice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.primitive_normal_polynomial"
#check @LinIsing.UISDC.Euler.primitive_normal_polynomial
#print axioms LinIsing.UISDC.Euler.primitive_normal_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.primitive_normal_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.propagate_radial_polynomial"
#check @LinIsing.UISDC.Euler.propagate_radial_polynomial
#print axioms LinIsing.UISDC.Euler.propagate_radial_polynomial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.propagate_radial_polynomial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.radial_transcendence_from_fixed_line"
#check @LinIsing.UISDC.Euler.radial_transcendence_from_fixed_line
#print axioms LinIsing.UISDC.Euler.radial_transcendence_from_fixed_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.radial_transcendence_from_fixed_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.rational_radial_from_fixed_line"
#check @LinIsing.UISDC.Euler.rational_radial_from_fixed_line
#print axioms LinIsing.UISDC.Euler.rational_radial_from_fixed_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.rational_radial_from_fixed_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.rational_radial_iff_cleared"
#check @LinIsing.UISDC.Euler.rational_radial_iff_cleared
#print axioms LinIsing.UISDC.Euler.rational_radial_iff_cleared
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.rational_radial_iff_cleared"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.rational_radial_impossible"
#check @LinIsing.UISDC.Euler.rational_radial_impossible
#print axioms LinIsing.UISDC.Euler.rational_radial_impossible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.rational_radial_impossible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.restore_on_prescribed_line"
#check @LinIsing.UISDC.Euler.restore_on_prescribed_line
#print axioms LinIsing.UISDC.Euler.restore_on_prescribed_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.restore_on_prescribed_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.stirling_matrix_det"
#check @LinIsing.UISDC.Euler.stirling_matrix_det
#print axioms LinIsing.UISDC.Euler.stirling_matrix_det
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.stirling_matrix_det"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.stirling_matrix_unit"
#check @LinIsing.UISDC.Euler.stirling_matrix_unit
#print axioms LinIsing.UISDC.Euler.stirling_matrix_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.stirling_matrix_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.stirling_sum_step"
#check @LinIsing.UISDC.Euler.stirling_sum_step
#print axioms LinIsing.UISDC.Euler.stirling_sum_step
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.stirling_sum_step"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.temperature_iterates"
#check @LinIsing.UISDC.Euler.temperature_iterates
#print axioms LinIsing.UISDC.Euler.temperature_iterates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.temperature_iterates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.temperature_matrix_action"
#check @LinIsing.UISDC.Euler.temperature_matrix_action
#print axioms LinIsing.UISDC.Euler.temperature_matrix_action
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.temperature_matrix_action"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.weighted_jet_derivative"
#check @LinIsing.UISDC.Euler.weighted_jet_derivative
#print axioms LinIsing.UISDC.Euler.weighted_jet_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.weighted_jet_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Euler.weighted_jet_euler"
#check @LinIsing.UISDC.Euler.weighted_jet_euler
#print axioms LinIsing.UISDC.Euler.weighted_jet_euler
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Euler.weighted_jet_euler"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Exhaustion.compact_sublevel"
#check @LinIsing.UISDC.Exhaustion.compact_sublevel
#print axioms LinIsing.UISDC.Exhaustion.compact_sublevel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Exhaustion.compact_sublevel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Exhaustion.coupling_domains"
#check @LinIsing.UISDC.Exhaustion.coupling_domains
#print axioms LinIsing.UISDC.Exhaustion.coupling_domains
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Exhaustion.coupling_domains"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Exhaustion.line_submean"
#check @LinIsing.UISDC.Exhaustion.line_submean
#print axioms LinIsing.UISDC.Exhaustion.line_submean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Exhaustion.line_submean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Exhaustion.physical_pseudoconvex"
#check @LinIsing.UISDC.Exhaustion.physical_pseudoconvex
#print axioms LinIsing.UISDC.Exhaustion.physical_pseudoconvex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Exhaustion.physical_pseudoconvex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.ongp_origin"
#check @LinIsing.UISDC.External.ongp_origin
#print axioms LinIsing.UISDC.External.ongp_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.ongp_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.ongp_plus_onsite"
#check @LinIsing.UISDC.External.ongp_plus_onsite
#print axioms LinIsing.UISDC.External.ongp_plus_onsite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.ongp_plus_onsite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.published_oneBody"
#check @LinIsing.UISDC.External.published_oneBody
#print axioms LinIsing.UISDC.External.published_oneBody
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.published_oneBody"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.published_pair"
#check @LinIsing.UISDC.External.published_pair
#print axioms LinIsing.UISDC.External.published_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.published_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.published_root_is_angular"
#check @LinIsing.UISDC.External.published_root_is_angular
#print axioms LinIsing.UISDC.External.published_root_is_angular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.published_root_is_angular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.External.realW_gt_one"
#check @LinIsing.UISDC.External.realW_gt_one
#print axioms LinIsing.UISDC.External.realW_gt_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.External.realW_gt_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.all_order_arc_congr"
#check @LinIsing.UISDC.FixedJets.all_order_arc_congr
#print axioms LinIsing.UISDC.FixedJets.all_order_arc_congr
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.all_order_arc_congr"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.all_order_chart_transport"
#check @LinIsing.UISDC.FixedJets.all_order_chart_transport
#print axioms LinIsing.UISDC.FixedJets.all_order_chart_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.all_order_chart_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.all_order_physical_normalization"
#check @LinIsing.UISDC.FixedJets.all_order_physical_normalization
#print axioms LinIsing.UISDC.FixedJets.all_order_physical_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.all_order_physical_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.all_upper_jets_reflected"
#check @LinIsing.UISDC.FixedJets.all_upper_jets_reflected
#print axioms LinIsing.UISDC.FixedJets.all_upper_jets_reflected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.all_upper_jets_reflected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.arc_from_physical_normalization"
#check @LinIsing.UISDC.FixedJets.arc_from_physical_normalization
#print axioms LinIsing.UISDC.FixedJets.arc_from_physical_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.arc_from_physical_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.full_angular_jet_disk"
#check @LinIsing.UISDC.FixedJets.full_angular_jet_disk
#print axioms LinIsing.UISDC.FixedJets.full_angular_jet_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.full_angular_jet_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_boundary_derivatives"
#check @LinIsing.UISDC.FixedJets.manuscript_boundary_derivatives
#print axioms LinIsing.UISDC.FixedJets.manuscript_boundary_derivatives
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_boundary_derivatives"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_finite_physical_jets"
#check @LinIsing.UISDC.FixedJets.manuscript_finite_physical_jets
#print axioms LinIsing.UISDC.FixedJets.manuscript_finite_physical_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_finite_physical_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_negative_curve_all_orders"
#check @LinIsing.UISDC.FixedJets.manuscript_negative_curve_all_orders
#print axioms LinIsing.UISDC.FixedJets.manuscript_negative_curve_all_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_negative_curve_all_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_negative_temperature_all_orders"
#check @LinIsing.UISDC.FixedJets.manuscript_negative_temperature_all_orders
#print axioms LinIsing.UISDC.FixedJets.manuscript_negative_temperature_all_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_negative_temperature_all_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_unequal_temperature_jets"
#check @LinIsing.UISDC.FixedJets.manuscript_unequal_temperature_jets
#print axioms LinIsing.UISDC.FixedJets.manuscript_unequal_temperature_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_unequal_temperature_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.manuscript_unified_vi"
#check @LinIsing.UISDC.FixedJets.manuscript_unified_vi
#print axioms LinIsing.UISDC.FixedJets.manuscript_unified_vi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.manuscript_unified_vi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.negative_odd_disk"
#check @LinIsing.UISDC.FixedJets.negative_odd_disk
#print axioms LinIsing.UISDC.FixedJets.negative_odd_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.negative_odd_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.negative_upper_physical_data"
#check @LinIsing.UISDC.FixedJets.negative_upper_physical_data
#print axioms LinIsing.UISDC.FixedJets.negative_upper_physical_data
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.negative_upper_physical_data"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.oriented_line_susceptibility"
#check @LinIsing.UISDC.FixedJets.oriented_line_susceptibility
#print axioms LinIsing.UISDC.FixedJets.oriented_line_susceptibility
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.oriented_line_susceptibility"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.physical_chart_transport"
#check @LinIsing.UISDC.FixedJets.physical_chart_transport
#print axioms LinIsing.UISDC.FixedJets.physical_chart_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.physical_chart_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.prime_head_allowed"
#check @LinIsing.UISDC.FixedJets.prime_head_allowed
#print axioms LinIsing.UISDC.FixedJets.prime_head_allowed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.prime_head_allowed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.reflect_frontier"
#check @LinIsing.UISDC.FixedJets.reflect_frontier
#print axioms LinIsing.UISDC.FixedJets.reflect_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.reflect_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.reflect_represents"
#check @LinIsing.UISDC.FixedJets.reflect_represents
#print axioms LinIsing.UISDC.FixedJets.reflect_represents
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.reflect_represents"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.FixedJets.upper_prescribed_edge"
#check @LinIsing.UISDC.FixedJets.upper_prescribed_edge
#print axioms LinIsing.UISDC.FixedJets.upper_prescribed_edge
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.FixedJets.upper_prescribed_edge"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.angularMoment_surface"
#check @LinIsing.UISDC.Fourth.angularMoment_surface
#print axioms LinIsing.UISDC.Fourth.angularMoment_surface
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.angularMoment_surface"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.angular_test_normalization"
#check @LinIsing.UISDC.Fourth.angular_test_normalization
#print axioms LinIsing.UISDC.Fourth.angular_test_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.angular_test_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.ball_divergence_radial"
#check @LinIsing.UISDC.Fourth.ball_divergence_radial
#print axioms LinIsing.UISDC.Fourth.ball_divergence_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.ball_divergence_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.binomial_series"
#check @LinIsing.UISDC.Fourth.binomial_series
#print axioms LinIsing.UISDC.Fourth.binomial_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.binomial_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.cube_divergence"
#check @LinIsing.UISDC.Fourth.cube_divergence
#print axioms LinIsing.UISDC.Fourth.cube_divergence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.cube_divergence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.div_degree_identity"
#check @LinIsing.UISDC.Fourth.div_degree_identity
#print axioms LinIsing.UISDC.Fourth.div_degree_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.div_degree_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.divergence_smul"
#check @LinIsing.UISDC.Fourth.divergence_smul
#print axioms LinIsing.UISDC.Fourth.divergence_smul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.divergence_smul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.every_positive_radial_law"
#check @LinIsing.UISDC.Fourth.every_positive_radial_law
#print axioms LinIsing.UISDC.Fourth.every_positive_radial_law
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.every_positive_radial_law"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.exact_exponential_bound"
#check @LinIsing.UISDC.Fourth.exact_exponential_bound
#print axioms LinIsing.UISDC.Fourth.exact_exponential_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.exact_exponential_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.exact_moment_recurrence"
#check @LinIsing.UISDC.Fourth.exact_moment_recurrence
#print axioms LinIsing.UISDC.Fourth.exact_moment_recurrence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.exact_moment_recurrence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.large_binomial_bound"
#check @LinIsing.UISDC.Fourth.large_binomial_bound
#print axioms LinIsing.UISDC.Fourth.large_binomial_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.large_binomial_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.manuscript_exponential_moment"
#check @LinIsing.UISDC.Fourth.manuscript_exponential_moment
#print axioms LinIsing.UISDC.Fourth.manuscript_exponential_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.manuscript_exponential_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.manuscript_fourth_moment"
#check @LinIsing.UISDC.Fourth.manuscript_fourth_moment
#print axioms LinIsing.UISDC.Fourth.manuscript_fourth_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.manuscript_fourth_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.moment_divergence_homogeneous"
#check @LinIsing.UISDC.Fourth.moment_divergence_homogeneous
#print axioms LinIsing.UISDC.Fourth.moment_divergence_homogeneous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.moment_divergence_homogeneous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.moment_rising"
#check @LinIsing.UISDC.Fourth.moment_rising
#print axioms LinIsing.UISDC.Fourth.moment_rising
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.moment_rising"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.moment_surface_flux"
#check @LinIsing.UISDC.Fourth.moment_surface_flux
#print axioms LinIsing.UISDC.Fourth.moment_surface_flux
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.moment_surface_flux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.moment_unit_ball_flux"
#check @LinIsing.UISDC.Fourth.moment_unit_ball_flux
#print axioms LinIsing.UISDC.Fourth.moment_unit_ball_flux
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.moment_unit_ball_flux"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.radial_denominator"
#check @LinIsing.UISDC.Fourth.radial_denominator
#print axioms LinIsing.UISDC.Fourth.radial_denominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.radial_denominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.radial_mass_pos"
#check @LinIsing.UISDC.Fourth.radial_mass_pos
#print axioms LinIsing.UISDC.Fourth.radial_mass_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.radial_mass_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.separated_integral"
#check @LinIsing.UISDC.Fourth.separated_integral
#print axioms LinIsing.UISDC.Fourth.separated_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.separated_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.simple_moment_recurrence"
#check @LinIsing.UISDC.Fourth.simple_moment_recurrence
#print axioms LinIsing.UISDC.Fourth.simple_moment_recurrence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.simple_moment_recurrence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.sphere_divergence_bound"
#check @LinIsing.UISDC.Fourth.sphere_divergence_bound
#print axioms LinIsing.UISDC.Fourth.sphere_divergence_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.sphere_divergence_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.surface_moment_inequality"
#check @LinIsing.UISDC.Fourth.surface_moment_inequality
#print axioms LinIsing.UISDC.Fourth.surface_moment_inequality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.surface_moment_inequality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.uniform_exp_bound"
#check @LinIsing.UISDC.Fourth.uniform_exp_bound
#print axioms LinIsing.UISDC.Fourth.uniform_exp_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.uniform_exp_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.unit_ball_weighted_divergence"
#check @LinIsing.UISDC.Fourth.unit_ball_weighted_divergence
#print axioms LinIsing.UISDC.Fourth.unit_ball_weighted_divergence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.unit_ball_weighted_divergence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.vandermonde_tangent_exact"
#check @LinIsing.UISDC.Fourth.vandermonde_tangent_exact
#print axioms LinIsing.UISDC.Fourth.vandermonde_tangent_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.vandermonde_tangent_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Fourth.weighted_divergence"
#check @LinIsing.UISDC.Fourth.weighted_divergence
#print axioms LinIsing.UISDC.Fourth.weighted_divergence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Fourth.weighted_divergence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Frontier.frontier_endpoint"
#check @LinIsing.UISDC.Frontier.frontier_endpoint
#print axioms LinIsing.UISDC.Frontier.frontier_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Frontier.frontier_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Frontier.rank_deficient_endpoint"
#check @LinIsing.UISDC.Frontier.rank_deficient_endpoint
#print axioms LinIsing.UISDC.Frontier.rank_deficient_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Frontier.rank_deficient_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Frontier.rank_two_interior"
#check @LinIsing.UISDC.Frontier.rank_two_interior
#print axioms LinIsing.UISDC.Frontier.rank_two_interior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Frontier.rank_two_interior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Frontier.spectrum_isClosed"
#check @LinIsing.UISDC.Frontier.spectrum_isClosed
#print axioms LinIsing.UISDC.Frontier.spectrum_isClosed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Frontier.spectrum_isClosed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gaussian.differential_vandermonde_self"
#check @LinIsing.UISDC.Gaussian.differential_vandermonde_self
#print axioms LinIsing.UISDC.Gaussian.differential_vandermonde_self
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gaussian.differential_vandermonde_self"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gaussian.gaussian_derivative_determinant"
#check @LinIsing.UISDC.Gaussian.gaussian_derivative_determinant
#print axioms LinIsing.UISDC.Gaussian.gaussian_derivative_determinant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gaussian.gaussian_derivative_determinant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gaussian.integral_mixed_derivative_determinant"
#check @LinIsing.UISDC.Gaussian.integral_mixed_derivative_determinant
#print axioms LinIsing.UISDC.Gaussian.integral_mixed_derivative_determinant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gaussian.integral_mixed_derivative_determinant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gaussian.vandermonde_gaussian_original"
#check @LinIsing.UISDC.Gaussian.vandermonde_gaussian_original
#print axioms LinIsing.UISDC.Gaussian.vandermonde_gaussian_original
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gaussian.vandermonde_gaussian_original"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.IntegerShift.centered_contraction"
#check @LinIsing.UISDC.Gibbs.IntegerShift.centered_contraction
#print axioms LinIsing.UISDC.Gibbs.IntegerShift.centered_contraction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.IntegerShift.centered_contraction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.IntegerShift.centered_tendsto"
#check @LinIsing.UISDC.Gibbs.IntegerShift.centered_tendsto
#print axioms LinIsing.UISDC.Gibbs.IntegerShift.centered_tendsto
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.IntegerShift.centered_tendsto"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.IntegerShift.projection_test"
#check @LinIsing.UISDC.Gibbs.IntegerShift.projection_test
#print axioms LinIsing.UISDC.Gibbs.IntegerShift.projection_test
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.IntegerShift.projection_test"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.IntegerShift.square_projection"
#check @LinIsing.UISDC.Gibbs.IntegerShift.square_projection
#print axioms LinIsing.UISDC.Gibbs.IntegerShift.square_projection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.IntegerShift.square_projection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.all_dlr_same_local_law"
#check @LinIsing.UISDC.Gibbs.all_dlr_same_local_law
#print axioms LinIsing.UISDC.Gibbs.all_dlr_same_local_law
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.all_dlr_same_local_law"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.boundary_energy_decomposition"
#check @LinIsing.UISDC.Gibbs.boundary_energy_decomposition
#print axioms LinIsing.UISDC.Gibbs.boundary_energy_decomposition
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.boundary_energy_decomposition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.box_as_average"
#check @LinIsing.UISDC.Gibbs.box_as_average
#print axioms LinIsing.UISDC.Gibbs.box_as_average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.box_as_average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.box_correlation"
#check @LinIsing.UISDC.Gibbs.box_correlation
#print axioms LinIsing.UISDC.Gibbs.box_correlation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.box_correlation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.box_moment_limit"
#check @LinIsing.UISDC.Gibbs.box_moment_limit
#print axioms LinIsing.UISDC.Gibbs.box_moment_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.box_moment_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.box_vector_ae"
#check @LinIsing.UISDC.Gibbs.box_vector_ae
#print axioms LinIsing.UISDC.Gibbs.box_vector_ae
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.box_vector_ae"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.conditional_flip"
#check @LinIsing.UISDC.Gibbs.conditional_flip
#print axioms LinIsing.UISDC.Gibbs.conditional_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.conditional_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.conditional_integrable"
#check @LinIsing.UISDC.Gibbs.conditional_integrable
#print axioms LinIsing.UISDC.Gibbs.conditional_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.conditional_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.conditioned_gibbs"
#check @LinIsing.UISDC.Gibbs.conditioned_gibbs
#print axioms LinIsing.UISDC.Gibbs.conditioned_gibbs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.conditioned_gibbs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.conditioned_probability"
#check @LinIsing.UISDC.Gibbs.conditioned_probability
#print axioms LinIsing.UISDC.Gibbs.conditioned_probability
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.conditioned_probability"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.coordinate_mean_limit"
#check @LinIsing.UISDC.Gibbs.coordinate_mean_limit
#print axioms LinIsing.UISDC.Gibbs.coordinate_mean_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.coordinate_mean_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.cylinder_limit_of_order"
#check @LinIsing.UISDC.Gibbs.cylinder_limit_of_order
#print axioms LinIsing.UISDC.Gibbs.cylinder_limit_of_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.cylinder_limit_of_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.cylinder_monotone_comparisons"
#check @LinIsing.UISDC.Gibbs.cylinder_monotone_comparisons
#print axioms LinIsing.UISDC.Gibbs.cylinder_monotone_comparisons
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.cylinder_monotone_comparisons"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.dlr_finite_comparison"
#check @LinIsing.UISDC.Gibbs.dlr_finite_comparison
#print axioms LinIsing.UISDC.Gibbs.dlr_finite_comparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.dlr_finite_comparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.dlr_local_expectation"
#check @LinIsing.UISDC.Gibbs.dlr_local_expectation
#print axioms LinIsing.UISDC.Gibbs.dlr_local_expectation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.dlr_local_expectation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.dlr_local_limit"
#check @LinIsing.UISDC.Gibbs.dlr_local_limit
#print axioms LinIsing.UISDC.Gibbs.dlr_local_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.dlr_local_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.dlr_sandwich"
#check @LinIsing.UISDC.Gibbs.dlr_sandwich
#print axioms LinIsing.UISDC.Gibbs.dlr_sandwich
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.dlr_sandwich"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.eq_of_local_laws"
#check @LinIsing.UISDC.Gibbs.eq_of_local_laws
#print axioms LinIsing.UISDC.Gibbs.eq_of_local_laws
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.eq_of_local_laws"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.event_integral_bound"
#check @LinIsing.UISDC.Gibbs.event_integral_bound
#print axioms LinIsing.UISDC.Gibbs.event_integral_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.event_integral_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.finiteComparison"
#check @LinIsing.UISDC.Gibbs.finiteComparison
#print axioms LinIsing.UISDC.Gibbs.finiteComparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.finiteComparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.finite_pair_test"
#check @LinIsing.UISDC.Gibbs.finite_pair_test
#print axioms LinIsing.UISDC.Gibbs.finite_pair_test
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.finite_pair_test"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.finite_spin_flip"
#check @LinIsing.UISDC.Gibbs.finite_spin_flip
#print axioms LinIsing.UISDC.Gibbs.finite_spin_flip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.finite_spin_flip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.finite_spin_mean"
#check @LinIsing.UISDC.Gibbs.finite_spin_mean
#print axioms LinIsing.UISDC.Gibbs.finite_spin_mean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.finite_spin_mean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.gibbs_local_expectation"
#check @LinIsing.UISDC.Gibbs.gibbs_local_expectation
#print axioms LinIsing.UISDC.Gibbs.gibbs_local_expectation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.gibbs_local_expectation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.high_dlr_sites"
#check @LinIsing.UISDC.Gibbs.high_dlr_sites
#print axioms LinIsing.UISDC.Gibbs.high_dlr_sites
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.high_dlr_sites"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.high_dlr_unique"
#check @LinIsing.UISDC.Gibbs.high_dlr_unique
#print axioms LinIsing.UISDC.Gibbs.high_dlr_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.high_dlr_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.homogeneousGibbs_iff_zeroFieldDLR"
#check @LinIsing.UISDC.Gibbs.homogeneousGibbs_iff_zeroFieldDLR
#print axioms LinIsing.UISDC.Gibbs.homogeneousGibbs_iff_zeroFieldDLR
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.homogeneousGibbs_iff_zeroFieldDLR"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.homogeneous_state_clustered"
#check @LinIsing.UISDC.Gibbs.homogeneous_state_clustered
#print axioms LinIsing.UISDC.Gibbs.homogeneous_state_clustered
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.homogeneous_state_clustered"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.homogeneous_susceptibility"
#check @LinIsing.UISDC.Gibbs.homogeneous_susceptibility
#print axioms LinIsing.UISDC.Gibbs.homogeneous_susceptibility
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.homogeneous_susceptibility"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.infinite_one_site_bound"
#check @LinIsing.UISDC.Gibbs.infinite_one_site_bound
#print axioms LinIsing.UISDC.Gibbs.infinite_one_site_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.infinite_one_site_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.level_pair_limit"
#check @LinIsing.UISDC.Gibbs.level_pair_limit
#print axioms LinIsing.UISDC.Gibbs.level_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.level_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.monotone_expectation_of_updates"
#check @LinIsing.UISDC.Gibbs.monotone_expectation_of_updates
#print axioms LinIsing.UISDC.Gibbs.monotone_expectation_of_updates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.monotone_expectation_of_updates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.moving_coordinate"
#check @LinIsing.UISDC.Gibbs.moving_coordinate
#print axioms LinIsing.UISDC.Gibbs.moving_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.moving_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.moving_weight"
#check @LinIsing.UISDC.Gibbs.moving_weight
#print axioms LinIsing.UISDC.Gibbs.moving_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.moving_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.nested_coordinate"
#check @LinIsing.UISDC.Gibbs.nested_coordinate
#print axioms LinIsing.UISDC.Gibbs.nested_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.nested_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.order_from_updates"
#check @LinIsing.UISDC.Gibbs.order_from_updates
#print axioms LinIsing.UISDC.Gibbs.order_from_updates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.order_from_updates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_boundary_order"
#check @LinIsing.UISDC.Gibbs.physical_boundary_order
#print axioms LinIsing.UISDC.Gibbs.physical_boundary_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_boundary_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_conditional_spin"
#check @LinIsing.UISDC.Gibbs.physical_conditional_spin
#print axioms LinIsing.UISDC.Gibbs.physical_conditional_spin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_conditional_spin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_local_limit"
#check @LinIsing.UISDC.Gibbs.physical_local_limit
#print axioms LinIsing.UISDC.Gibbs.physical_local_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_local_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_plus_correlation"
#check @LinIsing.UISDC.Gibbs.physical_plus_correlation
#print axioms LinIsing.UISDC.Gibbs.physical_plus_correlation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_plus_correlation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_projection"
#check @LinIsing.UISDC.Gibbs.physical_projection
#print axioms LinIsing.UISDC.Gibbs.physical_projection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_projection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_series_prefix"
#check @LinIsing.UISDC.Gibbs.physical_series_prefix
#print axioms LinIsing.UISDC.Gibbs.physical_series_prefix
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_series_prefix"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_single_update"
#check @LinIsing.UISDC.Gibbs.physical_single_update
#print axioms LinIsing.UISDC.Gibbs.physical_single_update
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_single_update"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.physical_tail_representative"
#check @LinIsing.UISDC.Gibbs.physical_tail_representative
#print axioms LinIsing.UISDC.Gibbs.physical_tail_representative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.physical_tail_representative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.plus_boundaryMean"
#check @LinIsing.UISDC.Gibbs.plus_boundaryMean
#print axioms LinIsing.UISDC.Gibbs.plus_boundaryMean
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.plus_boundaryMean"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.published_box_limit"
#check @LinIsing.UISDC.Gibbs.published_box_limit
#print axioms LinIsing.UISDC.Gibbs.published_box_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.published_box_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.real_site_majorant"
#check @LinIsing.UISDC.Gibbs.real_site_majorant
#print axioms LinIsing.UISDC.Gibbs.real_site_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.real_site_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.representative_subsequence"
#check @LinIsing.UISDC.Gibbs.representative_subsequence
#print axioms LinIsing.UISDC.Gibbs.representative_subsequence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.representative_subsequence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.represented_second_moment"
#check @LinIsing.UISDC.Gibbs.represented_second_moment
#print axioms LinIsing.UISDC.Gibbs.represented_second_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.represented_second_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.sandwich_local"
#check @LinIsing.UISDC.Gibbs.sandwich_local
#print axioms LinIsing.UISDC.Gibbs.sandwich_local
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.sandwich_local"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.saturated_magnetization"
#check @LinIsing.UISDC.Gibbs.saturated_magnetization
#print axioms LinIsing.UISDC.Gibbs.saturated_magnetization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.saturated_magnetization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.shell_error"
#check @LinIsing.UISDC.Gibbs.shell_error
#print axioms LinIsing.UISDC.Gibbs.shell_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.shell_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.single_site_sandwich"
#check @LinIsing.UISDC.Gibbs.single_site_sandwich
#print axioms LinIsing.UISDC.Gibbs.single_site_sandwich
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.single_site_sandwich"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.spinSplit"
#check @LinIsing.UISDC.Gibbs.spinSplit
#print axioms LinIsing.UISDC.Gibbs.spinSplit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.spinSplit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.tail_outside"
#check @LinIsing.UISDC.Gibbs.tail_outside
#print axioms LinIsing.UISDC.Gibbs.tail_outside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.tail_outside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.total_gap"
#check @LinIsing.UISDC.Gibbs.total_gap
#print axioms LinIsing.UISDC.Gibbs.total_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.total_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.upper_bound_in_larger_volume"
#check @LinIsing.UISDC.Gibbs.upper_bound_in_larger_volume
#print axioms LinIsing.UISDC.Gibbs.upper_bound_in_larger_volume
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.upper_bound_in_larger_volume"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Gibbs.zero_magnetization_unique"
#check @LinIsing.UISDC.Gibbs.zero_magnetization_unique
#print axioms LinIsing.UISDC.Gibbs.zero_magnetization_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Gibbs.zero_magnetization_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Graph.finite_secant_of_graph_ghs"
#check @LinIsing.UISDC.Graph.finite_secant_of_graph_ghs
#print axioms LinIsing.UISDC.Graph.finite_secant_of_graph_ghs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Graph.finite_secant_of_graph_ghs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Graph.pin_bond"
#check @LinIsing.UISDC.Graph.pin_bond
#print axioms LinIsing.UISDC.Graph.pin_bond
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Graph.pin_bond"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Graph.repeated_fields"
#check @LinIsing.UISDC.Graph.repeated_fields
#print axioms LinIsing.UISDC.Graph.repeated_fields
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Graph.repeated_fields"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Graph.simpleGraph_iff_labelled"
#check @LinIsing.UISDC.Graph.simpleGraph_iff_labelled
#print axioms LinIsing.UISDC.Graph.simpleGraph_iff_labelled
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Graph.simpleGraph_iff_labelled"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Graph.squareBox_GHS"
#check @LinIsing.UISDC.Graph.squareBox_GHS
#print axioms LinIsing.UISDC.Graph.squareBox_GHS
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Graph.squareBox_GHS"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.ImplicitSupport.exists_analytic_scalar_root"
#check @LinIsing.UISDC.ImplicitSupport.exists_analytic_scalar_root
#print axioms LinIsing.UISDC.ImplicitSupport.exists_analytic_scalar_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.ImplicitSupport.exists_analytic_scalar_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.bilateral_geometric"
#check @LinIsing.UISDC.InteriorSite.bilateral_geometric
#print axioms LinIsing.UISDC.InteriorSite.bilateral_geometric
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.bilateral_geometric"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.chosen_site_differentiable"
#check @LinIsing.UISDC.InteriorSite.chosen_site_differentiable
#print axioms LinIsing.UISDC.InteriorSite.chosen_site_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.chosen_site_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.chosen_site_summable"
#check @LinIsing.UISDC.InteriorSite.chosen_site_summable
#print axioms LinIsing.UISDC.InteriorSite.chosen_site_summable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.chosen_site_summable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_chosen_site"
#check @LinIsing.UISDC.InteriorSite.compact_chosen_site
#print axioms LinIsing.UISDC.InteriorSite.compact_chosen_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_chosen_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_double_site"
#check @LinIsing.UISDC.InteriorSite.compact_double_site
#print axioms LinIsing.UISDC.InteriorSite.compact_double_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_double_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_full_site"
#check @LinIsing.UISDC.InteriorSite.compact_full_site
#print axioms LinIsing.UISDC.InteriorSite.compact_full_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_full_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_global_particle"
#check @LinIsing.UISDC.InteriorSite.compact_global_particle
#print axioms LinIsing.UISDC.InteriorSite.compact_global_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_global_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_joint_majorant"
#check @LinIsing.UISDC.InteriorSite.compact_joint_majorant
#print axioms LinIsing.UISDC.InteriorSite.compact_joint_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_joint_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_mixed_majorant"
#check @LinIsing.UISDC.InteriorSite.compact_mixed_majorant
#print axioms LinIsing.UISDC.InteriorSite.compact_mixed_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_mixed_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.compact_series_differentiable"
#check @LinIsing.UISDC.InteriorSite.compact_series_differentiable
#print axioms LinIsing.UISDC.InteriorSite.compact_series_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.compact_series_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.cube_measure_real"
#check @LinIsing.UISDC.InteriorSite.cube_measure_real
#print axioms LinIsing.UISDC.InteriorSite.cube_measure_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.cube_measure_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.double_site_independent"
#check @LinIsing.UISDC.InteriorSite.double_site_independent
#print axioms LinIsing.UISDC.InteriorSite.double_site_independent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.double_site_independent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.double_site_safe_radii_ordered"
#check @LinIsing.UISDC.InteriorSite.double_site_safe_radii_ordered
#print axioms LinIsing.UISDC.InteriorSite.double_site_safe_radii_ordered
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.double_site_safe_radii_ordered"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.double_site_swap"
#check @LinIsing.UISDC.InteriorSite.double_site_swap
#print axioms LinIsing.UISDC.InteriorSite.double_site_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.double_site_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.fixed_double_site"
#check @LinIsing.UISDC.InteriorSite.fixed_double_site
#print axioms LinIsing.UISDC.InteriorSite.fixed_double_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.fixed_double_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.full_site_differentiable"
#check @LinIsing.UISDC.InteriorSite.full_site_differentiable
#print axioms LinIsing.UISDC.InteriorSite.full_site_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.full_site_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.global_particle_differentiable"
#check @LinIsing.UISDC.InteriorSite.global_particle_differentiable
#print axioms LinIsing.UISDC.InteriorSite.global_particle_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.global_particle_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.mixed_disk_estimate"
#check @LinIsing.UISDC.InteriorSite.mixed_disk_estimate
#print axioms LinIsing.UISDC.InteriorSite.mixed_disk_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.mixed_disk_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.pair_order"
#check @LinIsing.UISDC.InteriorSite.pair_order
#print axioms LinIsing.UISDC.InteriorSite.pair_order
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.pair_order"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.physical_mixed_series"
#check @LinIsing.UISDC.InteriorSite.physical_mixed_series
#print axioms LinIsing.UISDC.InteriorSite.physical_mixed_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.physical_mixed_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.physical_site_clause"
#check @LinIsing.UISDC.InteriorSite.physical_site_clause
#print axioms LinIsing.UISDC.InteriorSite.physical_site_clause
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.physical_site_clause"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.physical_zero_jet"
#check @LinIsing.UISDC.InteriorSite.physical_zero_jet
#print axioms LinIsing.UISDC.InteriorSite.physical_zero_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.physical_zero_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.safe_circle_gap"
#check @LinIsing.UISDC.InteriorSite.safe_circle_gap
#print axioms LinIsing.UISDC.InteriorSite.safe_circle_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.safe_circle_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.scalar_jet_series"
#check @LinIsing.UISDC.InteriorSite.scalar_jet_series
#print axioms LinIsing.UISDC.InteriorSite.scalar_jet_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.scalar_jet_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.second_jet_first_analytic"
#check @LinIsing.UISDC.InteriorSite.second_jet_first_analytic
#print axioms LinIsing.UISDC.InteriorSite.second_jet_first_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.second_jet_first_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.site_weight_bound"
#check @LinIsing.UISDC.InteriorSite.site_weight_bound
#print axioms LinIsing.UISDC.InteriorSite.site_weight_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.site_weight_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.site_weight_differentiable"
#check @LinIsing.UISDC.InteriorSite.site_weight_differentiable
#print axioms LinIsing.UISDC.InteriorSite.site_weight_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.site_weight_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.site_weight_swap"
#check @LinIsing.UISDC.InteriorSite.site_weight_swap
#print axioms LinIsing.UISDC.InteriorSite.site_weight_swap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.site_weight_swap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.InteriorSite.susceptibility_differentiable"
#check @LinIsing.UISDC.InteriorSite.susceptibility_differentiable
#print axioms LinIsing.UISDC.InteriorSite.susceptibility_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.InteriorSite.susceptibility_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.compact_complex_strip"
#check @LinIsing.UISDC.JointRoot.compact_complex_strip
#print axioms LinIsing.UISDC.JointRoot.compact_complex_strip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.compact_complex_strip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.compact_modulus_gap"
#check @LinIsing.UISDC.JointRoot.compact_modulus_gap
#print axioms LinIsing.UISDC.JointRoot.compact_modulus_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.compact_modulus_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.complex_equation_near_real"
#check @LinIsing.UISDC.JointRoot.complex_equation_near_real
#print axioms LinIsing.UISDC.JointRoot.complex_equation_near_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.complex_equation_near_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.coupling_analytic"
#check @LinIsing.UISDC.JointRoot.coupling_analytic
#print axioms LinIsing.UISDC.JointRoot.coupling_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.coupling_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.joint_at_real"
#check @LinIsing.UISDC.JointRoot.joint_at_real
#print axioms LinIsing.UISDC.JointRoot.joint_at_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.joint_at_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.on_real"
#check @LinIsing.UISDC.JointRoot.on_real
#print axioms LinIsing.UISDC.JointRoot.on_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.on_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.JointRoot.positive_physical_value"
#check @LinIsing.UISDC.JointRoot.positive_physical_value
#print axioms LinIsing.UISDC.JointRoot.positive_physical_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.JointRoot.positive_physical_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.actual_slice_factors"
#check @LinIsing.UISDC.Lines.actual_slice_factors
#print axioms LinIsing.UISDC.Lines.actual_slice_factors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.actual_slice_factors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.critical_profile"
#check @LinIsing.UISDC.Lines.critical_profile
#print axioms LinIsing.UISDC.Lines.critical_profile
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.critical_profile"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.exceptional_locally_finite"
#check @LinIsing.UISDC.Lines.exceptional_locally_finite
#print axioms LinIsing.UISDC.Lines.exceptional_locally_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.exceptional_locally_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.first_tip_not_contact"
#check @LinIsing.UISDC.Lines.first_tip_not_contact
#print axioms LinIsing.UISDC.Lines.first_tip_not_contact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.first_tip_not_contact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.high_interior_positive"
#check @LinIsing.UISDC.Lines.high_interior_positive
#print axioms LinIsing.UISDC.Lines.high_interior_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.high_interior_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.high_slice_frontier"
#check @LinIsing.UISDC.Lines.high_slice_frontier
#print axioms LinIsing.UISDC.Lines.high_slice_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.high_slice_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.high_slice_star"
#check @LinIsing.UISDC.Lines.high_slice_star
#print axioms LinIsing.UISDC.Lines.high_slice_star
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.high_slice_star"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.high_tips"
#check @LinIsing.UISDC.Lines.high_tips
#print axioms LinIsing.UISDC.Lines.high_tips
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.high_tips"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.joukowski_on_line"
#check @LinIsing.UISDC.Lines.joukowski_on_line
#print axioms LinIsing.UISDC.Lines.joukowski_on_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.joukowski_on_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.line_edge_derivative"
#check @LinIsing.UISDC.Lines.line_edge_derivative
#print axioms LinIsing.UISDC.Lines.line_edge_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.line_edge_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.line_ratio_derivative"
#check @LinIsing.UISDC.Lines.line_ratio_derivative
#print axioms LinIsing.UISDC.Lines.line_ratio_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.line_ratio_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.line_transverse_bound"
#check @LinIsing.UISDC.Lines.line_transverse_bound
#print axioms LinIsing.UISDC.Lines.line_transverse_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.line_transverse_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.locally_finite_contact_heights"
#check @LinIsing.UISDC.Lines.locally_finite_contact_heights
#print axioms LinIsing.UISDC.Lines.locally_finite_contact_heights
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.locally_finite_contact_heights"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.locally_isolated_contacts"
#check @LinIsing.UISDC.Lines.locally_isolated_contacts
#print axioms LinIsing.UISDC.Lines.locally_isolated_contacts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.locally_isolated_contacts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.low_half_plane"
#check @LinIsing.UISDC.Lines.low_half_plane
#print axioms LinIsing.UISDC.Lines.low_half_plane
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.low_half_plane"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.low_profile_bounds"
#check @LinIsing.UISDC.Lines.low_profile_bounds
#print axioms LinIsing.UISDC.Lines.low_profile_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.low_profile_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.low_slice_frontier"
#check @LinIsing.UISDC.Lines.low_slice_frontier
#print axioms LinIsing.UISDC.Lines.low_slice_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.low_slice_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.manuscript_prescribed_edges"
#check @LinIsing.UISDC.Lines.manuscript_prescribed_edges
#print axioms LinIsing.UISDC.Lines.manuscript_prescribed_edges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.manuscript_prescribed_edges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.physical_line_strict"
#check @LinIsing.UISDC.Lines.physical_line_strict
#print axioms LinIsing.UISDC.Lines.physical_line_strict
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.physical_line_strict"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.physical_slice_frontier_chart"
#check @LinIsing.UISDC.Lines.physical_slice_frontier_chart
#print axioms LinIsing.UISDC.Lines.physical_slice_frontier_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.physical_slice_frontier_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.prescribed_prime_boundary"
#check @LinIsing.UISDC.Lines.prescribed_prime_boundary
#print axioms LinIsing.UISDC.Lines.prescribed_prime_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.prescribed_prime_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.regular_line_dense"
#check @LinIsing.UISDC.Lines.regular_line_dense
#print axioms LinIsing.UISDC.Lines.regular_line_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.regular_line_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.regular_line_prime_chart"
#check @LinIsing.UISDC.Lines.regular_line_prime_chart
#print axioms LinIsing.UISDC.Lines.regular_line_prime_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.regular_line_prime_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.regular_off_contacts"
#check @LinIsing.UISDC.Lines.regular_off_contacts
#print axioms LinIsing.UISDC.Lines.regular_off_contacts
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.regular_off_contacts"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.same_line_prime_values"
#check @LinIsing.UISDC.Lines.same_line_prime_values
#print axioms LinIsing.UISDC.Lines.same_line_prime_values
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.same_line_prime_values"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.signed_inverse_real"
#check @LinIsing.UISDC.Lines.signed_inverse_real
#print axioms LinIsing.UISDC.Lines.signed_inverse_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.signed_inverse_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.signed_profiles_analytic"
#check @LinIsing.UISDC.Lines.signed_profiles_analytic
#print axioms LinIsing.UISDC.Lines.signed_profiles_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.signed_profiles_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.slice_interior"
#check @LinIsing.UISDC.Lines.slice_interior
#print axioms LinIsing.UISDC.Lines.slice_interior
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.slice_interior"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.slice_topology"
#check @LinIsing.UISDC.Lines.slice_topology
#print axioms LinIsing.UISDC.Lines.slice_topology
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.slice_topology"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.tip_limits"
#check @LinIsing.UISDC.Lines.tip_limits
#print axioms LinIsing.UISDC.Lines.tip_limits
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.tip_limits"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Lines.unit_angular_norm"
#check @LinIsing.UISDC.Lines.unit_angular_norm
#print axioms LinIsing.UISDC.Lines.unit_angular_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Lines.unit_angular_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.cutoff_representative"
#check @LinIsing.UISDC.LocalPeriod.cutoff_representative
#print axioms LinIsing.UISDC.LocalPeriod.cutoff_representative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.cutoff_representative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.exists_analytic_scalar_root"
#check @LinIsing.UISDC.LocalPeriod.exists_analytic_scalar_root
#print axioms LinIsing.UISDC.LocalPeriod.exists_analytic_scalar_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.exists_analytic_scalar_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.expansion_axis"
#check @LinIsing.UISDC.LocalPeriod.expansion_axis
#print axioms LinIsing.UISDC.LocalPeriod.expansion_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.expansion_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.factored_denominator"
#check @LinIsing.UISDC.LocalPeriod.factored_denominator
#print axioms LinIsing.UISDC.LocalPeriod.factored_denominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.factored_denominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.implicit_quadratic_pole"
#check @LinIsing.UISDC.LocalPeriod.implicit_quadratic_pole
#print axioms LinIsing.UISDC.LocalPeriod.implicit_quadratic_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.implicit_quadratic_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.literal_gaussian_value"
#check @LinIsing.UISDC.LocalPeriod.literal_gaussian_value
#print axioms LinIsing.UISDC.LocalPeriod.literal_gaussian_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.literal_gaussian_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.literal_period_value"
#check @LinIsing.UISDC.LocalPeriod.literal_period_value
#print axioms LinIsing.UISDC.LocalPeriod.literal_period_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.literal_period_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.manuscript_local_period"
#check @LinIsing.UISDC.LocalPeriod.manuscript_local_period
#print axioms LinIsing.UISDC.LocalPeriod.manuscript_local_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.manuscript_local_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.quadratic_bound"
#check @LinIsing.UISDC.LocalPeriod.quadratic_bound
#print axioms LinIsing.UISDC.LocalPeriod.quadratic_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.quadratic_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.quadratic_real"
#check @LinIsing.UISDC.LocalPeriod.quadratic_real
#print axioms LinIsing.UISDC.LocalPeriod.quadratic_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.quadratic_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.LocalPeriod.representative_periods"
#check @LinIsing.UISDC.LocalPeriod.representative_periods
#print axioms LinIsing.UISDC.LocalPeriod.representative_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.LocalPeriod.representative_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.all_jets_of_sided_equality"
#check @LinIsing.UISDC.Negative.Transport.all_jets_of_sided_equality
#print axioms LinIsing.UISDC.Negative.Transport.all_jets_of_sided_equality
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.all_jets_of_sided_equality"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.analytic_coordinate_exact"
#check @LinIsing.UISDC.Negative.Transport.analytic_coordinate_exact
#print axioms LinIsing.UISDC.Negative.Transport.analytic_coordinate_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.analytic_coordinate_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.analytic_extension_test"
#check @LinIsing.UISDC.Negative.Transport.analytic_extension_test
#print axioms LinIsing.UISDC.Negative.Transport.analytic_extension_test
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.analytic_extension_test"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.analytic_target_of_local_coordinate"
#check @LinIsing.UISDC.Negative.Transport.analytic_target_of_local_coordinate
#print axioms LinIsing.UISDC.Negative.Transport.analytic_target_of_local_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.analytic_target_of_local_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.analytic_unit_exact"
#check @LinIsing.UISDC.Negative.Transport.analytic_unit_exact
#print axioms LinIsing.UISDC.Negative.Transport.analytic_unit_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.analytic_unit_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.cauchyProduct_analyticTaylorCoefficient"
#check @LinIsing.UISDC.Negative.Transport.cauchyProduct_analyticTaylorCoefficient
#print axioms LinIsing.UISDC.Negative.Transport.cauchyProduct_analyticTaylorCoefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.cauchyProduct_analyticTaylorCoefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.cauchyProduct_analytic_inverse"
#check @LinIsing.UISDC.Negative.Transport.cauchyProduct_analytic_inverse
#print axioms LinIsing.UISDC.Negative.Transport.cauchyProduct_analytic_inverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.cauchyProduct_analytic_inverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.coefficient_initial_segment_envelope"
#check @LinIsing.UISDC.Negative.Transport.coefficient_initial_segment_envelope
#print axioms LinIsing.UISDC.Negative.Transport.coefficient_initial_segment_envelope
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.coefficient_initial_segment_envelope"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.coefficient_on_shrinking_disk"
#check @LinIsing.UISDC.Negative.Transport.coefficient_on_shrinking_disk
#print axioms LinIsing.UISDC.Negative.Transport.coefficient_on_shrinking_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.coefficient_on_shrinking_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.collar_half_limits"
#check @LinIsing.UISDC.Negative.Transport.collar_half_limits
#print axioms LinIsing.UISDC.Negative.Transport.collar_half_limits
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.collar_half_limits"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.composeCoefficients_analytic"
#check @LinIsing.UISDC.Negative.Transport.composeCoefficients_analytic
#print axioms LinIsing.UISDC.Negative.Transport.composeCoefficients_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.composeCoefficients_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.composeCoefficients_inverse"
#check @LinIsing.UISDC.Negative.Transport.composeCoefficients_inverse
#print axioms LinIsing.UISDC.Negative.Transport.composeCoefficients_inverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.composeCoefficients_inverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.coordinate_upper"
#check @LinIsing.UISDC.Negative.Transport.coordinate_upper
#print axioms LinIsing.UISDC.Negative.Transport.coordinate_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.coordinate_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.curve_family_admissible"
#check @LinIsing.UISDC.Negative.Transport.curve_family_admissible
#print axioms LinIsing.UISDC.Negative.Transport.curve_family_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.curve_family_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.curve_produces_family"
#check @LinIsing.UISDC.Negative.Transport.curve_produces_family
#print axioms LinIsing.UISDC.Negative.Transport.curve_produces_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.curve_produces_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.edge_energy_coordinate"
#check @LinIsing.UISDC.Negative.Transport.edge_energy_coordinate
#print axioms LinIsing.UISDC.Negative.Transport.edge_energy_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.edge_energy_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.energy_field_slice_indicator"
#check @LinIsing.UISDC.Negative.Transport.energy_field_slice_indicator
#print axioms LinIsing.UISDC.Negative.Transport.energy_field_slice_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.energy_field_slice_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.full_reduced_coupling_indicator"
#check @LinIsing.UISDC.Negative.Transport.full_reduced_coupling_indicator
#print axioms LinIsing.UISDC.Negative.Transport.full_reduced_coupling_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.full_reduced_coupling_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.global_odd_from_angular_site"
#check @LinIsing.UISDC.Negative.Transport.global_odd_from_angular_site
#print axioms LinIsing.UISDC.Negative.Transport.global_odd_from_angular_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.global_odd_from_angular_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.graph_of_physical_coordinate"
#check @LinIsing.UISDC.Negative.Transport.graph_of_physical_coordinate
#print axioms LinIsing.UISDC.Negative.Transport.graph_of_physical_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.graph_of_physical_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.high_radicand_regular"
#check @LinIsing.UISDC.Negative.Transport.high_radicand_regular
#print axioms LinIsing.UISDC.Negative.Transport.high_radicand_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.high_radicand_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.jetAt_add"
#check @LinIsing.UISDC.Negative.Transport.jetAt_add
#print axioms LinIsing.UISDC.Negative.Transport.jetAt_add
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.jetAt_add"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.jetAt_comp"
#check @LinIsing.UISDC.Negative.Transport.jetAt_comp
#print axioms LinIsing.UISDC.Negative.Transport.jetAt_comp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.jetAt_comp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.jetAt_mul"
#check @LinIsing.UISDC.Negative.Transport.jetAt_mul
#print axioms LinIsing.UISDC.Negative.Transport.jetAt_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.jetAt_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.logarithm_in_angular_coefficient"
#check @LinIsing.UISDC.Negative.Transport.logarithm_in_angular_coefficient
#print axioms LinIsing.UISDC.Negative.Transport.logarithm_in_angular_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.logarithm_in_angular_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.manuscript_analytic_transport"
#check @LinIsing.UISDC.Negative.Transport.manuscript_analytic_transport
#print axioms LinIsing.UISDC.Negative.Transport.manuscript_analytic_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.manuscript_analytic_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.manuscript_real_analytic_transport"
#check @LinIsing.UISDC.Negative.Transport.manuscript_real_analytic_transport
#print axioms LinIsing.UISDC.Negative.Transport.manuscript_real_analytic_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.manuscript_real_analytic_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.negative_family_side"
#check @LinIsing.UISDC.Negative.Transport.negative_family_side
#print axioms LinIsing.UISDC.Negative.Transport.negative_family_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.negative_family_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.negative_particle_coupling_energy"
#check @LinIsing.UISDC.Negative.Transport.negative_particle_coupling_energy
#print axioms LinIsing.UISDC.Negative.Transport.negative_particle_coupling_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.negative_particle_coupling_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.nonramified_coordinate"
#check @LinIsing.UISDC.Negative.Transport.nonramified_coordinate
#print axioms LinIsing.UISDC.Negative.Transport.nonramified_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.nonramified_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.odd_normalization_powers"
#check @LinIsing.UISDC.Negative.Transport.odd_normalization_powers
#print axioms LinIsing.UISDC.Negative.Transport.odd_normalization_powers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.odd_normalization_powers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_coordinate_analytics"
#check @LinIsing.UISDC.Negative.Transport.physical_coordinate_analytics
#print axioms LinIsing.UISDC.Negative.Transport.physical_coordinate_analytics
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_coordinate_analytics"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_coupling_indicator"
#check @LinIsing.UISDC.Negative.Transport.physical_coupling_indicator
#print axioms LinIsing.UISDC.Negative.Transport.physical_coupling_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_coupling_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_curve_obstruction"
#check @LinIsing.UISDC.Negative.Transport.physical_curve_obstruction
#print axioms LinIsing.UISDC.Negative.Transport.physical_curve_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_curve_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_high_unit"
#check @LinIsing.UISDC.Negative.Transport.physical_high_unit
#print axioms LinIsing.UISDC.Negative.Transport.physical_high_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_high_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_negative_half_side"
#check @LinIsing.UISDC.Negative.Transport.physical_negative_half_side
#print axioms LinIsing.UISDC.Negative.Transport.physical_negative_half_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_negative_half_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.physical_transport"
#check @LinIsing.UISDC.Negative.Transport.physical_transport
#print axioms LinIsing.UISDC.Negative.Transport.physical_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.physical_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.preimage_side_neBot"
#check @LinIsing.UISDC.Negative.Transport.preimage_side_neBot
#print axioms LinIsing.UISDC.Negative.Transport.preimage_side_neBot
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.preimage_side_neBot"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.product_upper"
#check @LinIsing.UISDC.Negative.Transport.product_upper
#print axioms LinIsing.UISDC.Negative.Transport.product_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.product_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.real_limsup_eq_of_indicator_eq"
#check @LinIsing.UISDC.Negative.Transport.real_limsup_eq_of_indicator_eq
#print axioms LinIsing.UISDC.Negative.Transport.real_limsup_eq_of_indicator_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.real_limsup_eq_of_indicator_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.sided_analytic_composition"
#check @LinIsing.UISDC.Negative.Transport.sided_analytic_composition
#print axioms LinIsing.UISDC.Negative.Transport.sided_analytic_composition
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.sided_analytic_composition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.sided_physical_normalization"
#check @LinIsing.UISDC.Negative.Transport.sided_physical_normalization
#print axioms LinIsing.UISDC.Negative.Transport.sided_physical_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.sided_physical_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.singleton_admissible"
#check @LinIsing.UISDC.Negative.Transport.singleton_admissible
#print axioms LinIsing.UISDC.Negative.Transport.singleton_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.singleton_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.singleton_odd_series"
#check @LinIsing.UISDC.Negative.Transport.singleton_odd_series
#print axioms LinIsing.UISDC.Negative.Transport.singleton_odd_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.singleton_odd_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.sum_coupling_from_angular_sites"
#check @LinIsing.UISDC.Negative.Transport.sum_coupling_from_angular_sites
#print axioms LinIsing.UISDC.Negative.Transport.sum_coupling_from_angular_sites
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.sum_coupling_from_angular_sites"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.transfer_sided_obstruction"
#check @LinIsing.UISDC.Negative.Transport.transfer_sided_obstruction
#print axioms LinIsing.UISDC.Negative.Transport.transfer_sided_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.transfer_sided_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.transport_indicator_combined"
#check @LinIsing.UISDC.Negative.Transport.transport_indicator_combined
#print axioms LinIsing.UISDC.Negative.Transport.transport_indicator_combined
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.transport_indicator_combined"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.truncation_disk_bound"
#check @LinIsing.UISDC.Negative.Transport.truncation_disk_bound
#print axioms LinIsing.UISDC.Negative.Transport.truncation_disk_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.truncation_disk_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.whole_side_jets_of_collar"
#check @LinIsing.UISDC.Negative.Transport.whole_side_jets_of_collar
#print axioms LinIsing.UISDC.Negative.Transport.whole_side_jets_of_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.whole_side_jets_of_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.Transport.zero_radius_of_positive_indicator"
#check @LinIsing.UISDC.Negative.Transport.zero_radius_of_positive_indicator
#print axioms LinIsing.UISDC.Negative.Transport.zero_radius_of_positive_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.Transport.zero_radius_of_positive_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.WindingSeries.actual_correction_series"
#check @LinIsing.UISDC.Negative.WindingSeries.actual_correction_series
#print axioms LinIsing.UISDC.Negative.WindingSeries.actual_correction_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.WindingSeries.actual_correction_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series"
#check @LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series
#print axioms LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_beta_tail_small"
#check @LinIsing.UISDC.Negative.actual_beta_tail_small
#print axioms LinIsing.UISDC.Negative.actual_beta_tail_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_beta_tail_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_middle_winding_pair"
#check @LinIsing.UISDC.Negative.actual_middle_winding_pair
#print axioms LinIsing.UISDC.Negative.actual_middle_winding_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_middle_winding_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_nonresonant_kernel"
#check @LinIsing.UISDC.Negative.actual_nonresonant_kernel
#print axioms LinIsing.UISDC.Negative.actual_nonresonant_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_nonresonant_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_odd_particle_jet_sum"
#check @LinIsing.UISDC.Negative.actual_odd_particle_jet_sum
#print axioms LinIsing.UISDC.Negative.actual_odd_particle_jet_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_odd_particle_jet_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_odd_torus_term"
#check @LinIsing.UISDC.Negative.actual_odd_torus_term
#print axioms LinIsing.UISDC.Negative.actual_odd_torus_term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_odd_torus_term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_pole_region_formula"
#check @LinIsing.UISDC.Negative.actual_pole_region_formula
#print axioms LinIsing.UISDC.Negative.actual_pole_region_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_pole_region_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_shortest_winding"
#check @LinIsing.UISDC.Negative.actual_shortest_winding
#print axioms LinIsing.UISDC.Negative.actual_shortest_winding
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_shortest_winding"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.actual_winding_reflection"
#check @LinIsing.UISDC.Negative.actual_winding_reflection
#print axioms LinIsing.UISDC.Negative.actual_winding_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.actual_winding_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_index_majorant_log"
#check @LinIsing.UISDC.Negative.all_index_majorant_log
#print axioms LinIsing.UISDC.Negative.all_index_majorant_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_index_majorant_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_index_physical_bound"
#check @LinIsing.UISDC.Negative.all_index_physical_bound
#print axioms LinIsing.UISDC.Negative.all_index_physical_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_index_physical_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_inward_angular_roots"
#check @LinIsing.UISDC.Negative.all_inward_angular_roots
#print axioms LinIsing.UISDC.Negative.all_inward_angular_roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_inward_angular_roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_middle_models_upper"
#check @LinIsing.UISDC.Negative.all_middle_models_upper
#print axioms LinIsing.UISDC.Negative.all_middle_models_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_middle_models_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_middle_orders_eventually"
#check @LinIsing.UISDC.Negative.all_middle_orders_eventually
#print axioms LinIsing.UISDC.Negative.all_middle_orders_eventually
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_middle_orders_eventually"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_other_physical_model_mass"
#check @LinIsing.UISDC.Negative.all_other_physical_model_mass
#print axioms LinIsing.UISDC.Negative.all_other_physical_model_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_other_physical_model_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_other_physical_model_mass_window"
#check @LinIsing.UISDC.Negative.all_other_physical_model_mass_window
#print axioms LinIsing.UISDC.Negative.all_other_physical_model_mass_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_other_physical_model_mass_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.all_windings_partition"
#check @LinIsing.UISDC.Negative.all_windings_partition
#print axioms LinIsing.UISDC.Negative.all_windings_partition
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.all_windings_partition"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.analytic_phase_uniform_estimates"
#check @LinIsing.UISDC.Negative.analytic_phase_uniform_estimates
#print axioms LinIsing.UISDC.Negative.analytic_phase_uniform_estimates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.analytic_phase_uniform_estimates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.analytic_remainder_discard"
#check @LinIsing.UISDC.Negative.analytic_remainder_discard
#print axioms LinIsing.UISDC.Negative.analytic_remainder_discard
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.analytic_remainder_discard"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.analytic_selected_root"
#check @LinIsing.UISDC.Negative.analytic_selected_root
#print axioms LinIsing.UISDC.Negative.analytic_selected_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.analytic_selected_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.angular_cube_volume"
#check @LinIsing.UISDC.Negative.angular_cube_volume
#print axioms LinIsing.UISDC.Negative.angular_cube_volume
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.angular_cube_volume"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.angular_exp_perturbation"
#check @LinIsing.UISDC.Negative.angular_exp_perturbation
#print axioms LinIsing.UISDC.Negative.angular_exp_perturbation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.angular_exp_perturbation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.angular_jet_disk_estimate"
#check @LinIsing.UISDC.Negative.angular_jet_disk_estimate
#print axioms LinIsing.UISDC.Negative.angular_jet_disk_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.angular_jet_disk_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.angular_log_estimate"
#check @LinIsing.UISDC.Negative.angular_log_estimate
#print axioms LinIsing.UISDC.Negative.angular_log_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.angular_log_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.angular_product_logs"
#check @LinIsing.UISDC.Negative.angular_product_logs
#print axioms LinIsing.UISDC.Negative.angular_product_logs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.angular_product_logs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.at_prescribed_coth"
#check @LinIsing.UISDC.Negative.at_prescribed_coth
#print axioms LinIsing.UISDC.Negative.at_prescribed_coth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.at_prescribed_coth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.auxiliary_cauchy"
#check @LinIsing.UISDC.Negative.auxiliary_cauchy
#print axioms LinIsing.UISDC.Negative.auxiliary_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.auxiliary_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.auxiliary_differentiable"
#check @LinIsing.UISDC.Negative.auxiliary_differentiable
#print axioms LinIsing.UISDC.Negative.auxiliary_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.auxiliary_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.auxiliary_particle_uniform_sum"
#check @LinIsing.UISDC.Negative.auxiliary_particle_uniform_sum
#print axioms LinIsing.UISDC.Negative.auxiliary_particle_uniform_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.auxiliary_particle_uniform_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.beta_branch_positive_scale"
#check @LinIsing.UISDC.Negative.beta_branch_positive_scale
#print axioms LinIsing.UISDC.Negative.beta_branch_positive_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.beta_branch_positive_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.beta_joint_factor"
#check @LinIsing.UISDC.Negative.beta_joint_factor
#print axioms LinIsing.UISDC.Negative.beta_joint_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.beta_joint_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.beta_joint_one"
#check @LinIsing.UISDC.Negative.beta_joint_one
#print axioms LinIsing.UISDC.Negative.beta_joint_one
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.beta_joint_one"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.bounded_disk_coefficient"
#check @LinIsing.UISDC.Negative.bounded_disk_coefficient
#print axioms LinIsing.UISDC.Negative.bounded_disk_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.bounded_disk_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.canonical_rough_pole"
#check @LinIsing.UISDC.Negative.canonical_rough_pole
#print axioms LinIsing.UISDC.Negative.canonical_rough_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.canonical_rough_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.center_divided_weight"
#check @LinIsing.UISDC.Negative.center_divided_weight
#print axioms LinIsing.UISDC.Negative.center_divided_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.center_divided_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.center_gamma_jet"
#check @LinIsing.UISDC.Negative.center_gamma_jet
#print axioms LinIsing.UISDC.Negative.center_gamma_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.center_gamma_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.centeredPhaseAverage_deriv_close"
#check @LinIsing.UISDC.Negative.centeredPhaseAverage_deriv_close
#print axioms LinIsing.UISDC.Negative.centeredPhaseAverage_deriv_close
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.centeredPhaseAverage_deriv_close"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.centeredPhaseAverage_quadratic_bound"
#check @LinIsing.UISDC.Negative.centeredPhaseAverage_quadratic_bound
#print axioms LinIsing.UISDC.Negative.centeredPhaseAverage_quadratic_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.centeredPhaseAverage_quadratic_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.chart_pole_torus_measurable"
#check @LinIsing.UISDC.Negative.chart_pole_torus_measurable
#print axioms LinIsing.UISDC.Negative.chart_pole_torus_measurable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.chart_pole_torus_measurable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_averaged_phase_derivative"
#check @LinIsing.UISDC.Negative.common_averaged_phase_derivative
#print axioms LinIsing.UISDC.Negative.common_averaged_phase_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_averaged_phase_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_box_calculus"
#check @LinIsing.UISDC.Negative.common_box_calculus
#print axioms LinIsing.UISDC.Negative.common_box_calculus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_box_calculus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_center_jets"
#check @LinIsing.UISDC.Negative.common_center_jets
#print axioms LinIsing.UISDC.Negative.common_center_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_center_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_even_angular_jets"
#check @LinIsing.UISDC.Negative.common_even_angular_jets
#print axioms LinIsing.UISDC.Negative.common_even_angular_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_even_angular_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_even_phase_variation"
#check @LinIsing.UISDC.Negative.common_even_phase_variation
#print axioms LinIsing.UISDC.Negative.common_even_phase_variation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_even_phase_variation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_full_phase_expansion"
#check @LinIsing.UISDC.Negative.common_full_phase_expansion
#print axioms LinIsing.UISDC.Negative.common_full_phase_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_full_phase_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_holomorphic_pole"
#check @LinIsing.UISDC.Negative.common_holomorphic_pole
#print axioms LinIsing.UISDC.Negative.common_holomorphic_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_holomorphic_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_moving_pole"
#check @LinIsing.UISDC.Negative.common_moving_pole
#print axioms LinIsing.UISDC.Negative.common_moving_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_moving_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_phase_derivative_ratio"
#check @LinIsing.UISDC.Negative.common_phase_derivative_ratio
#print axioms LinIsing.UISDC.Negative.common_phase_derivative_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_phase_derivative_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_phase_scalar_estimates"
#check @LinIsing.UISDC.Negative.common_phase_scalar_estimates
#print axioms LinIsing.UISDC.Negative.common_phase_scalar_estimates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_phase_scalar_estimates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_angular_log"
#check @LinIsing.UISDC.Negative.common_physical_angular_log
#print axioms LinIsing.UISDC.Negative.common_physical_angular_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_angular_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_anisotropy_log"
#check @LinIsing.UISDC.Negative.common_physical_anisotropy_log
#print axioms LinIsing.UISDC.Negative.common_physical_anisotropy_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_anisotropy_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_center_residue"
#check @LinIsing.UISDC.Negative.common_physical_center_residue
#print axioms LinIsing.UISDC.Negative.common_physical_center_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_center_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_derivative_log"
#check @LinIsing.UISDC.Negative.common_physical_derivative_log
#print axioms LinIsing.UISDC.Negative.common_physical_derivative_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_derivative_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_moving_density"
#check @LinIsing.UISDC.Negative.common_physical_moving_density
#print axioms LinIsing.UISDC.Negative.common_physical_moving_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_moving_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_phase_moment"
#check @LinIsing.UISDC.Negative.common_physical_phase_moment
#print axioms LinIsing.UISDC.Negative.common_physical_phase_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_phase_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_physical_residue_log"
#check @LinIsing.UISDC.Negative.common_physical_residue_log
#print axioms LinIsing.UISDC.Negative.common_physical_residue_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_physical_residue_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_sharp_moving_pole"
#check @LinIsing.UISDC.Negative.common_sharp_moving_pole
#print axioms LinIsing.UISDC.Negative.common_sharp_moving_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_sharp_moving_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.common_weighted_taylor"
#check @LinIsing.UISDC.Negative.common_weighted_taylor
#print axioms LinIsing.UISDC.Negative.common_weighted_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.common_weighted_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.compact_chart_imaginary_margin"
#check @LinIsing.UISDC.Negative.compact_chart_imaginary_margin
#print axioms LinIsing.UISDC.Negative.compact_chart_imaginary_margin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.compact_chart_imaginary_margin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.compact_neutral_model_upper"
#check @LinIsing.UISDC.Negative.compact_neutral_model_upper
#print axioms LinIsing.UISDC.Negative.compact_neutral_model_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.compact_neutral_model_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.compact_parameter_jet_upper"
#check @LinIsing.UISDC.Negative.compact_parameter_jet_upper
#print axioms LinIsing.UISDC.Negative.compact_parameter_jet_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.compact_parameter_jet_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.compact_physical_jet_upper"
#check @LinIsing.UISDC.Negative.compact_physical_jet_upper
#print axioms LinIsing.UISDC.Negative.compact_physical_jet_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.compact_physical_jet_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.compact_winding_moduli"
#check @LinIsing.UISDC.Negative.compact_winding_moduli
#print axioms LinIsing.UISDC.Negative.compact_winding_moduli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.compact_winding_moduli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.complete_integrand_eq_weight"
#check @LinIsing.UISDC.Negative.complete_integrand_eq_weight
#print axioms LinIsing.UISDC.Negative.complete_integrand_eq_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.complete_integrand_eq_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.complete_jet_on_prescribed_sequence"
#check @LinIsing.UISDC.Negative.complete_jet_on_prescribed_sequence
#print axioms LinIsing.UISDC.Negative.complete_jet_on_prescribed_sequence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.complete_jet_on_prescribed_sequence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.component_forces_zero_type"
#check @LinIsing.UISDC.Negative.component_forces_zero_type
#print axioms LinIsing.UISDC.Negative.component_forces_zero_type
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.component_forces_zero_type"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.density_gaussian_log"
#check @LinIsing.UISDC.Negative.density_gaussian_log
#print axioms LinIsing.UISDC.Negative.density_gaussian_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.density_gaussian_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.discard_exponents"
#check @LinIsing.UISDC.Negative.discard_exponents
#print axioms LinIsing.UISDC.Negative.discard_exponents
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.discard_exponents"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.discarded_relative_to_selected"
#check @LinIsing.UISDC.Negative.discarded_relative_to_selected
#print axioms LinIsing.UISDC.Negative.discarded_relative_to_selected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.discarded_relative_to_selected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.discarded_sum_bound"
#check @LinIsing.UISDC.Negative.discarded_sum_bound
#print axioms LinIsing.UISDC.Negative.discarded_sum_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.discarded_sum_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.doubled_gaussian_scale"
#check @LinIsing.UISDC.Negative.doubled_gaussian_scale
#print axioms LinIsing.UISDC.Negative.doubled_gaussian_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.doubled_gaussian_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.doubled_physical_beta_model"
#check @LinIsing.UISDC.Negative.doubled_physical_beta_model
#print axioms LinIsing.UISDC.Negative.doubled_physical_beta_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.doubled_physical_beta_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.factorial_product_stirling"
#check @LinIsing.UISDC.Negative.factorial_product_stirling
#print axioms LinIsing.UISDC.Negative.factorial_product_stirling
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.factorial_product_stirling"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.first_two_winding_integrals"
#check @LinIsing.UISDC.Negative.first_two_winding_integrals
#print axioms LinIsing.UISDC.Negative.first_two_winding_integrals
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.first_two_winding_integrals"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.fixed_free_integral_holomorphic"
#check @LinIsing.UISDC.Negative.fixed_free_integral_holomorphic
#print axioms LinIsing.UISDC.Negative.fixed_free_integral_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.fixed_free_integral_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.free_integral_is_physical"
#check @LinIsing.UISDC.Negative.free_integral_is_physical
#print axioms LinIsing.UISDC.Negative.free_integral_is_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.free_integral_is_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.free_kernel_analytic_at_center"
#check @LinIsing.UISDC.Negative.free_kernel_analytic_at_center
#print axioms LinIsing.UISDC.Negative.free_kernel_analytic_at_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.free_kernel_analytic_at_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.free_kernel_is_physical"
#check @LinIsing.UISDC.Negative.free_kernel_is_physical
#print axioms LinIsing.UISDC.Negative.free_kernel_is_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.free_kernel_is_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.full_model_amplitude"
#check @LinIsing.UISDC.Negative.full_model_amplitude
#print axioms LinIsing.UISDC.Negative.full_model_amplitude
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.full_model_amplitude"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.full_prescribed_coefficient"
#check @LinIsing.UISDC.Negative.full_prescribed_coefficient
#print axioms LinIsing.UISDC.Negative.full_prescribed_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.full_prescribed_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.gamma_particle_model_midpoint"
#check @LinIsing.UISDC.Negative.gamma_particle_model_midpoint
#print axioms LinIsing.UISDC.Negative.gamma_particle_model_midpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.gamma_particle_model_midpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.gaussian_on_coefficient_range"
#check @LinIsing.UISDC.Negative.gaussian_on_coefficient_range
#print axioms LinIsing.UISDC.Negative.gaussian_on_coefficient_range
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.gaussian_on_coefficient_range"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.half_gaussian_maximum"
#check @LinIsing.UISDC.Negative.half_gaussian_maximum
#print axioms LinIsing.UISDC.Negative.half_gaussian_maximum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.half_gaussian_maximum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.hessian_close_uniform"
#check @LinIsing.UISDC.Negative.hessian_close_uniform
#print axioms LinIsing.UISDC.Negative.hessian_close_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.hessian_close_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.hessian_real_bounds"
#check @LinIsing.UISDC.Negative.hessian_real_bounds
#print axioms LinIsing.UISDC.Negative.hessian_real_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.hessian_real_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.higher_winding_log_margin"
#check @LinIsing.UISDC.Negative.higher_winding_log_margin
#print axioms LinIsing.UISDC.Negative.higher_winding_log_margin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.higher_winding_log_margin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.independentHalfTurn_preserving"
#check @LinIsing.UISDC.Negative.independentHalfTurn_preserving
#print axioms LinIsing.UISDC.Negative.independentHalfTurn_preserving
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.independentHalfTurn_preserving"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.integer_gamma_cost"
#check @LinIsing.UISDC.Negative.integer_gamma_cost
#print axioms LinIsing.UISDC.Negative.integer_gamma_cost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.integer_gamma_cost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.integral_all_coefficients"
#check @LinIsing.UISDC.Negative.integral_all_coefficients
#print axioms LinIsing.UISDC.Negative.integral_all_coefficients
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.integral_all_coefficients"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.left_grid_chain"
#check @LinIsing.UISDC.Negative.left_grid_chain
#print axioms LinIsing.UISDC.Negative.left_grid_chain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.left_grid_chain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.left_midpoint_loss"
#check @LinIsing.UISDC.Negative.left_midpoint_loss
#print axioms LinIsing.UISDC.Negative.left_midpoint_loss
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.left_midpoint_loss"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.linear_rouche"
#check @LinIsing.UISDC.Negative.linear_rouche
#print axioms LinIsing.UISDC.Negative.linear_rouche
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.linear_rouche"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.local_inward_angular_disk"
#check @LinIsing.UISDC.Negative.local_inward_angular_disk
#print axioms LinIsing.UISDC.Negative.local_inward_angular_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.local_inward_angular_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.log_gamma_shift"
#check @LinIsing.UISDC.Negative.log_gamma_shift
#print axioms LinIsing.UISDC.Negative.log_gamma_shift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.log_gamma_shift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.loss_moment_bounds"
#check @LinIsing.UISDC.Negative.loss_moment_bounds
#print axioms LinIsing.UISDC.Negative.loss_moment_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.loss_moment_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.matched_winding_densities"
#check @LinIsing.UISDC.Negative.matched_winding_densities
#print axioms LinIsing.UISDC.Negative.matched_winding_densities
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.matched_winding_densities"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.middle_window_scales"
#check @LinIsing.UISDC.Negative.middle_window_scales
#print axioms LinIsing.UISDC.Negative.middle_window_scales
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.middle_window_scales"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.moving_pole_taylor_bound"
#check @LinIsing.UISDC.Negative.moving_pole_taylor_bound
#print axioms LinIsing.UISDC.Negative.moving_pole_taylor_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.moving_pole_taylor_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.negative_real_ray_enters"
#check @LinIsing.UISDC.Negative.negative_real_ray_enters
#print axioms LinIsing.UISDC.Negative.negative_real_ray_enters
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.negative_real_ray_enters"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.negative_winding_angles"
#check @LinIsing.UISDC.Negative.negative_winding_angles
#print axioms LinIsing.UISDC.Negative.negative_winding_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.negative_winding_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.neutral_expansion_cost"
#check @LinIsing.UISDC.Negative.neutral_expansion_cost
#print axioms LinIsing.UISDC.Negative.neutral_expansion_cost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.neutral_expansion_cost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.neutral_log_expansion"
#check @LinIsing.UISDC.Negative.neutral_log_expansion
#print axioms LinIsing.UISDC.Negative.neutral_log_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.neutral_log_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.neutral_model_log_cost"
#check @LinIsing.UISDC.Negative.neutral_model_log_cost
#print axioms LinIsing.UISDC.Negative.neutral_model_log_cost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.neutral_model_log_cost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.neutral_winding_comparison"
#check @LinIsing.UISDC.Negative.neutral_winding_comparison
#print axioms LinIsing.UISDC.Negative.neutral_winding_comparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.neutral_winding_comparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.nonresonant_integer_distance"
#check @LinIsing.UISDC.Negative.nonresonant_integer_distance
#print axioms LinIsing.UISDC.Negative.nonresonant_integer_distance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.nonresonant_integer_distance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.normalization_norm"
#check @LinIsing.UISDC.Negative.normalization_norm
#print axioms LinIsing.UISDC.Negative.normalization_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.normalization_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.off_center_ratio_bound"
#check @LinIsing.UISDC.Negative.off_center_ratio_bound
#print axioms LinIsing.UISDC.Negative.off_center_ratio_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.off_center_ratio_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.only_selected_winding"
#check @LinIsing.UISDC.Negative.only_selected_winding
#print axioms LinIsing.UISDC.Negative.only_selected_winding
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.only_selected_winding"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.oriented_pole_coefficient"
#check @LinIsing.UISDC.Negative.oriented_pole_coefficient
#print axioms LinIsing.UISDC.Negative.oriented_pole_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.oriented_pole_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.original_pole_windings"
#check @LinIsing.UISDC.Negative.original_pole_windings
#print axioms LinIsing.UISDC.Negative.original_pole_windings
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.original_pole_windings"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.other_models_on_grid"
#check @LinIsing.UISDC.Negative.other_models_on_grid
#print axioms LinIsing.UISDC.Negative.other_models_on_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.other_models_on_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.paired_linear_cancellation"
#check @LinIsing.UISDC.Negative.paired_linear_cancellation
#print axioms LinIsing.UISDC.Negative.paired_linear_cancellation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.paired_linear_cancellation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.paired_log_residual"
#check @LinIsing.UISDC.Negative.paired_log_residual
#print axioms LinIsing.UISDC.Negative.paired_log_residual
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.paired_log_residual"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.parameter_series_differentiable"
#check @LinIsing.UISDC.Negative.parameter_series_differentiable
#print axioms LinIsing.UISDC.Negative.parameter_series_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.parameter_series_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.particle_parameter_jet_holomorphic"
#check @LinIsing.UISDC.Negative.particle_parameter_jet_holomorphic
#print axioms LinIsing.UISDC.Negative.particle_parameter_jet_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.particle_parameter_jet_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.phase_from_complex_loss"
#check @LinIsing.UISDC.Negative.phase_from_complex_loss
#print axioms LinIsing.UISDC.Negative.phase_from_complex_loss
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.phase_from_complex_loss"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_adjacent_model_midpoint"
#check @LinIsing.UISDC.Negative.physical_adjacent_model_midpoint
#print axioms LinIsing.UISDC.Negative.physical_adjacent_model_midpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_adjacent_model_midpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_all_j_individual"
#check @LinIsing.UISDC.Negative.physical_all_j_individual
#print axioms LinIsing.UISDC.Negative.physical_all_j_individual
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_all_j_individual"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_angular_log"
#check @LinIsing.UISDC.Negative.physical_angular_log
#print axioms LinIsing.UISDC.Negative.physical_angular_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_angular_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_angular_pair_limit"
#check @LinIsing.UISDC.Negative.physical_angular_pair_limit
#print axioms LinIsing.UISDC.Negative.physical_angular_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_angular_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_anisotropy_log"
#check @LinIsing.UISDC.Negative.physical_anisotropy_log
#print axioms LinIsing.UISDC.Negative.physical_anisotropy_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_anisotropy_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_auxiliary_particle_estimate"
#check @LinIsing.UISDC.Negative.physical_auxiliary_particle_estimate
#print axioms LinIsing.UISDC.Negative.physical_auxiliary_particle_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_auxiliary_particle_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_auxiliary_particle_series"
#check @LinIsing.UISDC.Negative.physical_auxiliary_particle_series
#print axioms LinIsing.UISDC.Negative.physical_auxiliary_particle_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_auxiliary_particle_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_beta_majorant_cost_uniform"
#check @LinIsing.UISDC.Negative.physical_beta_majorant_cost_uniform
#print axioms LinIsing.UISDC.Negative.physical_beta_majorant_cost_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_beta_majorant_cost_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_beta_ratio"
#check @LinIsing.UISDC.Negative.physical_beta_ratio
#print axioms LinIsing.UISDC.Negative.physical_beta_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_beta_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_beta_value"
#check @LinIsing.UISDC.Negative.physical_beta_value
#print axioms LinIsing.UISDC.Negative.physical_beta_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_beta_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_borel_pole_kernel"
#check @LinIsing.UISDC.Negative.physical_borel_pole_kernel
#print axioms LinIsing.UISDC.Negative.physical_borel_pole_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_borel_pole_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_boundary_jet_series"
#check @LinIsing.UISDC.Negative.physical_boundary_jet_series
#print axioms LinIsing.UISDC.Negative.physical_boundary_jet_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_boundary_jet_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_center_jets"
#check @LinIsing.UISDC.Negative.physical_center_jets
#print axioms LinIsing.UISDC.Negative.physical_center_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_center_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_center_residue"
#check @LinIsing.UISDC.Negative.physical_center_residue
#print axioms LinIsing.UISDC.Negative.physical_center_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_center_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_component_jet_bound"
#check @LinIsing.UISDC.Negative.physical_component_jet_bound
#print axioms LinIsing.UISDC.Negative.physical_component_jet_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_component_jet_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_derivative_log"
#check @LinIsing.UISDC.Negative.physical_derivative_log
#print axioms LinIsing.UISDC.Negative.physical_derivative_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_derivative_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_discarded_modes"
#check @LinIsing.UISDC.Negative.physical_discarded_modes
#print axioms LinIsing.UISDC.Negative.physical_discarded_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_discarded_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_far_kernel"
#check @LinIsing.UISDC.Negative.physical_far_kernel
#print axioms LinIsing.UISDC.Negative.physical_far_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_far_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_first_winding_beta"
#check @LinIsing.UISDC.Negative.physical_first_winding_beta
#print axioms LinIsing.UISDC.Negative.physical_first_winding_beta
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_first_winding_beta"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_first_winding_beta_cutoff"
#check @LinIsing.UISDC.Negative.physical_first_winding_beta_cutoff
#print axioms LinIsing.UISDC.Negative.physical_first_winding_beta_cutoff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_first_winding_beta_cutoff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_full_middle_estimate"
#check @LinIsing.UISDC.Negative.physical_full_middle_estimate
#print axioms LinIsing.UISDC.Negative.physical_full_middle_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_full_middle_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_full_pole_expansion"
#check @LinIsing.UISDC.Negative.physical_full_pole_expansion
#print axioms LinIsing.UISDC.Negative.physical_full_pole_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_full_pole_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_global_dispersion"
#check @LinIsing.UISDC.Negative.physical_global_dispersion
#print axioms LinIsing.UISDC.Negative.physical_global_dispersion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_global_dispersion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_higher_windings"
#check @LinIsing.UISDC.Negative.physical_higher_windings
#print axioms LinIsing.UISDC.Negative.physical_higher_windings
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_higher_windings"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_holomorphic_pole"
#check @LinIsing.UISDC.Negative.physical_holomorphic_pole
#print axioms LinIsing.UISDC.Negative.physical_holomorphic_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_holomorphic_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_indicator_individual"
#check @LinIsing.UISDC.Negative.physical_indicator_individual
#print axioms LinIsing.UISDC.Negative.physical_indicator_individual
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_indicator_individual"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_integrated_pole"
#check @LinIsing.UISDC.Negative.physical_integrated_pole
#print axioms LinIsing.UISDC.Negative.physical_integrated_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_integrated_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_inward_damping"
#check @LinIsing.UISDC.Negative.physical_inward_damping
#print axioms LinIsing.UISDC.Negative.physical_inward_damping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_inward_damping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_inward_disks"
#check @LinIsing.UISDC.Negative.physical_inward_disks
#print axioms LinIsing.UISDC.Negative.physical_inward_disks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_inward_disks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_inward_holomorphy"
#check @LinIsing.UISDC.Negative.physical_inward_holomorphy
#print axioms LinIsing.UISDC.Negative.physical_inward_holomorphy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_inward_holomorphy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_log_model"
#check @LinIsing.UISDC.Negative.physical_log_model
#print axioms LinIsing.UISDC.Negative.physical_log_model
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_log_model"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_model_eventually_ne_zero"
#check @LinIsing.UISDC.Negative.physical_model_eventually_ne_zero
#print axioms LinIsing.UISDC.Negative.physical_model_eventually_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_model_eventually_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_model_integer_identification"
#check @LinIsing.UISDC.Negative.physical_model_integer_identification
#print axioms LinIsing.UISDC.Negative.physical_model_integer_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_model_integer_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_model_real_part"
#check @LinIsing.UISDC.Negative.physical_model_real_part
#print axioms LinIsing.UISDC.Negative.physical_model_real_part
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_model_real_part"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_moving_density"
#check @LinIsing.UISDC.Negative.physical_moving_density
#print axioms LinIsing.UISDC.Negative.physical_moving_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_moving_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_moving_pole"
#check @LinIsing.UISDC.Negative.physical_moving_pole
#print axioms LinIsing.UISDC.Negative.physical_moving_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_moving_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_negative_gaussian"
#check @LinIsing.UISDC.Negative.physical_negative_gaussian
#print axioms LinIsing.UISDC.Negative.physical_negative_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_negative_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_negative_indicator"
#check @LinIsing.UISDC.Negative.physical_negative_indicator
#print axioms LinIsing.UISDC.Negative.physical_negative_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_negative_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_no_component_extension"
#check @LinIsing.UISDC.Negative.physical_no_component_extension
#print axioms LinIsing.UISDC.Negative.physical_no_component_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_no_component_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_parameter_series"
#check @LinIsing.UISDC.Negative.physical_parameter_series
#print axioms LinIsing.UISDC.Negative.physical_parameter_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_parameter_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_particle_angular_coefficients"
#check @LinIsing.UISDC.Negative.physical_particle_angular_coefficients
#print axioms LinIsing.UISDC.Negative.physical_particle_angular_coefficients
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_particle_angular_coefficients"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_particle_jet_estimate"
#check @LinIsing.UISDC.Negative.physical_particle_jet_estimate
#print axioms LinIsing.UISDC.Negative.physical_particle_jet_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_particle_jet_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_phase_moment"
#check @LinIsing.UISDC.Negative.physical_phase_moment
#print axioms LinIsing.UISDC.Negative.physical_phase_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_phase_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_pointwise_extraction"
#check @LinIsing.UISDC.Negative.physical_pointwise_extraction
#print axioms LinIsing.UISDC.Negative.physical_pointwise_extraction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_pointwise_extraction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_radial_angular_law"
#check @LinIsing.UISDC.Negative.physical_radial_angular_law
#print axioms LinIsing.UISDC.Negative.physical_radial_angular_law
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_radial_angular_law"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_radial_error"
#check @LinIsing.UISDC.Negative.physical_radial_error
#print axioms LinIsing.UISDC.Negative.physical_radial_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_radial_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_radial_size"
#check @LinIsing.UISDC.Negative.physical_radial_size
#print axioms LinIsing.UISDC.Negative.physical_radial_size
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_radial_size"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_residue_log_at_root"
#check @LinIsing.UISDC.Negative.physical_residue_log_at_root
#print axioms LinIsing.UISDC.Negative.physical_residue_log_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_residue_log_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_resonant_kernel_split"
#check @LinIsing.UISDC.Negative.physical_resonant_kernel_split
#print axioms LinIsing.UISDC.Negative.physical_resonant_kernel_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_resonant_kernel_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_resonant_reindex"
#check @LinIsing.UISDC.Negative.physical_resonant_reindex
#print axioms LinIsing.UISDC.Negative.physical_resonant_reindex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_resonant_reindex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_resonant_winding_formula"
#check @LinIsing.UISDC.Negative.physical_resonant_winding_formula
#print axioms LinIsing.UISDC.Negative.physical_resonant_winding_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_resonant_winding_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_rough_factor"
#check @LinIsing.UISDC.Negative.physical_rough_factor
#print axioms LinIsing.UISDC.Negative.physical_rough_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_rough_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_rough_pole_size"
#check @LinIsing.UISDC.Negative.physical_rough_pole_size
#print axioms LinIsing.UISDC.Negative.physical_rough_pole_size
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_rough_pole_size"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_rough_residue"
#check @LinIsing.UISDC.Negative.physical_rough_residue
#print axioms LinIsing.UISDC.Negative.physical_rough_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_rough_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_rough_rouche_circle"
#check @LinIsing.UISDC.Negative.physical_rough_rouche_circle
#print axioms LinIsing.UISDC.Negative.physical_rough_rouche_circle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_rough_rouche_circle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_same_sequence"
#check @LinIsing.UISDC.Negative.physical_same_sequence
#print axioms LinIsing.UISDC.Negative.physical_same_sequence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_same_sequence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_scalar_origin"
#check @LinIsing.UISDC.Negative.physical_scalar_origin
#print axioms LinIsing.UISDC.Negative.physical_scalar_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_scalar_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_selected_kernel"
#check @LinIsing.UISDC.Negative.physical_selected_kernel
#print axioms LinIsing.UISDC.Negative.physical_selected_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_selected_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_sharp_moving_pole"
#check @LinIsing.UISDC.Negative.physical_sharp_moving_pole
#print axioms LinIsing.UISDC.Negative.physical_sharp_moving_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_sharp_moving_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_short_rotated"
#check @LinIsing.UISDC.Negative.physical_short_rotated
#print axioms LinIsing.UISDC.Negative.physical_short_rotated
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_short_rotated"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_taylor_center_jets"
#check @LinIsing.UISDC.Negative.physical_taylor_center_jets
#print axioms LinIsing.UISDC.Negative.physical_taylor_center_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_taylor_center_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_torus_measurable"
#check @LinIsing.UISDC.Negative.physical_torus_measurable
#print axioms LinIsing.UISDC.Negative.physical_torus_measurable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_torus_measurable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_uniform_rough_scalar"
#check @LinIsing.UISDC.Negative.physical_uniform_rough_scalar
#print axioms LinIsing.UISDC.Negative.physical_uniform_rough_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_uniform_rough_scalar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_upper_root"
#check @LinIsing.UISDC.Negative.physical_upper_root
#print axioms LinIsing.UISDC.Negative.physical_upper_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_upper_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_weighted_taylor"
#check @LinIsing.UISDC.Negative.physical_weighted_taylor
#print axioms LinIsing.UISDC.Negative.physical_weighted_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_weighted_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_winding_bounds"
#check @LinIsing.UISDC.Negative.physical_winding_bounds
#print axioms LinIsing.UISDC.Negative.physical_winding_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_winding_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_winding_pair_relative"
#check @LinIsing.UISDC.Negative.physical_winding_pair_relative
#print axioms LinIsing.UISDC.Negative.physical_winding_pair_relative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_winding_pair_relative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_winding_pair_relative_cutoff"
#check @LinIsing.UISDC.Negative.physical_winding_pair_relative_cutoff
#print axioms LinIsing.UISDC.Negative.physical_winding_pair_relative_cutoff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_winding_pair_relative_cutoff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_winding_shape"
#check @LinIsing.UISDC.Negative.physical_winding_shape
#print axioms LinIsing.UISDC.Negative.physical_winding_shape
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_winding_shape"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_winding_sum"
#check @LinIsing.UISDC.Negative.physical_winding_sum
#print axioms LinIsing.UISDC.Negative.physical_winding_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_winding_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.physical_zero_gap_continuation"
#check @LinIsing.UISDC.Negative.physical_zero_gap_continuation
#print axioms LinIsing.UISDC.Negative.physical_zero_gap_continuation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.physical_zero_gap_continuation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.positive_beta_real_mass"
#check @LinIsing.UISDC.Negative.positive_beta_real_mass
#print axioms LinIsing.UISDC.Negative.positive_beta_real_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.positive_beta_real_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.positive_winding_angles"
#check @LinIsing.UISDC.Negative.positive_winding_angles
#print axioms LinIsing.UISDC.Negative.positive_winding_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.positive_winding_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prefactor_integral_powers"
#check @LinIsing.UISDC.Negative.prefactor_integral_powers
#print axioms LinIsing.UISDC.Negative.prefactor_integral_powers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prefactor_integral_powers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_actual_pole"
#check @LinIsing.UISDC.Negative.prescribed_actual_pole
#print axioms LinIsing.UISDC.Negative.prescribed_actual_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_actual_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_order_on_every_odd_multiple"
#check @LinIsing.UISDC.Negative.prescribed_order_on_every_odd_multiple
#print axioms LinIsing.UISDC.Negative.prescribed_order_on_every_odd_multiple
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_order_on_every_odd_multiple"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_other_mass"
#check @LinIsing.UISDC.Negative.prescribed_other_mass
#print axioms LinIsing.UISDC.Negative.prescribed_other_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_other_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_pair_comparison"
#check @LinIsing.UISDC.Negative.prescribed_pair_comparison
#print axioms LinIsing.UISDC.Negative.prescribed_pair_comparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_pair_comparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_phase_exp"
#check @LinIsing.UISDC.Negative.prescribed_phase_exp
#print axioms LinIsing.UISDC.Negative.prescribed_phase_exp
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_phase_exp"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_quadratic_loss"
#check @LinIsing.UISDC.Negative.prescribed_quadratic_loss
#print axioms LinIsing.UISDC.Negative.prescribed_quadratic_loss
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_quadratic_loss"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_quadratic_loss_window"
#check @LinIsing.UISDC.Negative.prescribed_quadratic_loss_window
#print axioms LinIsing.UISDC.Negative.prescribed_quadratic_loss_window
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_quadratic_loss_window"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.prescribed_winding_laurent"
#check @LinIsing.UISDC.Negative.prescribed_winding_laurent
#print axioms LinIsing.UISDC.Negative.prescribed_winding_laurent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.prescribed_winding_laurent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.quantitative_linear_rouche"
#check @LinIsing.UISDC.Negative.quantitative_linear_rouche
#print axioms LinIsing.UISDC.Negative.quantitative_linear_rouche
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.quantitative_linear_rouche"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.radial_scale_bounds"
#check @LinIsing.UISDC.Negative.radial_scale_bounds
#print axioms LinIsing.UISDC.Negative.radial_scale_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.radial_scale_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.raw_weight_factor"
#check @LinIsing.UISDC.Negative.raw_weight_factor
#print axioms LinIsing.UISDC.Negative.raw_weight_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.raw_weight_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.realSlope_hasDerivAt"
#check @LinIsing.UISDC.Negative.realSlope_hasDerivAt
#print axioms LinIsing.UISDC.Negative.realSlope_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.realSlope_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.realSlope_interval"
#check @LinIsing.UISDC.Negative.realSlope_interval
#print axioms LinIsing.UISDC.Negative.realSlope_interval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.realSlope_interval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.real_density_error"
#check @LinIsing.UISDC.Negative.real_density_error
#print axioms LinIsing.UISDC.Negative.real_density_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.real_density_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.real_pole_separation"
#check @LinIsing.UISDC.Negative.real_pole_separation
#print axioms LinIsing.UISDC.Negative.real_pole_separation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.real_pole_separation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.real_winding_energy"
#check @LinIsing.UISDC.Negative.real_winding_energy
#print axioms LinIsing.UISDC.Negative.real_winding_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.real_winding_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.reflected_winding_field"
#check @LinIsing.UISDC.Negative.reflected_winding_field
#print axioms LinIsing.UISDC.Negative.reflected_winding_field
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.reflected_winding_field"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.regular_coth_at_resonance"
#check @LinIsing.UISDC.Negative.regular_coth_at_resonance
#print axioms LinIsing.UISDC.Negative.regular_coth_at_resonance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.regular_coth_at_resonance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.regular_side_extension"
#check @LinIsing.UISDC.Negative.regular_side_extension
#print axioms LinIsing.UISDC.Negative.regular_side_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.regular_side_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.resonant_gap"
#check @LinIsing.UISDC.Negative.resonant_gap
#print axioms LinIsing.UISDC.Negative.resonant_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.resonant_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.retained_and_discarded_bound"
#check @LinIsing.UISDC.Negative.retained_and_discarded_bound
#print axioms LinIsing.UISDC.Negative.retained_and_discarded_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.retained_and_discarded_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.right_grid_chain"
#check @LinIsing.UISDC.Negative.right_grid_chain
#print axioms LinIsing.UISDC.Negative.right_grid_chain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.right_grid_chain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.right_midpoint_loss"
#check @LinIsing.UISDC.Negative.right_midpoint_loss
#print axioms LinIsing.UISDC.Negative.right_midpoint_loss
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.right_midpoint_loss"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rouche_zero_location"
#check @LinIsing.UISDC.Negative.rouche_zero_location
#print axioms LinIsing.UISDC.Negative.rouche_zero_location
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rouche_zero_location"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_density_at_root"
#check @LinIsing.UISDC.Negative.rough_density_at_root
#print axioms LinIsing.UISDC.Negative.rough_density_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_density_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_error_mass"
#check @LinIsing.UISDC.Negative.rough_error_mass
#print axioms LinIsing.UISDC.Negative.rough_error_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_error_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_field_tube"
#check @LinIsing.UISDC.Negative.rough_field_tube
#print axioms LinIsing.UISDC.Negative.rough_field_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_field_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_log_at_root"
#check @LinIsing.UISDC.Negative.rough_log_at_root
#print axioms LinIsing.UISDC.Negative.rough_log_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_log_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_loss_pole"
#check @LinIsing.UISDC.Negative.rough_loss_pole
#print axioms LinIsing.UISDC.Negative.rough_loss_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_loss_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.rough_spectral_value"
#check @LinIsing.UISDC.Negative.rough_spectral_value
#print axioms LinIsing.UISDC.Negative.rough_spectral_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.rough_spectral_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.saddle_middle_ratio"
#check @LinIsing.UISDC.Negative.saddle_middle_ratio
#print axioms LinIsing.UISDC.Negative.saddle_middle_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.saddle_middle_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.scalar_family_angular_box"
#check @LinIsing.UISDC.Negative.scalar_family_angular_box
#print axioms LinIsing.UISDC.Negative.scalar_family_angular_box
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.scalar_family_angular_box"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.scalar_family_rough_box"
#check @LinIsing.UISDC.Negative.scalar_family_rough_box
#print axioms LinIsing.UISDC.Negative.scalar_family_rough_box
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.scalar_family_rough_box"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.schwarz_inner_derivative"
#check @LinIsing.UISDC.Negative.schwarz_inner_derivative
#print axioms LinIsing.UISDC.Negative.schwarz_inner_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.schwarz_inner_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.selected_log_model_attains"
#check @LinIsing.UISDC.Negative.selected_log_model_attains
#print axioms LinIsing.UISDC.Negative.selected_log_model_attains
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.selected_log_model_attains"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.selected_model_indicator"
#check @LinIsing.UISDC.Negative.selected_model_indicator
#print axioms LinIsing.UISDC.Negative.selected_model_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.selected_model_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.separate_phase_remainder"
#check @LinIsing.UISDC.Negative.separate_phase_remainder
#print axioms LinIsing.UISDC.Negative.separate_phase_remainder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.separate_phase_remainder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.shape_gamma_stirling"
#check @LinIsing.UISDC.Negative.shape_gamma_stirling
#print axioms LinIsing.UISDC.Negative.shape_gamma_stirling
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.shape_gamma_stirling"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.shape_remainder_reduction"
#check @LinIsing.UISDC.Negative.shape_remainder_reduction
#print axioms LinIsing.UISDC.Negative.shape_remainder_reduction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.shape_remainder_reduction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.sharp_winding_in_any_disk"
#check @LinIsing.UISDC.Negative.sharp_winding_in_any_disk
#print axioms LinIsing.UISDC.Negative.sharp_winding_in_any_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.sharp_winding_in_any_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.simple_coth_pole"
#check @LinIsing.UISDC.Negative.simple_coth_pole
#print axioms LinIsing.UISDC.Negative.simple_coth_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.simple_coth_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.sineHalfDiv_mul"
#check @LinIsing.UISDC.Negative.sineHalfDiv_mul
#print axioms LinIsing.UISDC.Negative.sineHalfDiv_mul
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.sineHalfDiv_mul"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.small_dispersion_norm"
#check @LinIsing.UISDC.Negative.small_dispersion_norm
#print axioms LinIsing.UISDC.Negative.small_dispersion_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.small_dispersion_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.small_field_uniform_disk"
#check @LinIsing.UISDC.Negative.small_field_uniform_disk
#print axioms LinIsing.UISDC.Negative.small_field_uniform_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.small_field_uniform_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.split_moving_pole"
#check @LinIsing.UISDC.Negative.split_moving_pole
#print axioms LinIsing.UISDC.Negative.split_moving_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.split_moving_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.split_unit_windings"
#check @LinIsing.UISDC.Negative.split_unit_windings
#print axioms LinIsing.UISDC.Negative.split_unit_windings
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.split_unit_windings"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.summable_gaussian_half_growth"
#check @LinIsing.UISDC.Negative.summable_gaussian_half_growth
#print axioms LinIsing.UISDC.Negative.summable_gaussian_half_growth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.summable_gaussian_half_growth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.summable_odd_jet_majorant"
#check @LinIsing.UISDC.Negative.summable_odd_jet_majorant
#print axioms LinIsing.UISDC.Negative.summable_odd_jet_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.summable_odd_jet_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.summed_mode_error"
#check @LinIsing.UISDC.Negative.summed_mode_error
#print axioms LinIsing.UISDC.Negative.summed_mode_error
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.summed_mode_error"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.tail_exponential_decay"
#check @LinIsing.UISDC.Negative.tail_exponential_decay
#print axioms LinIsing.UISDC.Negative.tail_exponential_decay
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.tail_exponential_decay"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.telescope_grid_loss"
#check @LinIsing.UISDC.Negative.telescope_grid_loss
#print axioms LinIsing.UISDC.Negative.telescope_grid_loss
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.telescope_grid_loss"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.torus_winding_integrals"
#check @LinIsing.UISDC.Negative.torus_winding_integrals
#print axioms LinIsing.UISDC.Negative.torus_winding_integrals
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.torus_winding_integrals"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_all_index_bound"
#check @LinIsing.UISDC.Negative.uniform_all_index_bound
#print axioms LinIsing.UISDC.Negative.uniform_all_index_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_all_index_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_canonical_rough_pole"
#check @LinIsing.UISDC.Negative.uniform_canonical_rough_pole
#print axioms LinIsing.UISDC.Negative.uniform_canonical_rough_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_canonical_rough_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_center_constants"
#check @LinIsing.UISDC.Negative.uniform_center_constants
#print axioms LinIsing.UISDC.Negative.uniform_center_constants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_center_constants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_chart_log_two_point"
#check @LinIsing.UISDC.Negative.uniform_chart_log_two_point
#print axioms LinIsing.UISDC.Negative.uniform_chart_log_two_point
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_chart_log_two_point"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_discarded_modes"
#check @LinIsing.UISDC.Negative.uniform_discarded_modes
#print axioms LinIsing.UISDC.Negative.uniform_discarded_modes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_discarded_modes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_full_pole_expansion"
#check @LinIsing.UISDC.Negative.uniform_full_pole_expansion
#print axioms LinIsing.UISDC.Negative.uniform_full_pole_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_full_pole_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_integrated_pole"
#check @LinIsing.UISDC.Negative.uniform_integrated_pole
#print axioms LinIsing.UISDC.Negative.uniform_integrated_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_integrated_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_nonresonant_kernel"
#check @LinIsing.UISDC.Negative.uniform_nonresonant_kernel
#print axioms LinIsing.UISDC.Negative.uniform_nonresonant_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_nonresonant_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_particle_gradient"
#check @LinIsing.UISDC.Negative.uniform_particle_gradient
#print axioms LinIsing.UISDC.Negative.uniform_particle_gradient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_particle_gradient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_physical_rough_pole_size"
#check @LinIsing.UISDC.Negative.uniform_physical_rough_pole_size
#print axioms LinIsing.UISDC.Negative.uniform_physical_rough_pole_size
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_physical_rough_pole_size"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_pointwise_extraction"
#check @LinIsing.UISDC.Negative.uniform_pointwise_extraction
#print axioms LinIsing.UISDC.Negative.uniform_pointwise_extraction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_pointwise_extraction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_quotient_difference"
#check @LinIsing.UISDC.Negative.uniform_quotient_difference
#print axioms LinIsing.UISDC.Negative.uniform_quotient_difference
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_quotient_difference"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_resonant_kernel_split"
#check @LinIsing.UISDC.Negative.uniform_resonant_kernel_split
#print axioms LinIsing.UISDC.Negative.uniform_resonant_kernel_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_resonant_kernel_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_resonant_winding_formula"
#check @LinIsing.UISDC.Negative.uniform_resonant_winding_formula
#print axioms LinIsing.UISDC.Negative.uniform_resonant_winding_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_resonant_winding_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_density_at_root"
#check @LinIsing.UISDC.Negative.uniform_rough_density_at_root
#print axioms LinIsing.UISDC.Negative.uniform_rough_density_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_density_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_error_mass"
#check @LinIsing.UISDC.Negative.uniform_rough_error_mass
#print axioms LinIsing.UISDC.Negative.uniform_rough_error_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_error_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_field_tube"
#check @LinIsing.UISDC.Negative.uniform_rough_field_tube
#print axioms LinIsing.UISDC.Negative.uniform_rough_field_tube
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_field_tube"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_log_at_root"
#check @LinIsing.UISDC.Negative.uniform_rough_log_at_root
#print axioms LinIsing.UISDC.Negative.uniform_rough_log_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_log_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_loss_pole"
#check @LinIsing.UISDC.Negative.uniform_rough_loss_pole
#print axioms LinIsing.UISDC.Negative.uniform_rough_loss_pole
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_loss_pole"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_residue"
#check @LinIsing.UISDC.Negative.uniform_rough_residue
#print axioms LinIsing.UISDC.Negative.uniform_rough_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_rouche_circle"
#check @LinIsing.UISDC.Negative.uniform_rough_rouche_circle
#print axioms LinIsing.UISDC.Negative.uniform_rough_rouche_circle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_rouche_circle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_rough_slope_size"
#check @LinIsing.UISDC.Negative.uniform_rough_slope_size
#print axioms LinIsing.UISDC.Negative.uniform_rough_slope_size
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_rough_slope_size"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_selected_kernel"
#check @LinIsing.UISDC.Negative.uniform_selected_kernel
#print axioms LinIsing.UISDC.Negative.uniform_selected_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_selected_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_signed_model_cost"
#check @LinIsing.UISDC.Negative.uniform_signed_model_cost
#print axioms LinIsing.UISDC.Negative.uniform_signed_model_cost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_signed_model_cost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.uniform_winding_bounds"
#check @LinIsing.UISDC.Negative.uniform_winding_bounds
#print axioms LinIsing.UISDC.Negative.uniform_winding_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.uniform_winding_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.unit_windings_of_true_coefficient"
#check @LinIsing.UISDC.Negative.unit_windings_of_true_coefficient
#print axioms LinIsing.UISDC.Negative.unit_windings_of_true_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.unit_windings_of_true_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.unwrapped_angle_analytic"
#check @LinIsing.UISDC.Negative.unwrapped_angle_analytic
#print axioms LinIsing.UISDC.Negative.unwrapped_angle_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.unwrapped_angle_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.unwrapped_real_angles"
#check @LinIsing.UISDC.Negative.unwrapped_real_angles
#print axioms LinIsing.UISDC.Negative.unwrapped_real_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.unwrapped_real_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.whole_jet_comparison"
#check @LinIsing.UISDC.Negative.whole_jet_comparison
#print axioms LinIsing.UISDC.Negative.whole_jet_comparison
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.whole_jet_comparison"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.winding_ball_moment"
#check @LinIsing.UISDC.Negative.winding_ball_moment
#print axioms LinIsing.UISDC.Negative.winding_ball_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.winding_ball_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.winding_beta_moment"
#check @LinIsing.UISDC.Negative.winding_beta_moment
#print axioms LinIsing.UISDC.Negative.winding_beta_moment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.winding_beta_moment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.winding_count"
#check @LinIsing.UISDC.Negative.winding_count
#print axioms LinIsing.UISDC.Negative.winding_count
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.winding_count"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.winding_pole_analytic_at_root"
#check @LinIsing.UISDC.Negative.winding_pole_analytic_at_root
#print axioms LinIsing.UISDC.Negative.winding_pole_analytic_at_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.winding_pole_analytic_at_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.winding_value_eq_zero"
#check @LinIsing.UISDC.Negative.winding_value_eq_zero
#print axioms LinIsing.UISDC.Negative.winding_value_eq_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.winding_value_eq_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Negative.zero_section_continuous"
#check @LinIsing.UISDC.Negative.zero_section_continuous
#print axioms LinIsing.UISDC.Negative.zero_section_continuous
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Negative.zero_section_continuous"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.actual_positive_cutoff_split"
#check @LinIsing.UISDC.Noncollinear.actual_positive_cutoff_split
#print axioms LinIsing.UISDC.Noncollinear.actual_positive_cutoff_split
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.actual_positive_cutoff_split"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.actual_power_is_physical"
#check @LinIsing.UISDC.Noncollinear.actual_power_is_physical
#print axioms LinIsing.UISDC.Noncollinear.actual_power_is_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.actual_power_is_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.actual_transfer_source"
#check @LinIsing.UISDC.Noncollinear.actual_transfer_source
#print axioms LinIsing.UISDC.Noncollinear.actual_transfer_source
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.actual_transfer_source"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.admissible_head_germ"
#check @LinIsing.UISDC.Noncollinear.admissible_head_germ
#print axioms LinIsing.UISDC.Noncollinear.admissible_head_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.admissible_head_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.anisotropy_square_root"
#check @LinIsing.UISDC.Noncollinear.anisotropy_square_root
#print axioms LinIsing.UISDC.Noncollinear.anisotropy_square_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.anisotropy_square_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.beta_square_root_rotation"
#check @LinIsing.UISDC.Noncollinear.beta_square_root_rotation
#print axioms LinIsing.UISDC.Noncollinear.beta_square_root_rotation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.beta_square_root_rotation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.boundary_pole_forces_resonance"
#check @LinIsing.UISDC.Noncollinear.boundary_pole_forces_resonance
#print axioms LinIsing.UISDC.Noncollinear.boundary_pole_forces_resonance
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.boundary_pole_forces_resonance"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.chart_filled_differentiable"
#check @LinIsing.UISDC.Noncollinear.chart_filled_differentiable
#print axioms LinIsing.UISDC.Noncollinear.chart_filled_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.chart_filled_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.closed_coefficient_jets"
#check @LinIsing.UISDC.Noncollinear.closed_coefficient_jets
#print axioms LinIsing.UISDC.Noncollinear.closed_coefficient_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.closed_coefficient_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.closed_family_margin"
#check @LinIsing.UISDC.Noncollinear.closed_family_margin
#print axioms LinIsing.UISDC.Noncollinear.closed_family_margin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.closed_family_margin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.collar_mixed_physical_powers"
#check @LinIsing.UISDC.Noncollinear.collar_mixed_physical_powers
#print axioms LinIsing.UISDC.Noncollinear.collar_mixed_physical_powers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.collar_mixed_physical_powers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.common_thermal_rectangle"
#check @LinIsing.UISDC.Noncollinear.common_thermal_rectangle
#print axioms LinIsing.UISDC.Noncollinear.common_thermal_rectangle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.common_thermal_rectangle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.compact_physical_period_limit"
#check @LinIsing.UISDC.Noncollinear.compact_physical_period_limit
#print axioms LinIsing.UISDC.Noncollinear.compact_physical_period_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.compact_physical_period_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.compact_root_neighborhood"
#check @LinIsing.UISDC.Noncollinear.compact_root_neighborhood
#print axioms LinIsing.UISDC.Noncollinear.compact_root_neighborhood
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.compact_root_neighborhood"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.complete_negative_even"
#check @LinIsing.UISDC.Noncollinear.complete_negative_even
#print axioms LinIsing.UISDC.Noncollinear.complete_negative_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.complete_negative_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.complete_negative_odd_trace"
#check @LinIsing.UISDC.Noncollinear.complete_negative_odd_trace
#print axioms LinIsing.UISDC.Noncollinear.complete_negative_odd_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.complete_negative_odd_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.complete_power_identity"
#check @LinIsing.UISDC.Noncollinear.complete_power_identity
#print axioms LinIsing.UISDC.Noncollinear.complete_power_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.complete_power_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.complete_scaled_parity_limit"
#check @LinIsing.UISDC.Noncollinear.complete_scaled_parity_limit
#print axioms LinIsing.UISDC.Noncollinear.complete_scaled_parity_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.complete_scaled_parity_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.cos_quartic_estimate"
#check @LinIsing.UISDC.Noncollinear.cos_quartic_estimate
#print axioms LinIsing.UISDC.Noncollinear.cos_quartic_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.cos_quartic_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.directional_cauchy_holomorphic"
#check @LinIsing.UISDC.Noncollinear.directional_cauchy_holomorphic
#print axioms LinIsing.UISDC.Noncollinear.directional_cauchy_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.directional_cauchy_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.edge_increment_estimate"
#check @LinIsing.UISDC.Noncollinear.edge_increment_estimate
#print axioms LinIsing.UISDC.Noncollinear.edge_increment_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.edge_increment_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.eqOn_mixed_jet"
#check @LinIsing.UISDC.Noncollinear.eqOn_mixed_jet
#print axioms LinIsing.UISDC.Noncollinear.eqOn_mixed_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.eqOn_mixed_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.eventual_angular_gap"
#check @LinIsing.UISDC.Noncollinear.eventual_angular_gap
#print axioms LinIsing.UISDC.Noncollinear.eventual_angular_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.eventual_angular_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.exponential_linear_cost"
#check @LinIsing.UISDC.Noncollinear.exponential_linear_cost
#print axioms LinIsing.UISDC.Noncollinear.exponential_linear_cost
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.exponential_linear_cost"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.extended_head_analytic"
#check @LinIsing.UISDC.Noncollinear.extended_head_analytic
#print axioms LinIsing.UISDC.Noncollinear.extended_head_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.extended_head_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.extended_head_physical"
#check @LinIsing.UISDC.Noncollinear.extended_head_physical
#print axioms LinIsing.UISDC.Noncollinear.extended_head_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.extended_head_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.family_branch_region"
#check @LinIsing.UISDC.Noncollinear.family_branch_region
#print axioms LinIsing.UISDC.Noncollinear.family_branch_region
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.family_branch_region"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.finite_kernel_regular"
#check @LinIsing.UISDC.Noncollinear.finite_kernel_regular
#print axioms LinIsing.UISDC.Noncollinear.finite_kernel_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.finite_kernel_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.finite_trace_sum"
#check @LinIsing.UISDC.Noncollinear.finite_trace_sum
#print axioms LinIsing.UISDC.Noncollinear.finite_trace_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.finite_trace_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.folded_jet_majorant"
#check @LinIsing.UISDC.Noncollinear.folded_jet_majorant
#print axioms LinIsing.UISDC.Noncollinear.folded_jet_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.folded_jet_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.gamma_center"
#check @LinIsing.UISDC.Noncollinear.gamma_center
#print axioms LinIsing.UISDC.Noncollinear.gamma_center
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.gamma_center"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.gaussian_radial_scalar"
#check @LinIsing.UISDC.Noncollinear.gaussian_radial_scalar
#print axioms LinIsing.UISDC.Noncollinear.gaussian_radial_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.gaussian_radial_scalar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.holomorphic_partial"
#check @LinIsing.UISDC.Noncollinear.holomorphic_partial
#print axioms LinIsing.UISDC.Noncollinear.holomorphic_partial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.holomorphic_partial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.interior_physical_analytic"
#check @LinIsing.UISDC.Noncollinear.interior_physical_analytic
#print axioms LinIsing.UISDC.Noncollinear.interior_physical_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.interior_physical_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.jets_holomorphic"
#check @LinIsing.UISDC.Noncollinear.jets_holomorphic
#print axioms LinIsing.UISDC.Noncollinear.jets_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.jets_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.leading_period_ne_zero"
#check @LinIsing.UISDC.Noncollinear.leading_period_ne_zero
#print axioms LinIsing.UISDC.Noncollinear.leading_period_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.leading_period_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.line_derivative_circle"
#check @LinIsing.UISDC.Noncollinear.line_derivative_circle
#print axioms LinIsing.UISDC.Noncollinear.line_derivative_circle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.line_derivative_circle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget"
#check @LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget
#print axioms LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.manuscript_positive_even_periods"
#check @LinIsing.UISDC.Noncollinear.manuscript_positive_even_periods
#print axioms LinIsing.UISDC.Noncollinear.manuscript_positive_even_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.manuscript_positive_even_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.manuscript_retained_block"
#check @LinIsing.UISDC.Noncollinear.manuscript_retained_block
#print axioms LinIsing.UISDC.Noncollinear.manuscript_retained_block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.manuscript_retained_block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.measured_zero_momentum"
#check @LinIsing.UISDC.Noncollinear.measured_zero_momentum
#print axioms LinIsing.UISDC.Noncollinear.measured_zero_momentum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.measured_zero_momentum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.mixed_cauchy_holomorphic"
#check @LinIsing.UISDC.Noncollinear.mixed_cauchy_holomorphic
#print axioms LinIsing.UISDC.Noncollinear.mixed_cauchy_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.mixed_cauchy_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.mixed_jet_holomorphic"
#check @LinIsing.UISDC.Noncollinear.mixed_jet_holomorphic
#print axioms LinIsing.UISDC.Noncollinear.mixed_jet_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.mixed_jet_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.negative_even_particle_limit"
#check @LinIsing.UISDC.Noncollinear.negative_even_particle_limit
#print axioms LinIsing.UISDC.Noncollinear.negative_even_particle_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.negative_even_particle_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.noncollinear_budget_all_cutoffs"
#check @LinIsing.UISDC.Noncollinear.noncollinear_budget_all_cutoffs
#print axioms LinIsing.UISDC.Noncollinear.noncollinear_budget_all_cutoffs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.noncollinear_budget_all_cutoffs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.norm_fderiv_cauchy"
#check @LinIsing.UISDC.Noncollinear.norm_fderiv_cauchy
#print axioms LinIsing.UISDC.Noncollinear.norm_fderiv_cauchy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.norm_fderiv_cauchy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.normal_physical_powers"
#check @LinIsing.UISDC.Noncollinear.normal_physical_powers
#print axioms LinIsing.UISDC.Noncollinear.normal_physical_powers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.normal_physical_powers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.numerator_factorization"
#check @LinIsing.UISDC.Noncollinear.numerator_factorization
#print axioms LinIsing.UISDC.Noncollinear.numerator_factorization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.numerator_factorization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.odd_gamma_disks"
#check @LinIsing.UISDC.Noncollinear.odd_gamma_disks
#print axioms LinIsing.UISDC.Noncollinear.odd_gamma_disks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.odd_gamma_disks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.odd_particle_disks"
#check @LinIsing.UISDC.Noncollinear.odd_particle_disks
#print axioms LinIsing.UISDC.Noncollinear.odd_particle_disks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.odd_particle_disks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.original_particle_density"
#check @LinIsing.UISDC.Noncollinear.original_particle_density
#print axioms LinIsing.UISDC.Noncollinear.original_particle_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.original_particle_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.parity_tail_bounded"
#check @LinIsing.UISDC.Noncollinear.parity_tail_bounded
#print axioms LinIsing.UISDC.Noncollinear.parity_tail_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.parity_tail_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.phaseUnit_analytic"
#check @LinIsing.UISDC.Noncollinear.phaseUnit_analytic
#print axioms LinIsing.UISDC.Noncollinear.phaseUnit_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.phaseUnit_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_even_power"
#check @LinIsing.UISDC.Noncollinear.physical_even_power
#print axioms LinIsing.UISDC.Noncollinear.physical_even_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_even_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_finite_gap"
#check @LinIsing.UISDC.Noncollinear.physical_finite_gap
#print axioms LinIsing.UISDC.Noncollinear.physical_finite_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_finite_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_finite_head_germ"
#check @LinIsing.UISDC.Noncollinear.physical_finite_head_germ
#print axioms LinIsing.UISDC.Noncollinear.physical_finite_head_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_finite_head_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_full_head_trace"
#check @LinIsing.UISDC.Noncollinear.physical_full_head_trace
#print axioms LinIsing.UISDC.Noncollinear.physical_full_head_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_full_head_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_head_regular_region"
#check @LinIsing.UISDC.Noncollinear.physical_head_regular_region
#print axioms LinIsing.UISDC.Noncollinear.physical_head_regular_region
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_head_regular_region"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_interior_jets"
#check @LinIsing.UISDC.Noncollinear.physical_interior_jets
#print axioms LinIsing.UISDC.Noncollinear.physical_interior_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_interior_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_kernel_normalization"
#check @LinIsing.UISDC.Noncollinear.physical_kernel_normalization
#print axioms LinIsing.UISDC.Noncollinear.physical_kernel_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_kernel_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_pair_limit"
#check @LinIsing.UISDC.Noncollinear.physical_pair_limit
#print axioms LinIsing.UISDC.Noncollinear.physical_pair_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_pair_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_positive_cutoff"
#check @LinIsing.UISDC.Noncollinear.physical_positive_cutoff
#print axioms LinIsing.UISDC.Noncollinear.physical_positive_cutoff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_positive_cutoff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_positive_cutoff_jets"
#check @LinIsing.UISDC.Noncollinear.physical_positive_cutoff_jets
#print axioms LinIsing.UISDC.Noncollinear.physical_positive_cutoff_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_positive_cutoff_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_positive_cutoff_limit"
#check @LinIsing.UISDC.Noncollinear.physical_positive_cutoff_limit
#print axioms LinIsing.UISDC.Noncollinear.physical_positive_cutoff_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_positive_cutoff_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_positive_density"
#check @LinIsing.UISDC.Noncollinear.physical_positive_density
#print axioms LinIsing.UISDC.Noncollinear.physical_positive_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_positive_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_power_budget"
#check @LinIsing.UISDC.Noncollinear.physical_power_budget
#print axioms LinIsing.UISDC.Noncollinear.physical_power_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_power_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_rate_laplace"
#check @LinIsing.UISDC.Noncollinear.physical_rate_laplace
#print axioms LinIsing.UISDC.Noncollinear.physical_rate_laplace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_rate_laplace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_ray_head_tail"
#check @LinIsing.UISDC.Noncollinear.physical_ray_head_tail
#print axioms LinIsing.UISDC.Noncollinear.physical_ray_head_tail
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_ray_head_tail"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_scaled_mixed_bound"
#check @LinIsing.UISDC.Noncollinear.physical_scaled_mixed_bound
#print axioms LinIsing.UISDC.Noncollinear.physical_scaled_mixed_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_scaled_mixed_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_scaled_uniform_bound"
#check @LinIsing.UISDC.Noncollinear.physical_scaled_uniform_bound
#print axioms LinIsing.UISDC.Noncollinear.physical_scaled_uniform_bound
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_scaled_uniform_bound"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_selected_member"
#check @LinIsing.UISDC.Noncollinear.physical_selected_member
#print axioms LinIsing.UISDC.Noncollinear.physical_selected_member
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_selected_member"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_shorter_moduli"
#check @LinIsing.UISDC.Noncollinear.physical_shorter_moduli
#print axioms LinIsing.UISDC.Noncollinear.physical_shorter_moduli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_shorter_moduli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_tail_series"
#check @LinIsing.UISDC.Noncollinear.physical_tail_series
#print axioms LinIsing.UISDC.Noncollinear.physical_tail_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_tail_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.physical_transfer_family"
#check @LinIsing.UISDC.Noncollinear.physical_transfer_family
#print axioms LinIsing.UISDC.Noncollinear.physical_transfer_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.physical_transfer_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positiveAmplitude_analytic"
#check @LinIsing.UISDC.Noncollinear.positiveAmplitude_analytic
#print axioms LinIsing.UISDC.Noncollinear.positiveAmplitude_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positiveAmplitude_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positiveDenominator_remainder"
#check @LinIsing.UISDC.Noncollinear.positiveDenominator_remainder
#print axioms LinIsing.UISDC.Noncollinear.positiveDenominator_remainder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positiveDenominator_remainder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_center_coefficient"
#check @LinIsing.UISDC.Noncollinear.positive_center_coefficient
#print axioms LinIsing.UISDC.Noncollinear.positive_center_coefficient
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_center_coefficient"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_center_raw"
#check @LinIsing.UISDC.Noncollinear.positive_center_raw
#print axioms LinIsing.UISDC.Noncollinear.positive_center_raw
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_center_raw"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_common_half_plane"
#check @LinIsing.UISDC.Noncollinear.positive_common_half_plane
#print axioms LinIsing.UISDC.Noncollinear.positive_common_half_plane
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_common_half_plane"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_cutoff_lower_orders"
#check @LinIsing.UISDC.Noncollinear.positive_cutoff_lower_orders
#print axioms LinIsing.UISDC.Noncollinear.positive_cutoff_lower_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_cutoff_lower_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_dispersion_taylor"
#check @LinIsing.UISDC.Noncollinear.positive_dispersion_taylor
#print axioms LinIsing.UISDC.Noncollinear.positive_dispersion_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_dispersion_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_even_leading_period_rotated"
#check @LinIsing.UISDC.Noncollinear.positive_even_leading_period_rotated
#print axioms LinIsing.UISDC.Noncollinear.positive_even_leading_period_rotated
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_even_leading_period_rotated"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_particle_lower_orders"
#check @LinIsing.UISDC.Noncollinear.positive_particle_lower_orders
#print axioms LinIsing.UISDC.Noncollinear.positive_particle_lower_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_particle_lower_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_radial_log_scale"
#check @LinIsing.UISDC.Noncollinear.positive_radial_log_scale
#print axioms LinIsing.UISDC.Noncollinear.positive_radial_log_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_radial_log_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_ray_half_power"
#check @LinIsing.UISDC.Noncollinear.positive_ray_half_power
#print axioms LinIsing.UISDC.Noncollinear.positive_ray_half_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_ray_half_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_regular_complement"
#check @LinIsing.UISDC.Noncollinear.positive_regular_complement
#print axioms LinIsing.UISDC.Noncollinear.positive_regular_complement
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_regular_complement"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.positive_unrestricted_particle_limit"
#check @LinIsing.UISDC.Noncollinear.positive_unrestricted_particle_limit
#print axioms LinIsing.UISDC.Noncollinear.positive_unrestricted_particle_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.positive_unrestricted_particle_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.power_identity_on_regular_sheet"
#check @LinIsing.UISDC.Noncollinear.power_identity_on_regular_sheet
#print axioms LinIsing.UISDC.Noncollinear.power_identity_on_regular_sheet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.power_identity_on_regular_sheet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.power_sum_physical"
#check @LinIsing.UISDC.Noncollinear.power_sum_physical
#print axioms LinIsing.UISDC.Noncollinear.power_sum_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.power_sum_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.primary_transfer_exponent"
#check @LinIsing.UISDC.Noncollinear.primary_transfer_exponent
#print axioms LinIsing.UISDC.Noncollinear.primary_transfer_exponent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.primary_transfer_exponent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.promote_selected_period"
#check @LinIsing.UISDC.Noncollinear.promote_selected_period
#print axioms LinIsing.UISDC.Noncollinear.promote_selected_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.promote_selected_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.radial_cpow_factor"
#check @LinIsing.UISDC.Noncollinear.radial_cpow_factor
#print axioms LinIsing.UISDC.Noncollinear.radial_cpow_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.radial_cpow_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.regular_upper_term_vanish"
#check @LinIsing.UISDC.Noncollinear.regular_upper_term_vanish
#print axioms LinIsing.UISDC.Noncollinear.regular_upper_term_vanish
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.regular_upper_term_vanish"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.scaled_leibniz"
#check @LinIsing.UISDC.Noncollinear.scaled_leibniz
#print axioms LinIsing.UISDC.Noncollinear.scaled_leibniz
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.scaled_leibniz"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.scaled_two_sided"
#check @LinIsing.UISDC.Noncollinear.scaled_two_sided
#print axioms LinIsing.UISDC.Noncollinear.scaled_two_sided
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.scaled_two_sided"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.selected_lower_coefficients"
#check @LinIsing.UISDC.Noncollinear.selected_lower_coefficients
#print axioms LinIsing.UISDC.Noncollinear.selected_lower_coefficients
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.selected_lower_coefficients"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.selected_positive_lower_scale"
#check @LinIsing.UISDC.Noncollinear.selected_positive_lower_scale
#print axioms LinIsing.UISDC.Noncollinear.selected_positive_lower_scale
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.selected_positive_lower_scale"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.signed_inward_damping"
#check @LinIsing.UISDC.Noncollinear.signed_inward_damping
#print axioms LinIsing.UISDC.Noncollinear.signed_inward_damping
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.signed_inward_damping"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.sine_pair"
#check @LinIsing.UISDC.Noncollinear.sine_pair
#print axioms LinIsing.UISDC.Noncollinear.sine_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.sine_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.true_noncollinear_integral"
#check @LinIsing.UISDC.Noncollinear.true_noncollinear_integral
#print axioms LinIsing.UISDC.Noncollinear.true_noncollinear_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.true_noncollinear_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.uniform_compact_holomorphic_family"
#check @LinIsing.UISDC.Noncollinear.uniform_compact_holomorphic_family
#print axioms LinIsing.UISDC.Noncollinear.uniform_compact_holomorphic_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.uniform_compact_holomorphic_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.uniform_filled_block"
#check @LinIsing.UISDC.Noncollinear.uniform_filled_block
#print axioms LinIsing.UISDC.Noncollinear.uniform_filled_block
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.uniform_filled_block"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Noncollinear.upper_real_W"
#check @LinIsing.UISDC.Noncollinear.upper_real_W
#print axioms LinIsing.UISDC.Noncollinear.upper_real_W
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Noncollinear.upper_real_W"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.actual_noncollinear_conjugation"
#check @LinIsing.UISDC.Orientation.actual_noncollinear_conjugation
#print axioms LinIsing.UISDC.Orientation.actual_noncollinear_conjugation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.actual_noncollinear_conjugation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.angular_root_conj_upper"
#check @LinIsing.UISDC.Orientation.angular_root_conj_upper
#print axioms LinIsing.UISDC.Orientation.angular_root_conj_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.angular_root_conj_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.both_physical_orientations"
#check @LinIsing.UISDC.Orientation.both_physical_orientations
#print axioms LinIsing.UISDC.Orientation.both_physical_orientations
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.both_physical_orientations"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.coefficient_upper_conjugated"
#check @LinIsing.UISDC.Orientation.coefficient_upper_conjugated
#print axioms LinIsing.UISDC.Orientation.coefficient_upper_conjugated
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.coefficient_upper_conjugated"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.collar_comparison_region"
#check @LinIsing.UISDC.Orientation.collar_comparison_region
#print axioms LinIsing.UISDC.Orientation.collar_comparison_region
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.collar_comparison_region"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.collar_physical_side"
#check @LinIsing.UISDC.Orientation.collar_physical_side
#print axioms LinIsing.UISDC.Orientation.collar_physical_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.collar_physical_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.conjugate_modulus"
#check @LinIsing.UISDC.Orientation.conjugate_modulus
#print axioms LinIsing.UISDC.Orientation.conjugate_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.conjugate_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.conjugate_uniform_limit"
#check @LinIsing.UISDC.Orientation.conjugate_uniform_limit
#print axioms LinIsing.UISDC.Orientation.conjugate_uniform_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.conjugate_uniform_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.conjugate_uniform_series"
#check @LinIsing.UISDC.Orientation.conjugate_uniform_series
#print axioms LinIsing.UISDC.Orientation.conjugate_uniform_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.conjugate_uniform_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.every_negative_regular_face"
#check @LinIsing.UISDC.Orientation.every_negative_regular_face
#print axioms LinIsing.UISDC.Orientation.every_negative_regular_face
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.every_negative_regular_face"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_actual_jets"
#check @LinIsing.UISDC.Orientation.lower_actual_jets
#print axioms LinIsing.UISDC.Orientation.lower_actual_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_actual_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_budget"
#check @LinIsing.UISDC.Orientation.lower_budget
#print axioms LinIsing.UISDC.Orientation.lower_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_budget_all_cutoffs"
#check @LinIsing.UISDC.Orientation.lower_budget_all_cutoffs
#print axioms LinIsing.UISDC.Orientation.lower_budget_all_cutoffs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_budget_all_cutoffs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_chart_at"
#check @LinIsing.UISDC.Orientation.lower_chart_at
#print axioms LinIsing.UISDC.Orientation.lower_chart_at
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_chart_at"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_coeff_mixed"
#check @LinIsing.UISDC.Orientation.lower_coeff_mixed
#print axioms LinIsing.UISDC.Orientation.lower_coeff_mixed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_coeff_mixed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_compact_indicator"
#check @LinIsing.UISDC.Orientation.lower_compact_indicator
#print axioms LinIsing.UISDC.Orientation.lower_compact_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_compact_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_coordinate_transport"
#check @LinIsing.UISDC.Orientation.lower_coordinate_transport
#print axioms LinIsing.UISDC.Orientation.lower_coordinate_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_coordinate_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_head"
#check @LinIsing.UISDC.Orientation.lower_head
#print axioms LinIsing.UISDC.Orientation.lower_head
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_head"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_inward_germ"
#check @LinIsing.UISDC.Orientation.lower_inward_germ
#print axioms LinIsing.UISDC.Orientation.lower_inward_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_inward_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_inward_reflect"
#check @LinIsing.UISDC.Orientation.lower_inward_reflect
#print axioms LinIsing.UISDC.Orientation.lower_inward_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_inward_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_mixed_eq"
#check @LinIsing.UISDC.Orientation.lower_mixed_eq
#print axioms LinIsing.UISDC.Orientation.lower_mixed_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_mixed_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_negative_domain"
#check @LinIsing.UISDC.Orientation.lower_negative_domain
#print axioms LinIsing.UISDC.Orientation.lower_negative_domain
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_negative_domain"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_negative_domain_open"
#check @LinIsing.UISDC.Orientation.lower_negative_domain_open
#print axioms LinIsing.UISDC.Orientation.lower_negative_domain_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_negative_domain_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_negative_family"
#check @LinIsing.UISDC.Orientation.lower_negative_family
#print axioms LinIsing.UISDC.Orientation.lower_negative_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_negative_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_periods"
#check @LinIsing.UISDC.Orientation.lower_periods
#print axioms LinIsing.UISDC.Orientation.lower_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_prescribed_family"
#check @LinIsing.UISDC.Orientation.lower_prescribed_family
#print axioms LinIsing.UISDC.Orientation.lower_prescribed_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_prescribed_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.lower_tail_mixed"
#check @LinIsing.UISDC.Orientation.lower_tail_mixed
#print axioms LinIsing.UISDC.Orientation.lower_tail_mixed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.lower_tail_mixed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.manuscript_joint_boundary"
#check @LinIsing.UISDC.Orientation.manuscript_joint_boundary
#print axioms LinIsing.UISDC.Orientation.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.manuscript_joint_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics"
#check @LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics
#print axioms LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.mirror_collar_admissible"
#check @LinIsing.UISDC.Orientation.mirror_collar_admissible
#print axioms LinIsing.UISDC.Orientation.mirror_collar_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.mirror_collar_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.negative_line_indicators"
#check @LinIsing.UISDC.Orientation.negative_line_indicators
#print axioms LinIsing.UISDC.Orientation.negative_line_indicators
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.negative_line_indicators"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.negative_physical_indicator"
#check @LinIsing.UISDC.Orientation.negative_physical_indicator
#print axioms LinIsing.UISDC.Orientation.negative_physical_indicator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.negative_physical_indicator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.negative_physical_side"
#check @LinIsing.UISDC.Orientation.negative_physical_side
#print axioms LinIsing.UISDC.Orientation.negative_physical_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.negative_physical_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.original_coeff_reflect"
#check @LinIsing.UISDC.Orientation.original_coeff_reflect
#print axioms LinIsing.UISDC.Orientation.original_coeff_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.original_coeff_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.original_tail_reflect"
#check @LinIsing.UISDC.Orientation.original_tail_reflect
#print axioms LinIsing.UISDC.Orientation.original_tail_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.original_tail_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.raw_coefficient_reflect"
#check @LinIsing.UISDC.Orientation.raw_coefficient_reflect
#print axioms LinIsing.UISDC.Orientation.raw_coefficient_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.raw_coefficient_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.raw_full_reflect"
#check @LinIsing.UISDC.Orientation.raw_full_reflect
#print axioms LinIsing.UISDC.Orientation.raw_full_reflect
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.raw_full_reflect"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_admissible"
#check @LinIsing.UISDC.Orientation.reflected_admissible
#print axioms LinIsing.UISDC.Orientation.reflected_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_center_constant"
#check @LinIsing.UISDC.Orientation.reflected_center_constant
#print axioms LinIsing.UISDC.Orientation.reflected_center_constant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_center_constant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_collar_parameter"
#check @LinIsing.UISDC.Orientation.reflected_collar_parameter
#print axioms LinIsing.UISDC.Orientation.reflected_collar_parameter
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_collar_parameter"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_log"
#check @LinIsing.UISDC.Orientation.reflected_log
#print axioms LinIsing.UISDC.Orientation.reflected_log
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_log"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_mixed_derivative"
#check @LinIsing.UISDC.Orientation.reflected_mixed_derivative
#print axioms LinIsing.UISDC.Orientation.reflected_mixed_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_mixed_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.reflected_parameter"
#check @LinIsing.UISDC.Orientation.reflected_parameter
#print axioms LinIsing.UISDC.Orientation.reflected_parameter
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.reflected_parameter"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.scaled_parameter_reflection"
#check @LinIsing.UISDC.Orientation.scaled_parameter_reflection
#print axioms LinIsing.UISDC.Orientation.scaled_parameter_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.scaled_parameter_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.scaled_reflection"
#check @LinIsing.UISDC.Orientation.scaled_reflection
#print axioms LinIsing.UISDC.Orientation.scaled_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.scaled_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.selected_line_reduced_and_energy"
#check @LinIsing.UISDC.Orientation.selected_line_reduced_and_energy
#print axioms LinIsing.UISDC.Orientation.selected_line_reduced_and_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.selected_line_reduced_and_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Orientation.upper_mixed_jets"
#check @LinIsing.UISDC.Orientation.upper_mixed_jets
#print axioms LinIsing.UISDC.Orientation.upper_mixed_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Orientation.upper_mixed_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.affine_beta_integrable"
#check @LinIsing.UISDC.Periods.affine_beta_integrable
#print axioms LinIsing.UISDC.Periods.affine_beta_integrable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.affine_beta_integrable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.affine_beta_period"
#check @LinIsing.UISDC.Periods.affine_beta_period
#print axioms LinIsing.UISDC.Periods.affine_beta_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.affine_beta_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.affine_radial_density"
#check @LinIsing.UISDC.Periods.affine_radial_density
#print axioms LinIsing.UISDC.Periods.affine_radial_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.affine_radial_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.betaBranchPower_compatible_logs"
#check @LinIsing.UISDC.Periods.betaBranchPower_compatible_logs
#print axioms LinIsing.UISDC.Periods.betaBranchPower_compatible_logs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.betaBranchPower_compatible_logs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.independent_affine_integral"
#check @LinIsing.UISDC.Periods.independent_affine_integral
#print axioms LinIsing.UISDC.Periods.independent_affine_integral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.independent_affine_integral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.manuscript_beta_period"
#check @LinIsing.UISDC.Periods.manuscript_beta_period
#print axioms LinIsing.UISDC.Periods.manuscript_beta_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.manuscript_beta_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Periods.manuscript_gaussian_period"
#check @LinIsing.UISDC.Periods.manuscript_gaussian_period
#print axioms LinIsing.UISDC.Periods.manuscript_gaussian_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Periods.manuscript_gaussian_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.actual_coupling_full_sum"
#check @LinIsing.UISDC.PhysicalBoundary.actual_coupling_full_sum
#print axioms LinIsing.UISDC.PhysicalBoundary.actual_coupling_full_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.actual_coupling_full_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.angular_factor_unit"
#check @LinIsing.UISDC.PhysicalBoundary.angular_factor_unit
#print axioms LinIsing.UISDC.PhysicalBoundary.angular_factor_unit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.angular_factor_unit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.full_joint_obstruction"
#check @LinIsing.UISDC.PhysicalBoundary.full_joint_obstruction
#print axioms LinIsing.UISDC.PhysicalBoundary.full_joint_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.full_joint_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.global_even_from_angular_site"
#check @LinIsing.UISDC.PhysicalBoundary.global_even_from_angular_site
#print axioms LinIsing.UISDC.PhysicalBoundary.global_even_from_angular_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.global_even_from_angular_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios"
#check @LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios
#print axioms LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary"
#check @LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary
#print axioms LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.oriented_curve_family"
#check @LinIsing.UISDC.PhysicalBoundary.oriented_curve_family
#print axioms LinIsing.UISDC.PhysicalBoundary.oriented_curve_family
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.oriented_curve_family"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.oriented_singleton_admissible"
#check @LinIsing.UISDC.PhysicalBoundary.oriented_singleton_admissible
#print axioms LinIsing.UISDC.PhysicalBoundary.oriented_singleton_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.oriented_singleton_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.physical_chart_obstruction"
#check @LinIsing.UISDC.PhysicalBoundary.physical_chart_obstruction
#print axioms LinIsing.UISDC.PhysicalBoundary.physical_chart_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.physical_chart_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.positive_physical_chart_limit"
#check @LinIsing.UISDC.PhysicalBoundary.positive_physical_chart_limit
#print axioms LinIsing.UISDC.PhysicalBoundary.positive_physical_chart_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.positive_physical_chart_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.positive_transverse_leading"
#check @LinIsing.UISDC.PhysicalBoundary.positive_transverse_leading
#print axioms LinIsing.UISDC.PhysicalBoundary.positive_transverse_leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.positive_transverse_leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.pullback_upper_extension"
#check @LinIsing.UISDC.PhysicalBoundary.pullback_upper_extension
#print axioms LinIsing.UISDC.PhysicalBoundary.pullback_upper_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.pullback_upper_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.regular_normal_section"
#check @LinIsing.UISDC.PhysicalBoundary.regular_normal_section
#print axioms LinIsing.UISDC.PhysicalBoundary.regular_normal_section
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.regular_normal_section"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.selected_curve_obstruction"
#check @LinIsing.UISDC.PhysicalBoundary.selected_curve_obstruction
#print axioms LinIsing.UISDC.PhysicalBoundary.selected_curve_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.selected_curve_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.selected_face_dense"
#check @LinIsing.UISDC.PhysicalBoundary.selected_face_dense
#print axioms LinIsing.UISDC.PhysicalBoundary.selected_face_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.selected_face_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.selected_line_obstructions"
#check @LinIsing.UISDC.PhysicalBoundary.selected_line_obstructions
#print axioms LinIsing.UISDC.PhysicalBoundary.selected_line_obstructions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.selected_line_obstructions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalBoundary.upper_transverse_obstruction"
#check @LinIsing.UISDC.PhysicalBoundary.upper_transverse_obstruction
#print axioms LinIsing.UISDC.PhysicalBoundary.upper_transverse_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalBoundary.upper_transverse_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalDifferential.all_cleared_germs_of_fixed_boundaries"
#check @LinIsing.UISDC.PhysicalDifferential.all_cleared_germs_of_fixed_boundaries
#print axioms LinIsing.UISDC.PhysicalDifferential.all_cleared_germs_of_fixed_boundaries
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalDifferential.all_cleared_germs_of_fixed_boundaries"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalDifferential.all_rational_germs_of_fixed_boundaries"
#check @LinIsing.UISDC.PhysicalDifferential.all_rational_germs_of_fixed_boundaries
#print axioms LinIsing.UISDC.PhysicalDifferential.all_rational_germs_of_fixed_boundaries
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalDifferential.all_rational_germs_of_fixed_boundaries"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_over_rational_fields"
#check @LinIsing.UISDC.PhysicalDifferential.manuscript_differential_over_rational_fields
#print axioms LinIsing.UISDC.PhysicalDifferential.manuscript_differential_over_rational_fields
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_over_rational_fields"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence"
#check @LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence
#print axioms LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalDifferential.prescribed_germs_of_fixed_boundaries"
#check @LinIsing.UISDC.PhysicalDifferential.prescribed_germs_of_fixed_boundaries
#print axioms LinIsing.UISDC.PhysicalDifferential.prescribed_germs_of_fixed_boundaries
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalDifferential.prescribed_germs_of_fixed_boundaries"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.annulus_root_inside"
#check @LinIsing.UISDC.PhysicalResidues.annulus_root_inside
#print axioms LinIsing.UISDC.PhysicalResidues.annulus_root_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.annulus_root_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.even_fourier_cosine"
#check @LinIsing.UISDC.PhysicalResidues.even_fourier_cosine
#print axioms LinIsing.UISDC.PhysicalResidues.even_fourier_cosine
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.even_fourier_cosine"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.filled_pair_analytic"
#check @LinIsing.UISDC.PhysicalResidues.filled_pair_analytic
#print axioms LinIsing.UISDC.PhysicalResidues.filled_pair_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.filled_pair_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.outer_density_site"
#check @LinIsing.UISDC.PhysicalResidues.outer_density_site
#print axioms LinIsing.UISDC.PhysicalResidues.outer_density_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.outer_density_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.physical_inner_residues"
#check @LinIsing.UISDC.PhysicalResidues.physical_inner_residues
#print axioms LinIsing.UISDC.PhysicalResidues.physical_inner_residues
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.physical_inner_residues"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.physical_real_site"
#check @LinIsing.UISDC.PhysicalResidues.physical_real_site
#print axioms LinIsing.UISDC.PhysicalResidues.physical_real_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.physical_real_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.power_normalization"
#check @LinIsing.UISDC.PhysicalResidues.power_normalization
#print axioms LinIsing.UISDC.PhysicalResidues.power_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.power_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.real_site_unit_contour"
#check @LinIsing.UISDC.PhysicalResidues.real_site_unit_contour
#print axioms LinIsing.UISDC.PhysicalResidues.real_site_unit_contour
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.real_site_unit_contour"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.PhysicalResidues.weighted_pair_factor"
#check @LinIsing.UISDC.PhysicalResidues.weighted_pair_factor
#print axioms LinIsing.UISDC.PhysicalResidues.weighted_pair_factor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.PhysicalResidues.weighted_pair_factor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.exact_pullbacks"
#check @LinIsing.UISDC.Profiles.exact_pullbacks
#print axioms LinIsing.UISDC.Profiles.exact_pullbacks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.exact_pullbacks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.profileP_bijection"
#check @LinIsing.UISDC.Profiles.profileP_bijection
#print axioms LinIsing.UISDC.Profiles.profileP_bijection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.profileP_bijection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.profileQ_bijection"
#check @LinIsing.UISDC.Profiles.profileQ_bijection
#print axioms LinIsing.UISDC.Profiles.profileQ_bijection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.profileQ_bijection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.profile_deriv_pos"
#check @LinIsing.UISDC.Profiles.profile_deriv_pos
#print axioms LinIsing.UISDC.Profiles.profile_deriv_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.profile_deriv_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.profile_hasDerivAt"
#check @LinIsing.UISDC.Profiles.profile_hasDerivAt
#print axioms LinIsing.UISDC.Profiles.profile_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.profile_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Profiles.profile_surjective"
#check @LinIsing.UISDC.Profiles.profile_surjective
#print axioms LinIsing.UISDC.Profiles.profile_surjective
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Profiles.profile_surjective"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Quantitative.physical_sharp_asymptotics"
#check @LinIsing.UISDC.Quantitative.physical_sharp_asymptotics
#print axioms LinIsing.UISDC.Quantitative.physical_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Quantitative.physical_sharp_asymptotics"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.adjacent_prime_family_every_interval"
#check @LinIsing.UISDC.Radial.Arithmetic.adjacent_prime_family_every_interval
#print axioms LinIsing.UISDC.Radial.Arithmetic.adjacent_prime_family_every_interval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.adjacent_prime_family_every_interval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.angle_endpoint_exclusion"
#check @LinIsing.UISDC.Radial.Arithmetic.angle_endpoint_exclusion
#print axioms LinIsing.UISDC.Radial.Arithmetic.angle_endpoint_exclusion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.angle_endpoint_exclusion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.conjugate_endpoint"
#check @LinIsing.UISDC.Radial.Arithmetic.conjugate_endpoint
#print axioms LinIsing.UISDC.Radial.Arithmetic.conjugate_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.conjugate_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.crt_excludes_grid"
#check @LinIsing.UISDC.Radial.Arithmetic.crt_excludes_grid
#print axioms LinIsing.UISDC.Radial.Arithmetic.crt_excludes_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.crt_excludes_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.dense_prime_arc"
#check @LinIsing.UISDC.Radial.Arithmetic.dense_prime_arc
#print axioms LinIsing.UISDC.Radial.Arithmetic.dense_prime_arc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.dense_prime_arc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.first_grid_pair"
#check @LinIsing.UISDC.Radial.Arithmetic.first_grid_pair
#print axioms LinIsing.UISDC.Radial.Arithmetic.first_grid_pair
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.first_grid_pair"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.four_distinct_angles"
#check @LinIsing.UISDC.Radial.Arithmetic.four_distinct_angles
#print axioms LinIsing.UISDC.Radial.Arithmetic.four_distinct_angles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.four_distinct_angles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.half_trace_independence"
#check @LinIsing.UISDC.Radial.Arithmetic.half_trace_independence
#print axioms LinIsing.UISDC.Radial.Arithmetic.half_trace_independence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.half_trace_independence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.matching_two_traces"
#check @LinIsing.UISDC.Radial.Arithmetic.matching_two_traces
#print axioms LinIsing.UISDC.Radial.Arithmetic.matching_two_traces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.matching_two_traces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.normalizedTrace_primitive_root"
#check @LinIsing.UISDC.Radial.Arithmetic.normalizedTrace_primitive_root
#print axioms LinIsing.UISDC.Radial.Arithmetic.normalizedTrace_primitive_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.normalizedTrace_primitive_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.positive_first_resonances"
#check @LinIsing.UISDC.Radial.Arithmetic.positive_first_resonances
#print axioms LinIsing.UISDC.Radial.Arithmetic.positive_first_resonances
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.positive_first_resonances"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.prime_all_endpoints_excluded"
#check @LinIsing.UISDC.Radial.Arithmetic.prime_all_endpoints_excluded
#print axioms LinIsing.UISDC.Radial.Arithmetic.prime_all_endpoints_excluded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.prime_all_endpoints_excluded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.prime_pair_excludes_nonmultiples"
#check @LinIsing.UISDC.Radial.Arithmetic.prime_pair_excludes_nonmultiples
#print axioms LinIsing.UISDC.Radial.Arithmetic.prime_pair_excludes_nonmultiples
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.prime_pair_excludes_nonmultiples"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.prime_pair_has_opposite_conjugates"
#check @LinIsing.UISDC.Radial.Arithmetic.prime_pair_has_opposite_conjugates
#print axioms LinIsing.UISDC.Radial.Arithmetic.prime_pair_has_opposite_conjugates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.prime_pair_has_opposite_conjugates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.prime_polynomial_zero"
#check @LinIsing.UISDC.Radial.Arithmetic.prime_polynomial_zero
#print axioms LinIsing.UISDC.Radial.Arithmetic.prime_polynomial_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.prime_polynomial_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.primitive_real_trace"
#check @LinIsing.UISDC.Radial.Arithmetic.primitive_real_trace
#print axioms LinIsing.UISDC.Radial.Arithmetic.primitive_real_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.primitive_real_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.smaller_plus_exceptions"
#check @LinIsing.UISDC.Radial.Arithmetic.smaller_plus_exceptions
#print axioms LinIsing.UISDC.Radial.Arithmetic.smaller_plus_exceptions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.smaller_plus_exceptions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.smaller_sums_excluded"
#check @LinIsing.UISDC.Radial.Arithmetic.smaller_sums_excluded
#print axioms LinIsing.UISDC.Radial.Arithmetic.smaller_sums_excluded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.smaller_sums_excluded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.trace_minus_two_both_signs"
#check @LinIsing.UISDC.Radial.Arithmetic.trace_minus_two_both_signs
#print axioms LinIsing.UISDC.Radial.Arithmetic.trace_minus_two_both_signs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.trace_minus_two_both_signs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Arithmetic.twice_p_grid_representative"
#check @LinIsing.UISDC.Radial.Arithmetic.twice_p_grid_representative
#print axioms LinIsing.UISDC.Radial.Arithmetic.twice_p_grid_representative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Arithmetic.twice_p_grid_representative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.actual_full_radial_top"
#check @LinIsing.UISDC.Radial.Chart.actual_full_radial_top
#print axioms LinIsing.UISDC.Radial.Chart.actual_full_radial_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.actual_full_radial_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.actual_higher_energy_jets"
#check @LinIsing.UISDC.Radial.Chart.actual_higher_energy_jets
#print axioms LinIsing.UISDC.Radial.Chart.actual_higher_energy_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.actual_higher_energy_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.actual_higher_radial_jets"
#check @LinIsing.UISDC.Radial.Chart.actual_higher_radial_jets
#print axioms LinIsing.UISDC.Radial.Chart.actual_higher_radial_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.actual_higher_radial_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.actual_particle_center_sum"
#check @LinIsing.UISDC.Radial.Chart.actual_particle_center_sum
#print axioms LinIsing.UISDC.Radial.Chart.actual_particle_center_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.actual_particle_center_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.all_four_to_physical"
#check @LinIsing.UISDC.Radial.Chart.all_four_to_physical
#print axioms LinIsing.UISDC.Radial.Chart.all_four_to_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.all_four_to_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.all_smaller_jets"
#check @LinIsing.UISDC.Radial.Chart.all_smaller_jets
#print axioms LinIsing.UISDC.Radial.Chart.all_smaller_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.all_smaller_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.analytic_chart_image_open"
#check @LinIsing.UISDC.Radial.Chart.analytic_chart_image_open
#print axioms LinIsing.UISDC.Radial.Chart.analytic_chart_image_open
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.analytic_chart_image_open"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.avoid_head_events"
#check @LinIsing.UISDC.Radial.Chart.avoid_head_events
#print axioms LinIsing.UISDC.Radial.Chart.avoid_head_events
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.avoid_head_events"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.blocked_upper_circle"
#check @LinIsing.UISDC.Radial.Chart.blocked_upper_circle
#print axioms LinIsing.UISDC.Radial.Chart.blocked_upper_circle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.blocked_upper_circle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.central_physical_point"
#check @LinIsing.UISDC.Radial.Chart.central_physical_point
#print axioms LinIsing.UISDC.Radial.Chart.central_physical_point
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.central_physical_point"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.central_sinh_side"
#check @LinIsing.UISDC.Radial.Chart.central_sinh_side
#print axioms LinIsing.UISDC.Radial.Chart.central_sinh_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.central_sinh_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.chart_at_regular_temperature"
#check @LinIsing.UISDC.Radial.Chart.chart_at_regular_temperature
#print axioms LinIsing.UISDC.Radial.Chart.chart_at_regular_temperature
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.chart_at_regular_temperature"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.chart_deformation_on_axis"
#check @LinIsing.UISDC.Radial.Chart.chart_deformation_on_axis
#print axioms LinIsing.UISDC.Radial.Chart.chart_deformation_on_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.chart_deformation_on_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.chart_permutation"
#check @LinIsing.UISDC.Radial.Chart.chart_permutation
#print axioms LinIsing.UISDC.Radial.Chart.chart_permutation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.chart_permutation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.closed_collar_lipschitz"
#check @LinIsing.UISDC.Radial.Chart.closed_collar_lipschitz
#print axioms LinIsing.UISDC.Radial.Chart.closed_collar_lipschitz
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.closed_collar_lipschitz"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.compact_real_head_glue"
#check @LinIsing.UISDC.Radial.Chart.compact_real_head_glue
#print axioms LinIsing.UISDC.Radial.Chart.compact_real_head_glue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.compact_real_head_glue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.complex_radial_denominator"
#check @LinIsing.UISDC.Radial.Chart.complex_radial_denominator
#print axioms LinIsing.UISDC.Radial.Chart.complex_radial_denominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.complex_radial_denominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.complex_radial_remainder_separated"
#check @LinIsing.UISDC.Radial.Chart.complex_radial_remainder_separated
#print axioms LinIsing.UISDC.Radial.Chart.complex_radial_remainder_separated
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.complex_radial_remainder_separated"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.complex_tangent_taylor"
#check @LinIsing.UISDC.Radial.Chart.complex_tangent_taylor
#print axioms LinIsing.UISDC.Radial.Chart.complex_tangent_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.complex_tangent_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.core_slices_physical"
#check @LinIsing.UISDC.Radial.Chart.core_slices_physical
#print axioms LinIsing.UISDC.Radial.Chart.core_slices_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.core_slices_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.disk_in_closed_energy_strip"
#check @LinIsing.UISDC.Radial.Chart.disk_in_closed_energy_strip
#print axioms LinIsing.UISDC.Radial.Chart.disk_in_closed_energy_strip
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.disk_in_closed_energy_strip"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.energy_amplitude_phase"
#check @LinIsing.UISDC.Radial.Chart.energy_amplitude_phase
#print axioms LinIsing.UISDC.Radial.Chart.energy_amplitude_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.energy_amplitude_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.energy_chart_transport"
#check @LinIsing.UISDC.Radial.Chart.energy_chart_transport
#print axioms LinIsing.UISDC.Radial.Chart.energy_chart_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.energy_chart_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.energy_chart_transport_into"
#check @LinIsing.UISDC.Radial.Chart.energy_chart_transport_into
#print axioms LinIsing.UISDC.Radial.Chart.energy_chart_transport_into
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.energy_chart_transport_into"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.equal_physical_jets"
#check @LinIsing.UISDC.Radial.Chart.equal_physical_jets
#print axioms LinIsing.UISDC.Radial.Chart.equal_physical_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.equal_physical_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.exterior_particle_germ"
#check @LinIsing.UISDC.Radial.Chart.exterior_particle_germ
#print axioms LinIsing.UISDC.Radial.Chart.exterior_particle_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.exterior_particle_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.finite_unrotated_periods"
#check @LinIsing.UISDC.Radial.Chart.finite_unrotated_periods
#print axioms LinIsing.UISDC.Radial.Chart.finite_unrotated_periods
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.finite_unrotated_periods"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.first_to_full_raw"
#check @LinIsing.UISDC.Radial.Chart.first_to_full_raw
#print axioms LinIsing.UISDC.Radial.Chart.first_to_full_raw
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.first_to_full_raw"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.fixed_sides_box_stokes"
#check @LinIsing.UISDC.Radial.Chart.fixed_sides_box_stokes
#print axioms LinIsing.UISDC.Radial.Chart.fixed_sides_box_stokes
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.fixed_sides_box_stokes"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.frontier_in_coordinate"
#check @LinIsing.UISDC.Radial.Chart.frontier_in_coordinate
#print axioms LinIsing.UISDC.Radial.Chart.frontier_in_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.frontier_in_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.genuine_annular_correction"
#check @LinIsing.UISDC.Radial.Chart.genuine_annular_correction
#print axioms LinIsing.UISDC.Radial.Chart.genuine_annular_correction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.genuine_annular_correction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.genuine_straightened_box"
#check @LinIsing.UISDC.Radial.Chart.genuine_straightened_box
#print axioms LinIsing.UISDC.Radial.Chart.genuine_straightened_box
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.genuine_straightened_box"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.horizontal_jet_derivative"
#check @LinIsing.UISDC.Radial.Chart.horizontal_jet_derivative
#print axioms LinIsing.UISDC.Radial.Chart.horizontal_jet_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.horizontal_jet_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.horizontal_segment_trace"
#check @LinIsing.UISDC.Radial.Chart.horizontal_segment_trace
#print axioms LinIsing.UISDC.Radial.Chart.horizontal_segment_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.horizontal_segment_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.isolate_highest_increment"
#check @LinIsing.UISDC.Radial.Chart.isolate_highest_increment
#print axioms LinIsing.UISDC.Radial.Chart.isolate_highest_increment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.isolate_highest_increment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.joint_chart_remainder"
#check @LinIsing.UISDC.Radial.Chart.joint_chart_remainder
#print axioms LinIsing.UISDC.Radial.Chart.joint_chart_remainder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.joint_chart_remainder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.lift_central_sinh"
#check @LinIsing.UISDC.Radial.Chart.lift_central_sinh
#print axioms LinIsing.UISDC.Radial.Chart.lift_central_sinh
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.lift_central_sinh"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.literal_real_chart"
#check @LinIsing.UISDC.Radial.Chart.literal_real_chart
#print axioms LinIsing.UISDC.Radial.Chart.literal_real_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.literal_real_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.literal_vertical_chart"
#check @LinIsing.UISDC.Radial.Chart.literal_vertical_chart
#print axioms LinIsing.UISDC.Radial.Chart.literal_vertical_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.literal_vertical_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_complete_energy_jets"
#check @LinIsing.UISDC.Radial.Chart.manuscript_complete_energy_jets
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_complete_energy_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_complete_energy_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_equal_s_jets"
#check @LinIsing.UISDC.Radial.Chart.manuscript_equal_s_jets
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_equal_s_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_equal_s_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_equal_scalar_boundary"
#check @LinIsing.UISDC.Radial.Chart.manuscript_equal_scalar_boundary
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_equal_scalar_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_equal_scalar_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_boundary"
#check @LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_boundary
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_jets"
#check @LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_jets
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_interval_traces"
#check @LinIsing.UISDC.Radial.Chart.manuscript_interval_traces
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_interval_traces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_interval_traces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_physical_interval"
#check @LinIsing.UISDC.Radial.Chart.manuscript_physical_interval
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_physical_interval
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_physical_interval"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_prime_no_real_extension"
#check @LinIsing.UISDC.Radial.Chart.manuscript_prime_no_real_extension
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_prime_no_real_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_prime_no_real_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_prime_scalar_obstruction"
#check @LinIsing.UISDC.Radial.Chart.manuscript_prime_scalar_obstruction
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_prime_scalar_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_prime_scalar_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_radial_remainder"
#check @LinIsing.UISDC.Radial.Chart.manuscript_radial_remainder
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_radial_remainder
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_radial_remainder"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_regular_energy_disk"
#check @LinIsing.UISDC.Radial.Chart.manuscript_regular_energy_disk
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_regular_energy_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_regular_energy_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_resonant_tail_moduli"
#check @LinIsing.UISDC.Radial.Chart.manuscript_resonant_tail_moduli
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_resonant_tail_moduli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_resonant_tail_moduli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial"
#check @LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial
#print axioms LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.next_cutoff_budget"
#check @LinIsing.UISDC.Radial.Chart.next_cutoff_budget
#print axioms LinIsing.UISDC.Radial.Chart.next_cutoff_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.next_cutoff_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.nonzero_top_excludes_Ck"
#check @LinIsing.UISDC.Radial.Chart.nonzero_top_excludes_Ck
#print axioms LinIsing.UISDC.Radial.Chart.nonzero_top_excludes_Ck
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.nonzero_top_excludes_Ck"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.normalized_prime_increment"
#check @LinIsing.UISDC.Radial.Chart.normalized_prime_increment
#print axioms LinIsing.UISDC.Radial.Chart.normalized_prime_increment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.normalized_prime_increment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.odd_first_zeta_logarithm"
#check @LinIsing.UISDC.Radial.Chart.odd_first_zeta_logarithm
#print axioms LinIsing.UISDC.Radial.Chart.odd_first_zeta_logarithm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.odd_first_zeta_logarithm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.on_physical_collar"
#check @LinIsing.UISDC.Radial.Chart.on_physical_collar
#print axioms LinIsing.UISDC.Radial.Chart.on_physical_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.on_physical_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.original_compatible_leading"
#check @LinIsing.UISDC.Radial.Chart.original_compatible_leading
#print axioms LinIsing.UISDC.Radial.Chart.original_compatible_leading
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.original_compatible_leading"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.original_radial_point_top"
#check @LinIsing.UISDC.Radial.Chart.original_radial_point_top
#print axioms LinIsing.UISDC.Radial.Chart.original_radial_point_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.original_radial_point_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.original_vertical_point_top"
#check @LinIsing.UISDC.Radial.Chart.original_vertical_point_top
#print axioms LinIsing.UISDC.Radial.Chart.original_vertical_point_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.original_vertical_point_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.outward_composed_jet"
#check @LinIsing.UISDC.Radial.Chart.outward_composed_jet
#print axioms LinIsing.UISDC.Radial.Chart.outward_composed_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.outward_composed_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.outward_derivative"
#check @LinIsing.UISDC.Radial.Chart.outward_derivative
#print axioms LinIsing.UISDC.Radial.Chart.outward_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.outward_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.parity_tail_exact"
#check @LinIsing.UISDC.Radial.Chart.parity_tail_exact
#print axioms LinIsing.UISDC.Radial.Chart.parity_tail_exact
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.parity_tail_exact"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_closed_arc"
#check @LinIsing.UISDC.Radial.Chart.physical_closed_arc
#print axioms LinIsing.UISDC.Radial.Chart.physical_closed_arc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_closed_arc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_energy_coordinate"
#check @LinIsing.UISDC.Radial.Chart.physical_energy_coordinate
#print axioms LinIsing.UISDC.Radial.Chart.physical_energy_coordinate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_energy_coordinate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_finite_head_disk"
#check @LinIsing.UISDC.Radial.Chart.physical_finite_head_disk
#print axioms LinIsing.UISDC.Radial.Chart.physical_finite_head_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_finite_head_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_head_selected_disk"
#check @LinIsing.UISDC.Radial.Chart.physical_head_selected_disk
#print axioms LinIsing.UISDC.Radial.Chart.physical_head_selected_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_head_selected_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_prime_particle"
#check @LinIsing.UISDC.Radial.Chart.physical_prime_particle
#print axioms LinIsing.UISDC.Radial.Chart.physical_prime_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_prime_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.physical_quarter_conj"
#check @LinIsing.UISDC.Radial.Chart.physical_quarter_conj
#print axioms LinIsing.UISDC.Radial.Chart.physical_quarter_conj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.physical_quarter_conj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.plus_exterior_sum_jet"
#check @LinIsing.UISDC.Radial.Chart.plus_exterior_sum_jet
#print axioms LinIsing.UISDC.Radial.Chart.plus_exterior_sum_jet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.plus_exterior_sum_jet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.positive_four_constants"
#check @LinIsing.UISDC.Radial.Chart.positive_four_constants
#print axioms LinIsing.UISDC.Radial.Chart.positive_four_constants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.positive_four_constants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.prime_ray_zero"
#check @LinIsing.UISDC.Radial.Chart.prime_ray_zero
#print axioms LinIsing.UISDC.Radial.Chart.prime_ray_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.prime_ray_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.prime_scalar_boundary"
#check @LinIsing.UISDC.Radial.Chart.prime_scalar_boundary
#print axioms LinIsing.UISDC.Radial.Chart.prime_scalar_boundary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.prime_scalar_boundary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.prime_scalar_ray_analytic"
#check @LinIsing.UISDC.Radial.Chart.prime_scalar_ray_analytic
#print axioms LinIsing.UISDC.Radial.Chart.prime_scalar_ray_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.prime_scalar_ray_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.prime_scalar_ray_inside"
#check @LinIsing.UISDC.Radial.Chart.prime_scalar_ray_inside
#print axioms LinIsing.UISDC.Radial.Chart.prime_scalar_ray_inside
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.prime_scalar_ray_inside"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.prime_zeta_first"
#check @LinIsing.UISDC.Radial.Chart.prime_zeta_first
#print axioms LinIsing.UISDC.Radial.Chart.prime_zeta_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.prime_zeta_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.punctured_constant_phase"
#check @LinIsing.UISDC.Radial.Chart.punctured_constant_phase
#print axioms LinIsing.UISDC.Radial.Chart.punctured_constant_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.punctured_constant_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.quadratic_coordinate_symmetry"
#check @LinIsing.UISDC.Radial.Chart.quadratic_coordinate_symmetry
#print axioms LinIsing.UISDC.Radial.Chart.quadratic_coordinate_symmetry
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.quadratic_coordinate_symmetry"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.quadratic_zero_sum_separation"
#check @LinIsing.UISDC.Radial.Chart.quadratic_zero_sum_separation
#print axioms LinIsing.UISDC.Radial.Chart.quadratic_zero_sum_separation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.quadratic_zero_sum_separation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_beta_branch"
#check @LinIsing.UISDC.Radial.Chart.radial_beta_branch
#print axioms LinIsing.UISDC.Radial.Chart.radial_beta_branch
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_beta_branch"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_center_mass"
#check @LinIsing.UISDC.Radial.Chart.radial_center_mass
#print axioms LinIsing.UISDC.Radial.Chart.radial_center_mass
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_center_mass"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_linear_bounds"
#check @LinIsing.UISDC.Radial.Chart.radial_linear_bounds
#print axioms LinIsing.UISDC.Radial.Chart.radial_linear_bounds
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_linear_bounds"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_literal_gaussian"
#check @LinIsing.UISDC.Radial.Chart.radial_literal_gaussian
#print axioms LinIsing.UISDC.Radial.Chart.radial_literal_gaussian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_literal_gaussian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_point_top"
#check @LinIsing.UISDC.Radial.Chart.radial_point_top
#print axioms LinIsing.UISDC.Radial.Chart.radial_point_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_point_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.radial_scaled_limit"
#check @LinIsing.UISDC.Radial.Chart.radial_scaled_limit
#print axioms LinIsing.UISDC.Radial.Chart.radial_scaled_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.radial_scaled_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.reflected_amplitude_phase"
#check @LinIsing.UISDC.Radial.Chart.reflected_amplitude_phase
#print axioms LinIsing.UISDC.Radial.Chart.reflected_amplitude_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.reflected_amplitude_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.reflected_first_centers"
#check @LinIsing.UISDC.Radial.Chart.reflected_first_centers
#print axioms LinIsing.UISDC.Radial.Chart.reflected_first_centers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.reflected_first_centers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.reflected_four_constants"
#check @LinIsing.UISDC.Radial.Chart.reflected_four_constants
#print axioms LinIsing.UISDC.Radial.Chart.reflected_four_constants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.reflected_four_constants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.regular_equal_dense"
#check @LinIsing.UISDC.Radial.Chart.regular_equal_dense
#print axioms LinIsing.UISDC.Radial.Chart.regular_equal_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.regular_equal_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.regular_temperature_obstruction"
#check @LinIsing.UISDC.Radial.Chart.regular_temperature_obstruction
#print axioms LinIsing.UISDC.Radial.Chart.regular_temperature_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.regular_temperature_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.regular_unit_product_top"
#check @LinIsing.UISDC.Radial.Chart.regular_unit_product_top
#print axioms LinIsing.UISDC.Radial.Chart.regular_unit_product_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.regular_unit_product_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.resonant_budget_traces"
#check @LinIsing.UISDC.Radial.Chart.resonant_budget_traces
#print axioms LinIsing.UISDC.Radial.Chart.resonant_budget_traces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.resonant_budget_traces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.resonant_chain_formula"
#check @LinIsing.UISDC.Radial.Chart.resonant_chain_formula
#print axioms LinIsing.UISDC.Radial.Chart.resonant_chain_formula
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.resonant_chain_formula"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.resonant_increment_before_scaling"
#check @LinIsing.UISDC.Radial.Chart.resonant_increment_before_scaling
#print axioms LinIsing.UISDC.Radial.Chart.resonant_increment_before_scaling
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.resonant_increment_before_scaling"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.resonant_tail_eq"
#check @LinIsing.UISDC.Radial.Chart.resonant_tail_eq
#print axioms LinIsing.UISDC.Radial.Chart.resonant_tail_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.resonant_tail_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.right_germ_top_bounded"
#check @LinIsing.UISDC.Radial.Chart.right_germ_top_bounded
#print axioms LinIsing.UISDC.Radial.Chart.right_germ_top_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.right_germ_top_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.rotated_annulus_denominator"
#check @LinIsing.UISDC.Radial.Chart.rotated_annulus_denominator
#print axioms LinIsing.UISDC.Radial.Chart.rotated_annulus_denominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.rotated_annulus_denominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.same_parity_number"
#check @LinIsing.UISDC.Radial.Chart.same_parity_number
#print axioms LinIsing.UISDC.Radial.Chart.same_parity_number
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.same_parity_number"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scalar_blocked_closed"
#check @LinIsing.UISDC.Radial.Chart.scalar_blocked_closed
#print axioms LinIsing.UISDC.Radial.Chart.scalar_blocked_closed
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scalar_blocked_closed"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scalar_frontier"
#check @LinIsing.UISDC.Radial.Chart.scalar_frontier
#print axioms LinIsing.UISDC.Radial.Chart.scalar_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scalar_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scalar_inward_component"
#check @LinIsing.UISDC.Radial.Chart.scalar_inward_component
#print axioms LinIsing.UISDC.Radial.Chart.scalar_inward_component
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scalar_inward_component"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scalar_low_even"
#check @LinIsing.UISDC.Radial.Chart.scalar_low_even
#print axioms LinIsing.UISDC.Radial.Chart.scalar_low_even
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scalar_low_even"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scalar_observable_conj"
#check @LinIsing.UISDC.Radial.Chart.scalar_observable_conj
#print axioms LinIsing.UISDC.Radial.Chart.scalar_observable_conj
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scalar_observable_conj"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.scaled_error_weight"
#check @LinIsing.UISDC.Radial.Chart.scaled_error_weight
#print axioms LinIsing.UISDC.Radial.Chart.scaled_error_weight
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.scaled_error_weight"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.selected_regular_head"
#check @LinIsing.UISDC.Radial.Chart.selected_regular_head
#print axioms LinIsing.UISDC.Radial.Chart.selected_regular_head
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.selected_regular_head"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.selected_signed_head_term"
#check @LinIsing.UISDC.Radial.Chart.selected_signed_head_term
#print axioms LinIsing.UISDC.Radial.Chart.selected_signed_head_term
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.selected_signed_head_term"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.signed_prime_angle_dense"
#check @LinIsing.UISDC.Radial.Chart.signed_prime_angle_dense
#print axioms LinIsing.UISDC.Radial.Chart.signed_prime_angle_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.signed_prime_angle_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.signed_prime_obstruction"
#check @LinIsing.UISDC.Radial.Chart.signed_prime_obstruction
#print axioms LinIsing.UISDC.Radial.Chart.signed_prime_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.signed_prime_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.signed_scalar_observable"
#check @LinIsing.UISDC.Radial.Chart.signed_scalar_observable
#print axioms LinIsing.UISDC.Radial.Chart.signed_scalar_observable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.signed_scalar_observable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.signed_scalar_smooth"
#check @LinIsing.UISDC.Radial.Chart.signed_scalar_smooth
#print axioms LinIsing.UISDC.Radial.Chart.signed_scalar_smooth
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.signed_scalar_smooth"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.smaller_particle_radial"
#check @LinIsing.UISDC.Radial.Chart.smaller_particle_radial
#print axioms LinIsing.UISDC.Radial.Chart.smaller_particle_radial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.smaller_particle_radial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.smaller_zeta_bounded"
#check @LinIsing.UISDC.Radial.Chart.smaller_zeta_bounded
#print axioms LinIsing.UISDC.Radial.Chart.smaller_zeta_bounded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.smaller_zeta_bounded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.smooth_box_analytic"
#check @LinIsing.UISDC.Radial.Chart.smooth_box_analytic
#print axioms LinIsing.UISDC.Radial.Chart.smooth_box_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.smooth_box_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.source_weight_to_appendix"
#check @LinIsing.UISDC.Radial.Chart.source_weight_to_appendix
#print axioms LinIsing.UISDC.Radial.Chart.source_weight_to_appendix
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.source_weight_to_appendix"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.strictly_concave_phase"
#check @LinIsing.UISDC.Radial.Chart.strictly_concave_phase
#print axioms LinIsing.UISDC.Radial.Chart.strictly_concave_phase
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.strictly_concave_phase"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.true_annulus_sheet"
#check @LinIsing.UISDC.Radial.Chart.true_annulus_sheet
#print axioms LinIsing.UISDC.Radial.Chart.true_annulus_sheet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.true_annulus_sheet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.uniformly_to_real_trace"
#check @LinIsing.UISDC.Radial.Chart.uniformly_to_real_trace
#print axioms LinIsing.UISDC.Radial.Chart.uniformly_to_real_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.uniformly_to_real_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.unrotated_core_upper"
#check @LinIsing.UISDC.Radial.Chart.unrotated_core_upper
#print axioms LinIsing.UISDC.Radial.Chart.unrotated_core_upper
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.unrotated_core_upper"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Chart.verticalDenominator"
#check @LinIsing.UISDC.Radial.Chart.verticalDenominator
#print axioms LinIsing.UISDC.Radial.Chart.verticalDenominator
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Chart.verticalDenominator"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.admissible_trace_not_small"
#check @LinIsing.UISDC.Radial.Diagonal.admissible_trace_not_small
#print axioms LinIsing.UISDC.Radial.Diagonal.admissible_trace_not_small
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.admissible_trace_not_small"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.algebraic_cosine_trichotomy"
#check @LinIsing.UISDC.Radial.Diagonal.algebraic_cosine_trichotomy
#print axioms LinIsing.UISDC.Radial.Diagonal.algebraic_cosine_trichotomy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.algebraic_cosine_trichotomy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.all_parity_three_blocks"
#check @LinIsing.UISDC.Radial.Diagonal.all_parity_three_blocks
#print axioms LinIsing.UISDC.Radial.Diagonal.all_parity_three_blocks
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.all_parity_three_blocks"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.all_primitive_scaled_jets"
#check @LinIsing.UISDC.Radial.Diagonal.all_primitive_scaled_jets
#print axioms LinIsing.UISDC.Radial.Diagonal.all_primitive_scaled_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.all_primitive_scaled_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_amplitude_ne_zero"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_amplitude_ne_zero
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_amplitude_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_amplitude_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_first_cos"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_first_cos
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_first_cos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_first_cos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_lower_grid"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_lower_grid
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_lower_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_lower_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_lower_regular"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_lower_regular
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_lower_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_lower_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_no_endpoint"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_no_endpoint
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_no_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_no_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_raw_full"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_raw_full
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_raw_full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_raw_full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_reflected_centers"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_reflected_centers
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_reflected_centers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_reflected_centers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_signed_reflection"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_signed_reflection
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_signed_reflection
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_signed_reflection"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.diagonal_vertical_limit"
#check @LinIsing.UISDC.Radial.Diagonal.diagonal_vertical_limit
#print axioms LinIsing.UISDC.Radial.Diagonal.diagonal_vertical_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.diagonal_vertical_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.equal_trace_two_roots"
#check @LinIsing.UISDC.Radial.Diagonal.equal_trace_two_roots
#print axioms LinIsing.UISDC.Radial.Diagonal.equal_trace_two_roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.equal_trace_two_roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.every_arc_high_prime_power"
#check @LinIsing.UISDC.Radial.Diagonal.every_arc_high_prime_power
#print axioms LinIsing.UISDC.Radial.Diagonal.every_arc_high_prime_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.every_arc_high_prime_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.every_arc_low_prime_power"
#check @LinIsing.UISDC.Radial.Diagonal.every_arc_low_prime_power
#print axioms LinIsing.UISDC.Radial.Diagonal.every_arc_low_prime_power
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.every_arc_low_prime_power"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.every_short_arc_high_admissible"
#check @LinIsing.UISDC.Radial.Diagonal.every_short_arc_high_admissible
#print axioms LinIsing.UISDC.Radial.Diagonal.every_short_arc_high_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.every_short_arc_high_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.every_short_arc_low_admissible"
#check @LinIsing.UISDC.Radial.Diagonal.every_short_arc_low_admissible
#print axioms LinIsing.UISDC.Radial.Diagonal.every_short_arc_low_admissible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.every_short_arc_low_admissible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.exists_asymptotic_congruence_budget"
#check @LinIsing.UISDC.Radial.Diagonal.exists_asymptotic_congruence_budget
#print axioms LinIsing.UISDC.Radial.Diagonal.exists_asymptotic_congruence_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.exists_asymptotic_congruence_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.exists_high_prime_power_budget"
#check @LinIsing.UISDC.Radial.Diagonal.exists_high_prime_power_budget
#print axioms LinIsing.UISDC.Radial.Diagonal.exists_high_prime_power_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.exists_high_prime_power_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.exists_low_prime_power_budget"
#check @LinIsing.UISDC.Radial.Diagonal.exists_low_prime_power_budget
#print axioms LinIsing.UISDC.Radial.Diagonal.exists_low_prime_power_budget
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.exists_low_prime_power_budget"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.exterior_reflected_paths"
#check @LinIsing.UISDC.Radial.Diagonal.exterior_reflected_paths
#print axioms LinIsing.UISDC.Radial.Diagonal.exterior_reflected_paths
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.exterior_reflected_paths"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.fixed_prime_diagonal_arc"
#check @LinIsing.UISDC.Radial.Diagonal.fixed_prime_diagonal_arc
#print axioms LinIsing.UISDC.Radial.Diagonal.fixed_prime_diagonal_arc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.fixed_prime_diagonal_arc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.integral_excludes_endpoint"
#check @LinIsing.UISDC.Radial.Diagonal.integral_excludes_endpoint
#print axioms LinIsing.UISDC.Radial.Diagonal.integral_excludes_endpoint
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.integral_excludes_endpoint"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.manuscript_asymptotic_arc_orders"
#check @LinIsing.UISDC.Radial.Diagonal.manuscript_asymptotic_arc_orders
#print axioms LinIsing.UISDC.Radial.Diagonal.manuscript_asymptotic_arc_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.manuscript_asymptotic_arc_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.manuscript_dyadic_vertical"
#check @LinIsing.UISDC.Radial.Diagonal.manuscript_dyadic_vertical
#print axioms LinIsing.UISDC.Radial.Diagonal.manuscript_dyadic_vertical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.manuscript_dyadic_vertical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.manuscript_explicit_arc_orders"
#check @LinIsing.UISDC.Radial.Diagonal.manuscript_explicit_arc_orders
#print axioms LinIsing.UISDC.Radial.Diagonal.manuscript_explicit_arc_orders
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.manuscript_explicit_arc_orders"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.odd_extremal_primitive_trace"
#check @LinIsing.UISDC.Radial.Diagonal.odd_extremal_primitive_trace
#print axioms LinIsing.UISDC.Radial.Diagonal.odd_extremal_primitive_trace
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.odd_extremal_primitive_trace"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.physical_diagonal_full"
#check @LinIsing.UISDC.Radial.Diagonal.physical_diagonal_full
#print axioms LinIsing.UISDC.Radial.Diagonal.physical_diagonal_full
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.physical_diagonal_full"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.physical_diagonal_particle"
#check @LinIsing.UISDC.Radial.Diagonal.physical_diagonal_particle
#print axioms LinIsing.UISDC.Radial.Diagonal.physical_diagonal_particle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.physical_diagonal_particle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.physical_prime_power_HT"
#check @LinIsing.UISDC.Radial.Diagonal.physical_prime_power_HT
#print axioms LinIsing.UISDC.Radial.Diagonal.physical_prime_power_HT
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.physical_prime_power_HT"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.physical_prime_power_LT"
#check @LinIsing.UISDC.Radial.Diagonal.physical_prime_power_LT
#print axioms LinIsing.UISDC.Radial.Diagonal.physical_prime_power_LT
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.physical_prime_power_LT"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.physical_vertical_germ"
#check @LinIsing.UISDC.Radial.Diagonal.physical_vertical_germ
#print axioms LinIsing.UISDC.Radial.Diagonal.physical_vertical_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.physical_vertical_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_center_iff"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_center_iff
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_center_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_center_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_even_center_iff"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_even_center_iff
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_even_center_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_even_center_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_even_grid"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_even_grid
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_even_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_even_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_grid"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_grid
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_lcm_grid"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_lcm_grid
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_lcm_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_lcm_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_even_grid_empty"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_even_grid_empty
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_even_grid_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_even_grid_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_grid_empty"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_grid_empty
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_grid_empty
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_grid_empty"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_pair_trace_transport"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_pair_trace_transport
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_pair_trace_transport
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_pair_trace_transport"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_physical_obstruction"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_physical_obstruction
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_physical_obstruction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_physical_obstruction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.primitive_upper_polar"
#check @LinIsing.UISDC.Radial.Diagonal.primitive_upper_polar
#print axioms LinIsing.UISDC.Radial.Diagonal.primitive_upper_polar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.primitive_upper_polar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.reduced_diagonal_centers"
#check @LinIsing.UISDC.Radial.Diagonal.reduced_diagonal_centers
#print axioms LinIsing.UISDC.Radial.Diagonal.reduced_diagonal_centers
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.reduced_diagonal_centers"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.two_complex_constants"
#check @LinIsing.UISDC.Radial.Diagonal.two_complex_constants
#print axioms LinIsing.UISDC.Radial.Diagonal.two_complex_constants
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.two_complex_constants"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.upper_particle_real_limit"
#check @LinIsing.UISDC.Radial.Diagonal.upper_particle_real_limit
#print axioms LinIsing.UISDC.Radial.Diagonal.upper_particle_real_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.upper_particle_real_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.Diagonal.vertical_higher_energy"
#check @LinIsing.UISDC.Radial.Diagonal.vertical_higher_energy
#print axioms LinIsing.UISDC.Radial.Diagonal.vertical_higher_energy
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.Diagonal.vertical_higher_energy"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.FixedPrime.cos_sqrt_convex"
#check @LinIsing.UISDC.Radial.FixedPrime.cos_sqrt_convex
#print axioms LinIsing.UISDC.Radial.FixedPrime.cos_sqrt_convex
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.FixedPrime.cos_sqrt_convex"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.FixedPrime.every_quadrant_point_near"
#check @LinIsing.UISDC.Radial.FixedPrime.every_quadrant_point_near
#print axioms LinIsing.UISDC.Radial.FixedPrime.every_quadrant_point_near
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.FixedPrime.every_quadrant_point_near"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.FixedPrime.manuscript_fixed_unequal_prime_arc"
#check @LinIsing.UISDC.Radial.FixedPrime.manuscript_fixed_unequal_prime_arc
#print axioms LinIsing.UISDC.Radial.FixedPrime.manuscript_fixed_unequal_prime_arc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.FixedPrime.manuscript_fixed_unequal_prime_arc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.FixedPrime.mesh_end_gaps"
#check @LinIsing.UISDC.Radial.FixedPrime.mesh_end_gaps
#print axioms LinIsing.UISDC.Radial.FixedPrime.mesh_end_gaps
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.FixedPrime.mesh_end_gaps"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.FixedPrime.unequal_first_blocked"
#check @LinIsing.UISDC.Radial.FixedPrime.unequal_first_blocked
#print axioms LinIsing.UISDC.Radial.FixedPrime.unequal_first_blocked
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.FixedPrime.unequal_first_blocked"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.larger_modulus_excluded"
#check @LinIsing.UISDC.Radial.larger_modulus_excluded
#print axioms LinIsing.UISDC.Radial.larger_modulus_excluded
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.larger_modulus_excluded"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.log_two_point_modulus"
#check @LinIsing.UISDC.Radial.log_two_point_modulus
#print axioms LinIsing.UISDC.Radial.log_two_point_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.log_two_point_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.manuscript_high_from_top"
#check @LinIsing.UISDC.Radial.manuscript_high_from_top
#print axioms LinIsing.UISDC.Radial.manuscript_high_from_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.manuscript_high_from_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.manuscript_low_from_top"
#check @LinIsing.UISDC.Radial.manuscript_low_from_top
#print axioms LinIsing.UISDC.Radial.manuscript_low_from_top
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.manuscript_low_from_top"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.selected_amplitudes_ne_zero"
#check @LinIsing.UISDC.Radial.selected_amplitudes_ne_zero
#print axioms LinIsing.UISDC.Radial.selected_amplitudes_ne_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.selected_amplitudes_ne_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Radial.sqrt_two_point_modulus"
#check @LinIsing.UISDC.Radial.sqrt_two_point_modulus
#print axioms LinIsing.UISDC.Radial.sqrt_two_point_modulus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Radial.sqrt_two_point_modulus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.angular_log_scalar"
#check @LinIsing.UISDC.RealLattice.angular_log_scalar
#print axioms LinIsing.UISDC.RealLattice.angular_log_scalar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.angular_log_scalar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.axis_entire_extension"
#check @LinIsing.UISDC.RealLattice.axis_entire_extension
#print axioms LinIsing.UISDC.RealLattice.axis_entire_extension
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.axis_entire_extension"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.axis_higher_particles"
#check @LinIsing.UISDC.RealLattice.axis_higher_particles
#print axioms LinIsing.UISDC.RealLattice.axis_higher_particles
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.axis_higher_particles"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.bidisk_propagation"
#check @LinIsing.UISDC.RealLattice.bidisk_propagation
#print axioms LinIsing.UISDC.RealLattice.bidisk_propagation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.bidisk_propagation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.bulk_prefactor"
#check @LinIsing.UISDC.RealLattice.bulk_prefactor
#print axioms LinIsing.UISDC.RealLattice.bulk_prefactor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.bulk_prefactor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.compatible_angular_normalizations"
#check @LinIsing.UISDC.RealLattice.compatible_angular_normalizations
#print axioms LinIsing.UISDC.RealLattice.compatible_angular_normalizations
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.compatible_angular_normalizations"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.complete_real_angular"
#check @LinIsing.UISDC.RealLattice.complete_real_angular
#print axioms LinIsing.UISDC.RealLattice.complete_real_angular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.complete_real_angular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.complex_angular_site"
#check @LinIsing.UISDC.RealLattice.complex_angular_site
#print axioms LinIsing.UISDC.RealLattice.complex_angular_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.complex_angular_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.complex_scaled_site"
#check @LinIsing.UISDC.RealLattice.complex_scaled_site
#print axioms LinIsing.UISDC.RealLattice.complex_scaled_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.complex_scaled_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.cylinder_anisotropy_ratio"
#check @LinIsing.UISDC.RealLattice.cylinder_anisotropy_ratio
#print axioms LinIsing.UISDC.RealLattice.cylinder_anisotropy_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.cylinder_anisotropy_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.independent_chain_sum"
#check @LinIsing.UISDC.RealLattice.independent_chain_sum
#print axioms LinIsing.UISDC.RealLattice.independent_chain_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.independent_chain_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_first_lattice"
#check @LinIsing.UISDC.RealLattice.physical_first_lattice
#print axioms LinIsing.UISDC.RealLattice.physical_first_lattice
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_first_lattice"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_kernel_eq"
#check @LinIsing.UISDC.RealLattice.physical_kernel_eq
#print axioms LinIsing.UISDC.RealLattice.physical_kernel_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_kernel_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_local_compatible_roots"
#check @LinIsing.UISDC.RealLattice.physical_local_compatible_roots
#print axioms LinIsing.UISDC.RealLattice.physical_local_compatible_roots
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_local_compatible_roots"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_rectangle_identity"
#check @LinIsing.UISDC.RealLattice.physical_rectangle_identity
#print axioms LinIsing.UISDC.RealLattice.physical_rectangle_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_rectangle_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_site_zero_angle"
#check @LinIsing.UISDC.RealLattice.physical_site_zero_angle
#print axioms LinIsing.UISDC.RealLattice.physical_site_zero_angle
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_site_zero_angle"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.physical_x_axis"
#check @LinIsing.UISDC.RealLattice.physical_x_axis
#print axioms LinIsing.UISDC.RealLattice.physical_x_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.physical_x_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.positive_angular_scaling"
#check @LinIsing.UISDC.RealLattice.positive_angular_scaling
#print axioms LinIsing.UISDC.RealLattice.positive_angular_scaling
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.positive_angular_scaling"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.real_disk_identity"
#check @LinIsing.UISDC.RealLattice.real_disk_identity
#print axioms LinIsing.UISDC.RealLattice.real_disk_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.real_disk_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.real_scaled_site"
#check @LinIsing.UISDC.RealLattice.real_scaled_site
#print axioms LinIsing.UISDC.RealLattice.real_scaled_site
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.real_scaled_site"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.regular_physical_kernel"
#check @LinIsing.UISDC.RealLattice.regular_physical_kernel
#print axioms LinIsing.UISDC.RealLattice.regular_physical_kernel
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.regular_physical_kernel"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.section_eq"
#check @LinIsing.UISDC.RealLattice.section_eq
#print axioms LinIsing.UISDC.RealLattice.section_eq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.section_eq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.sum_horizontal"
#check @LinIsing.UISDC.RealLattice.sum_horizontal
#print axioms LinIsing.UISDC.RealLattice.sum_horizontal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.sum_horizontal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.summable_modes_at_zero"
#check @LinIsing.UISDC.RealLattice.summable_modes_at_zero
#print axioms LinIsing.UISDC.RealLattice.summable_modes_at_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.summable_modes_at_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealLattice.unscaled_angular_differentiable"
#check @LinIsing.UISDC.RealLattice.unscaled_angular_differentiable
#print axioms LinIsing.UISDC.RealLattice.unscaled_angular_differentiable
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealLattice.unscaled_angular_differentiable"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.equal_even_moments"
#check @LinIsing.UISDC.RealPlane.equal_even_moments
#print axioms LinIsing.UISDC.RealPlane.equal_even_moments
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.equal_even_moments"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.manuscript_from_sources"
#check @LinIsing.UISDC.RealPlane.manuscript_from_sources
#print axioms LinIsing.UISDC.RealPlane.manuscript_from_sources
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.manuscript_from_sources"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.periodic_is_plus"
#check @LinIsing.UISDC.RealPlane.periodic_is_plus
#print axioms LinIsing.UISDC.RealPlane.periodic_is_plus
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.periodic_is_plus"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.plane_axis_limit"
#check @LinIsing.UISDC.RealPlane.plane_axis_limit
#print axioms LinIsing.UISDC.RealPlane.plane_axis_limit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.plane_axis_limit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.real_spin_identification"
#check @LinIsing.UISDC.RealPlane.real_spin_identification
#print axioms LinIsing.UISDC.RealPlane.real_spin_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.real_spin_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.state_and_order_parameter"
#check @LinIsing.UISDC.RealPlane.state_and_order_parameter
#print axioms LinIsing.UISDC.RealPlane.state_and_order_parameter
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.state_and_order_parameter"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealPlane.unordered_plane_series"
#check @LinIsing.UISDC.RealPlane.unordered_plane_series
#print axioms LinIsing.UISDC.RealPlane.unordered_plane_series
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealPlane.unordered_plane_series"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealRadialCalculus.half_sharp_taylor_expansion"
#check @LinIsing.UISDC.RealRadialCalculus.half_sharp_taylor_expansion
#print axioms LinIsing.UISDC.RealRadialCalculus.half_sharp_taylor_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealRadialCalculus.half_sharp_taylor_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealRadialCalculus.jet_chain_weighted_taylor"
#check @LinIsing.UISDC.RealRadialCalculus.jet_chain_weighted_taylor
#print axioms LinIsing.UISDC.RealRadialCalculus.jet_chain_weighted_taylor
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealRadialCalculus.jet_chain_weighted_taylor"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RealRadialCalculus.log_sharp_taylor_expansion"
#check @LinIsing.UISDC.RealRadialCalculus.log_sharp_taylor_expansion
#print axioms LinIsing.UISDC.RealRadialCalculus.log_sharp_taylor_expansion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RealRadialCalculus.log_sharp_taylor_expansion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.component_on_side"
#check @LinIsing.UISDC.RegularFace.component_on_side
#print axioms LinIsing.UISDC.RegularFace.component_on_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.component_on_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.continue_kernel_line"
#check @LinIsing.UISDC.RegularFace.continue_kernel_line
#print axioms LinIsing.UISDC.RegularFace.continue_kernel_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.continue_kernel_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.double_analytic"
#check @LinIsing.UISDC.RegularFace.double_analytic
#print axioms LinIsing.UISDC.RegularFace.double_analytic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.double_analytic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.doubled_jacobian"
#check @LinIsing.UISDC.RegularFace.doubled_jacobian
#print axioms LinIsing.UISDC.RegularFace.doubled_jacobian
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.doubled_jacobian"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.edge_frontier_on_ball"
#check @LinIsing.UISDC.RegularFace.edge_frontier_on_ball
#print axioms LinIsing.UISDC.RegularFace.edge_frontier_on_ball
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.edge_frontier_on_ball"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.locally_flat_spectrum"
#check @LinIsing.UISDC.RegularFace.locally_flat_spectrum
#print axioms LinIsing.UISDC.RegularFace.locally_flat_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.locally_flat_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.manuscript_regular_faces"
#check @LinIsing.UISDC.RegularFace.manuscript_regular_faces
#print axioms LinIsing.UISDC.RegularFace.manuscript_regular_faces
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.manuscript_regular_faces"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.no_corner_product"
#check @LinIsing.UISDC.RegularFace.no_corner_product
#print axioms LinIsing.UISDC.RegularFace.no_corner_product
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.no_corner_product"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.noncollinear_on_first"
#check @LinIsing.UISDC.RegularFace.noncollinear_on_first
#print axioms LinIsing.UISDC.RegularFace.noncollinear_on_first
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.noncollinear_on_first"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.opposite_impossible"
#check @LinIsing.UISDC.RegularFace.opposite_impossible
#print axioms LinIsing.UISDC.RegularFace.opposite_impossible
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.opposite_impossible"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.other_factor_of_corner"
#check @LinIsing.UISDC.RegularFace.other_factor_of_corner
#print axioms LinIsing.UISDC.RegularFace.other_factor_of_corner
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.other_factor_of_corner"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.physical_area"
#check @LinIsing.UISDC.RegularFace.physical_area
#print axioms LinIsing.UISDC.RegularFace.physical_area
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.physical_area"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.physical_edge_chart"
#check @LinIsing.UISDC.RegularFace.physical_edge_chart
#print axioms LinIsing.UISDC.RegularFace.physical_edge_chart
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.physical_edge_chart"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.physical_edge_coordinates"
#check @LinIsing.UISDC.RegularFace.physical_edge_coordinates
#print axioms LinIsing.UISDC.RegularFace.physical_edge_coordinates
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.physical_edge_coordinates"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.physical_edge_side"
#check @LinIsing.UISDC.RegularFace.physical_edge_side
#print axioms LinIsing.UISDC.RegularFace.physical_edge_side
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.physical_edge_side"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.physical_regular_density"
#check @LinIsing.UISDC.RegularFace.physical_regular_density
#print axioms LinIsing.UISDC.RegularFace.physical_regular_density
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.physical_regular_density"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.prime_phase_mesh"
#check @LinIsing.UISDC.RegularFace.prime_phase_mesh
#print axioms LinIsing.UISDC.RegularFace.prime_phase_mesh
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.prime_phase_mesh"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.prime_points_first_face"
#check @LinIsing.UISDC.RegularFace.prime_points_first_face
#print axioms LinIsing.UISDC.RegularFace.prime_points_first_face
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.prime_points_first_face"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.regular_first_face"
#check @LinIsing.UISDC.RegularFace.regular_first_face
#print axioms LinIsing.UISDC.RegularFace.regular_first_face
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.regular_first_face"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.representation_unique"
#check @LinIsing.UISDC.RegularFace.representation_unique
#print axioms LinIsing.UISDC.RegularFace.representation_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.representation_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.strict_free"
#check @LinIsing.UISDC.RegularFace.strict_free
#print axioms LinIsing.UISDC.RegularFace.strict_free
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.strict_free"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.RegularFace.structure_of_regular"
#check @LinIsing.UISDC.RegularFace.structure_of_regular
#print axioms LinIsing.UISDC.RegularFace.structure_of_regular
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.RegularFace.structure_of_regular"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.ResolventAverage.joint_angular_square_average"
#check @LinIsing.UISDC.ResolventAverage.joint_angular_square_average
#print axioms LinIsing.UISDC.ResolventAverage.joint_angular_square_average
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.ResolventAverage.joint_angular_square_average"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.ResolventAverage.joint_cauchy_symmetric"
#check @LinIsing.UISDC.ResolventAverage.joint_cauchy_symmetric
#print axioms LinIsing.UISDC.ResolventAverage.joint_cauchy_symmetric
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.ResolventAverage.joint_cauchy_symmetric"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.ODE.exists_normalized_primitive"
#check @LinIsing.UISDC.SeparantProof.ODE.exists_normalized_primitive
#print axioms LinIsing.UISDC.SeparantProof.ODE.exists_normalized_primitive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.ODE.exists_normalized_primitive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.ODE.exists_solution_on_disk"
#check @LinIsing.UISDC.SeparantProof.ODE.exists_solution_on_disk
#print axioms LinIsing.UISDC.SeparantProof.ODE.exists_solution_on_disk
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.ODE.exists_solution_on_disk"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.arc_zero"
#check @LinIsing.UISDC.SeparantProof.arc_zero
#print axioms LinIsing.UISDC.SeparantProof.arc_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.arc_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.chart_germ_extends"
#check @LinIsing.UISDC.SeparantProof.chart_germ_extends
#print axioms LinIsing.UISDC.SeparantProof.chart_germ_extends
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.chart_germ_extends"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.corridor_connected"
#check @LinIsing.UISDC.SeparantProof.corridor_connected
#print axioms LinIsing.UISDC.SeparantProof.corridor_connected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.corridor_connected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.corridor_field_collars"
#check @LinIsing.UISDC.SeparantProof.corridor_field_collars
#print axioms LinIsing.UISDC.SeparantProof.corridor_field_collars
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.corridor_field_collars"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.differential_at_of_physical_arcs"
#check @LinIsing.UISDC.SeparantProof.differential_at_of_physical_arcs
#print axioms LinIsing.UISDC.SeparantProof.differential_at_of_physical_arcs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.differential_at_of_physical_arcs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.equal_temperature_holomorphic"
#check @LinIsing.UISDC.SeparantProof.equal_temperature_holomorphic
#print axioms LinIsing.UISDC.SeparantProof.equal_temperature_holomorphic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.equal_temperature_holomorphic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.extension_of_open_restriction"
#check @LinIsing.UISDC.SeparantProof.extension_of_open_restriction
#print axioms LinIsing.UISDC.SeparantProof.extension_of_open_restriction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.extension_of_open_restriction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.finiteJet_comp_hasDerivAt"
#check @LinIsing.UISDC.SeparantProof.finiteJet_comp_hasDerivAt
#print axioms LinIsing.UISDC.SeparantProof.finiteJet_comp_hasDerivAt
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.finiteJet_comp_hasDerivAt"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.holomorphic_ode_local_uniqueness"
#check @LinIsing.UISDC.SeparantProof.holomorphic_ode_local_uniqueness
#print axioms LinIsing.UISDC.SeparantProof.holomorphic_ode_local_uniqueness
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.holomorphic_ode_local_uniqueness"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_equal_scalar_germs"
#check @LinIsing.UISDC.SeparantProof.manuscript_equal_scalar_germs
#print axioms LinIsing.UISDC.SeparantProof.manuscript_equal_scalar_germs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.manuscript_equal_scalar_germs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_equal_temperature_germs"
#check @LinIsing.UISDC.SeparantProof.manuscript_equal_temperature_germs
#print axioms LinIsing.UISDC.SeparantProof.manuscript_equal_temperature_germs
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.manuscript_equal_temperature_germs"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_positive_s_energy_germ"
#check @LinIsing.UISDC.SeparantProof.manuscript_positive_s_energy_germ
#print axioms LinIsing.UISDC.SeparantProof.manuscript_positive_s_energy_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.manuscript_positive_s_energy_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_separant"
#check @LinIsing.UISDC.SeparantProof.manuscript_separant
#print axioms LinIsing.UISDC.SeparantProof.manuscript_separant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.manuscript_separant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_separant_rational"
#check @LinIsing.UISDC.SeparantProof.manuscript_separant_rational
#print axioms LinIsing.UISDC.SeparantProof.manuscript_separant_rational
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.manuscript_separant_rational"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.nonzero_separant_germ"
#check @LinIsing.UISDC.SeparantProof.nonzero_separant_germ
#print axioms LinIsing.UISDC.SeparantProof.nonzero_separant_germ
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.nonzero_separant_germ"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.obstruction_collar_of_jets"
#check @LinIsing.UISDC.SeparantProof.obstruction_collar_of_jets
#print axioms LinIsing.UISDC.SeparantProof.obstruction_collar_of_jets
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.obstruction_collar_of_jets"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.ode_continuation_across_collar"
#check @LinIsing.UISDC.SeparantProof.ode_continuation_across_collar
#print axioms LinIsing.UISDC.SeparantProof.ode_continuation_across_collar
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.ode_continuation_across_collar"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.topPolynomial_partial"
#check @LinIsing.UISDC.SeparantProof.topPolynomial_partial
#print axioms LinIsing.UISDC.SeparantProof.topPolynomial_partial
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.topPolynomial_partial"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.top_implicit"
#check @LinIsing.UISDC.SeparantProof.top_implicit
#print axioms LinIsing.UISDC.SeparantProof.top_implicit
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.top_implicit"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SeparantProof.uniform_holomorphic_ode_existence"
#check @LinIsing.UISDC.SeparantProof.uniform_holomorphic_ode_existence
#print axioms LinIsing.UISDC.SeparantProof.uniform_holomorphic_ode_existence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SeparantProof.uniform_holomorphic_ode_existence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SiteAnnulus.chosen_radius_safe"
#check @LinIsing.UISDC.SiteAnnulus.chosen_radius_safe
#print axioms LinIsing.UISDC.SiteAnnulus.chosen_radius_safe
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SiteAnnulus.chosen_radius_safe"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SiteAnnulus.common_annular_gap"
#check @LinIsing.UISDC.SiteAnnulus.common_annular_gap
#print axioms LinIsing.UISDC.SiteAnnulus.common_annular_gap
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SiteAnnulus.common_annular_gap"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SiteAnnulus.unit_nonvanishing"
#check @LinIsing.UISDC.SiteAnnulus.unit_nonvanishing
#print axioms LinIsing.UISDC.SiteAnnulus.unit_nonvanishing
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SiteAnnulus.unit_nonvanishing"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SiteAnnulus.unit_value"
#check @LinIsing.UISDC.SiteAnnulus.unit_value
#print axioms LinIsing.UISDC.SiteAnnulus.unit_value
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SiteAnnulus.unit_value"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.ImaginarySpectralPeriod.eq_int_pi"
#check @LinIsing.UISDC.SliceSpectrum.ImaginarySpectralPeriod.eq_int_pi
#print axioms LinIsing.UISDC.SliceSpectrum.ImaginarySpectralPeriod.eq_int_pi
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.ImaginarySpectralPeriod.eq_int_pi"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.analytic_comp_cosine_quartic"
#check @LinIsing.UISDC.SliceSpectrum.analytic_comp_cosine_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.analytic_comp_cosine_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.analytic_comp_cosine_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.analytic_comp_neg_cosine_quartic"
#check @LinIsing.UISDC.SliceSpectrum.analytic_comp_neg_cosine_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.analytic_comp_neg_cosine_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.analytic_comp_neg_cosine_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.anisotropic_opening_coefficient_pos"
#check @LinIsing.UISDC.SliceSpectrum.anisotropic_opening_coefficient_pos
#print axioms LinIsing.UISDC.SliceSpectrum.anisotropic_opening_coefficient_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.anisotropic_opening_coefficient_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.band"
#check @LinIsing.UISDC.SliceSpectrum.band
#print axioms LinIsing.UISDC.SliceSpectrum.band
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.band"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.collinear_both_edges"
#check @LinIsing.UISDC.SliceSpectrum.collinear_both_edges
#print axioms LinIsing.UISDC.SliceSpectrum.collinear_both_edges
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.collinear_both_edges"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.collinear_fixed_ratio_criterion"
#check @LinIsing.UISDC.SliceSpectrum.collinear_fixed_ratio_criterion
#print axioms LinIsing.UISDC.SliceSpectrum.collinear_fixed_ratio_criterion
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.collinear_fixed_ratio_criterion"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.collinear_spectral_line"
#check @LinIsing.UISDC.SliceSpectrum.collinear_spectral_line
#print axioms LinIsing.UISDC.SliceSpectrum.collinear_spectral_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.collinear_spectral_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.collinear_spectral_line_locally_finite"
#check @LinIsing.UISDC.SliceSpectrum.collinear_spectral_line_locally_finite
#print axioms LinIsing.UISDC.SliceSpectrum.collinear_spectral_line_locally_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.collinear_spectral_line_locally_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.collinear_unit_norm_spectral"
#check @LinIsing.UISDC.SliceSpectrum.collinear_unit_norm_spectral
#print axioms LinIsing.UISDC.SliceSpectrum.collinear_unit_norm_spectral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.collinear_unit_norm_spectral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.cos_residue"
#check @LinIsing.UISDC.SliceSpectrum.cos_residue
#print axioms LinIsing.UISDC.SliceSpectrum.cos_residue
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.cos_residue"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_first_edge_quartic"
#check @LinIsing.UISDC.SliceSpectrum.critical_first_edge_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.critical_first_edge_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_first_edge_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_inverse_profile_derivatives"
#check @LinIsing.UISDC.SliceSpectrum.critical_inverse_profile_derivatives
#print axioms LinIsing.UISDC.SliceSpectrum.critical_inverse_profile_derivatives
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_inverse_profile_derivatives"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_profile_derivatives"
#check @LinIsing.UISDC.SliceSpectrum.critical_profile_derivatives
#print axioms LinIsing.UISDC.SliceSpectrum.critical_profile_derivatives
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_profile_derivatives"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_second_edge_quartic"
#check @LinIsing.UISDC.SliceSpectrum.critical_second_edge_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.critical_second_edge_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_second_edge_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_spectral_width_quartic"
#check @LinIsing.UISDC.SliceSpectrum.critical_spectral_width_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.critical_spectral_width_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_spectral_width_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.critical_width_coefficient_identity"
#check @LinIsing.UISDC.SliceSpectrum.critical_width_coefficient_identity
#print axioms LinIsing.UISDC.SliceSpectrum.critical_width_coefficient_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.critical_width_coefficient_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.double_edge_unit_norm"
#check @LinIsing.UISDC.SliceSpectrum.double_edge_unit_norm
#print axioms LinIsing.UISDC.SliceSpectrum.double_edge_unit_norm
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.double_edge_unit_norm"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.equal_ratio_rightBand"
#check @LinIsing.UISDC.SliceSpectrum.equal_ratio_rightBand
#print axioms LinIsing.UISDC.SliceSpectrum.equal_ratio_rightBand
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.equal_ratio_rightBand"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.equation_locally_uniform"
#check @LinIsing.UISDC.SliceSpectrum.equation_locally_uniform
#print axioms LinIsing.UISDC.SliceSpectrum.equation_locally_uniform
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.equation_locally_uniform"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.finiteVolumeZeros_near"
#check @LinIsing.UISDC.SliceSpectrum.finiteVolumeZeros_near
#print axioms LinIsing.UISDC.SliceSpectrum.finiteVolumeZeros_near
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.finiteVolumeZeros_near"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.grid_equations_approximate"
#check @LinIsing.UISDC.SliceSpectrum.grid_equations_approximate
#print axioms LinIsing.UISDC.SliceSpectrum.grid_equations_approximate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.grid_equations_approximate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.imaginary"
#check @LinIsing.UISDC.SliceSpectrum.imaginary
#print axioms LinIsing.UISDC.SliceSpectrum.imaginary
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.imaginary"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.irrational_imaginary_spectral_period_eq_zero"
#check @LinIsing.UISDC.SliceSpectrum.irrational_imaginary_spectral_period_eq_zero
#print axioms LinIsing.UISDC.SliceSpectrum.irrational_imaginary_spectral_period_eq_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.irrational_imaginary_spectral_period_eq_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.irrational_spectrum_no_nonzero_period"
#check @LinIsing.UISDC.SliceSpectrum.irrational_spectrum_no_nonzero_period
#print axioms LinIsing.UISDC.SliceSpectrum.irrational_spectrum_no_nonzero_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.irrational_spectrum_no_nonzero_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.literal_grid_dense"
#check @LinIsing.UISDC.SliceSpectrum.literal_grid_dense
#print axioms LinIsing.UISDC.SliceSpectrum.literal_grid_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.literal_grid_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.negative_face_displacement"
#check @LinIsing.UISDC.SliceSpectrum.negative_face_displacement
#print axioms LinIsing.UISDC.SliceSpectrum.negative_face_displacement
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.negative_face_displacement"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.no_isolated_spectral_points"
#check @LinIsing.UISDC.SliceSpectrum.no_isolated_spectral_points
#print axioms LinIsing.UISDC.SliceSpectrum.no_isolated_spectral_points
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.no_isolated_spectral_points"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.odd_even_prime_volume_closures"
#check @LinIsing.UISDC.SliceSpectrum.odd_even_prime_volume_closures
#print axioms LinIsing.UISDC.SliceSpectrum.odd_even_prime_volume_closures
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.odd_even_prime_volume_closures"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.openingScaledCoth_strictMonoOn"
#check @LinIsing.UISDC.SliceSpectrum.openingScaledCoth_strictMonoOn
#print axioms LinIsing.UISDC.SliceSpectrum.openingScaledCoth_strictMonoOn
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.openingScaledCoth_strictMonoOn"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.physical_rouche_persistence"
#check @LinIsing.UISDC.SliceSpectrum.physical_rouche_persistence
#print axioms LinIsing.UISDC.SliceSpectrum.physical_rouche_persistence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.physical_rouche_persistence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.physical_width_quartic"
#check @LinIsing.UISDC.SliceSpectrum.physical_width_quartic
#print axioms LinIsing.UISDC.SliceSpectrum.physical_width_quartic
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.physical_width_quartic"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.primeRationalGrid_dense"
#check @LinIsing.UISDC.SliceSpectrum.primeRationalGrid_dense
#print axioms LinIsing.UISDC.SliceSpectrum.primeRationalGrid_dense
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.primeRationalGrid_dense"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.prime_volume_closure"
#check @LinIsing.UISDC.SliceSpectrum.prime_volume_closure
#print axioms LinIsing.UISDC.SliceSpectrum.prime_volume_closure
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.prime_volume_closure"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.rational_period"
#check @LinIsing.UISDC.SliceSpectrum.rational_period
#print axioms LinIsing.UISDC.SliceSpectrum.rational_period
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.rational_period"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.real_edge_equation_deriv"
#check @LinIsing.UISDC.SliceSpectrum.real_edge_equation_deriv
#print axioms LinIsing.UISDC.SliceSpectrum.real_edge_equation_deriv
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.real_edge_equation_deriv"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.reciprocal"
#check @LinIsing.UISDC.SliceSpectrum.reciprocal
#print axioms LinIsing.UISDC.SliceSpectrum.reciprocal
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.reciprocal"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.rightBand_endpoints"
#check @LinIsing.UISDC.SliceSpectrum.rightBand_endpoints
#print axioms LinIsing.UISDC.SliceSpectrum.rightBand_endpoints
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.rightBand_endpoints"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.rightBand_eq_Icc"
#check @LinIsing.UISDC.SliceSpectrum.rightBand_eq_Icc
#print axioms LinIsing.UISDC.SliceSpectrum.rightBand_eq_Icc
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.rightBand_eq_Icc"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.rouche_persistence"
#check @LinIsing.UISDC.SliceSpectrum.rouche_persistence
#print axioms LinIsing.UISDC.SliceSpectrum.rouche_persistence
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.rouche_persistence"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.rouche_zero_in_ball"
#check @LinIsing.UISDC.SliceSpectrum.rouche_zero_in_ball
#print axioms LinIsing.UISDC.SliceSpectrum.rouche_zero_in_ball
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.rouche_zero_in_ball"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.safe_to_finite"
#check @LinIsing.UISDC.SliceSpectrum.safe_to_finite
#print axioms LinIsing.UISDC.SliceSpectrum.safe_to_finite
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.safe_to_finite"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.selected_endpoint_on_line"
#check @LinIsing.UISDC.SliceSpectrum.selected_endpoint_on_line
#print axioms LinIsing.UISDC.SliceSpectrum.selected_endpoint_on_line
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.selected_endpoint_on_line"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.selected_negative_grid"
#check @LinIsing.UISDC.SliceSpectrum.selected_negative_grid
#print axioms LinIsing.UISDC.SliceSpectrum.selected_negative_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.selected_negative_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.selected_phase_negative_grid"
#check @LinIsing.UISDC.SliceSpectrum.selected_phase_negative_grid
#print axioms LinIsing.UISDC.SliceSpectrum.selected_phase_negative_grid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.selected_phase_negative_grid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_classification"
#check @LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_classification
#print axioms LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_classification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_classification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_reduced_ratio"
#check @LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_reduced_ratio
#print axioms LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_reduced_ratio
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_reduced_ratio"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.slab"
#check @LinIsing.UISDC.SliceSpectrum.slab
#print axioms LinIsing.UISDC.SliceSpectrum.slab
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.slab"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.spectral_period_re_zero"
#check @LinIsing.UISDC.SliceSpectrum.spectral_period_re_zero
#print axioms LinIsing.UISDC.SliceSpectrum.spectral_period_re_zero
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.spectral_period_re_zero"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.square_subset_closure_deletedPrimeCosineGrid"
#check @LinIsing.UISDC.SliceSpectrum.square_subset_closure_deletedPrimeCosineGrid
#print axioms LinIsing.UISDC.SliceSpectrum.square_subset_closure_deletedPrimeCosineGrid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.square_subset_closure_deletedPrimeCosineGrid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.square_subset_closure_primeCosineGrid"
#check @LinIsing.UISDC.SliceSpectrum.square_subset_closure_primeCosineGrid
#print axioms LinIsing.UISDC.SliceSpectrum.square_subset_closure_primeCosineGrid
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.square_subset_closure_primeCosineGrid"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.square_subset_closure_safeCosineParameters"
#check @LinIsing.UISDC.SliceSpectrum.square_subset_closure_safeCosineParameters
#print axioms LinIsing.UISDC.SliceSpectrum.square_subset_closure_safeCosineParameters
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.square_subset_closure_safeCosineParameters"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SliceSpectrum.symmetries"
#check @LinIsing.UISDC.SliceSpectrum.symmetries
#print axioms LinIsing.UISDC.SliceSpectrum.symmetries
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SliceSpectrum.symmetries"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralCollinear.polar_square"
#check @LinIsing.UISDC.SpectralCollinear.polar_square
#print axioms LinIsing.UISDC.SpectralCollinear.polar_square
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralCollinear.polar_square"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.affine_negative_inverse"
#check @LinIsing.UISDC.SpectralDisplacement.affine_negative_inverse
#print axioms LinIsing.UISDC.SpectralDisplacement.affine_negative_inverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.affine_negative_inverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.negative_face_derivative"
#check @LinIsing.UISDC.SpectralDisplacement.negative_face_derivative
#print axioms LinIsing.UISDC.SpectralDisplacement.negative_face_derivative
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.negative_face_derivative"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.odd_adjacent_index"
#check @LinIsing.UISDC.SpectralDisplacement.odd_adjacent_index
#print axioms LinIsing.UISDC.SpectralDisplacement.odd_adjacent_index
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.odd_adjacent_index"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.odd_multiples_frequent"
#check @LinIsing.UISDC.SpectralDisplacement.odd_multiples_frequent
#print axioms LinIsing.UISDC.SpectralDisplacement.odd_multiples_frequent
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.odd_multiples_frequent"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.rational_index_at_multiple"
#check @LinIsing.UISDC.SpectralDisplacement.rational_index_at_multiple
#print axioms LinIsing.UISDC.SpectralDisplacement.rational_index_at_multiple
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.rational_index_at_multiple"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralDisplacement.sampled_negative_inverse"
#check @LinIsing.UISDC.SpectralDisplacement.sampled_negative_inverse
#print axioms LinIsing.UISDC.SpectralDisplacement.sampled_negative_inverse
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralDisplacement.sampled_negative_inverse"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.div_real_pos"
#check @LinIsing.UISDC.SpectralLens.div_real_pos
#print axioms LinIsing.UISDC.SpectralLens.div_real_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.div_real_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.global_axis_root"
#check @LinIsing.UISDC.SpectralLens.global_axis_root
#print axioms LinIsing.UISDC.SpectralLens.global_axis_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.global_axis_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.high_closure_preconnected"
#check @LinIsing.UISDC.SpectralLens.high_closure_preconnected
#print axioms LinIsing.UISDC.SpectralLens.high_closure_preconnected
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.high_closure_preconnected"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.high_closure_strips"
#check @LinIsing.UISDC.SpectralLens.high_closure_strips
#print axioms LinIsing.UISDC.SpectralLens.high_closure_strips
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.high_closure_strips"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.negative_regular_physical_sheet"
#check @LinIsing.UISDC.SpectralLens.negative_regular_physical_sheet
#print axioms LinIsing.UISDC.SpectralLens.negative_regular_physical_sheet
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.negative_regular_physical_sheet"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.negative_regular_principal_root"
#check @LinIsing.UISDC.SpectralLens.negative_regular_principal_root
#print axioms LinIsing.UISDC.SpectralLens.negative_regular_principal_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.negative_regular_principal_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.physical_principal_root"
#check @LinIsing.UISDC.SpectralLens.physical_principal_root
#print axioms LinIsing.UISDC.SpectralLens.physical_principal_root
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.physical_principal_root"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.product_real_pos_on_lens"
#check @LinIsing.UISDC.SpectralLens.product_real_pos_on_lens
#print axioms LinIsing.UISDC.SpectralLens.product_real_pos_on_lens
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.product_real_pos_on_lens"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.ratio_normalization"
#check @LinIsing.UISDC.SpectralLens.ratio_normalization
#print axioms LinIsing.UISDC.SpectralLens.ratio_normalization
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.ratio_normalization"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.sinh_product_real"
#check @LinIsing.UISDC.SpectralLens.sinh_product_real
#print axioms LinIsing.UISDC.SpectralLens.sinh_product_real
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.sinh_product_real"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.SpectralLens.sinh_product_real_pos"
#check @LinIsing.UISDC.SpectralLens.sinh_product_real_pos
#print axioms LinIsing.UISDC.SpectralLens.sinh_product_real_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.SpectralLens.sinh_product_real_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.SourceData.manuscript_transfer"
#check @LinIsing.UISDC.Transfer.SourceData.manuscript_transfer
#print axioms LinIsing.UISDC.Transfer.SourceData.manuscript_transfer
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.SourceData.manuscript_transfer"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.SourceData.normal_jet_majorant"
#check @LinIsing.UISDC.Transfer.SourceData.normal_jet_majorant
#print axioms LinIsing.UISDC.Transfer.SourceData.normal_jet_majorant
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.SourceData.normal_jet_majorant"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.SourceData.particle_estimate"
#check @LinIsing.UISDC.Transfer.SourceData.particle_estimate
#print axioms LinIsing.UISDC.Transfer.SourceData.particle_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.SourceData.particle_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.power_eq_aggregate"
#check @LinIsing.UISDC.Transfer.power_eq_aggregate
#print axioms LinIsing.UISDC.Transfer.power_eq_aggregate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.power_eq_aggregate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.sine_weight_physical"
#check @LinIsing.UISDC.Transfer.sine_weight_physical
#print axioms LinIsing.UISDC.Transfer.sine_weight_physical
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.sine_weight_physical"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.total_momentum_lift"
#check @LinIsing.UISDC.Transfer.total_momentum_lift
#print axioms LinIsing.UISDC.Transfer.total_momentum_lift
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.total_momentum_lift"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Transfer.transfer_power_derivative_estimate"
#check @LinIsing.UISDC.Transfer.transfer_power_derivative_estimate
#print axioms LinIsing.UISDC.Transfer.transfer_power_derivative_estimate
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Transfer.transfer_power_derivative_estimate"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.approach_both_nonpositive"
#check @LinIsing.UISDC.WholeSpectrum.approach_both_nonpositive
#print axioms LinIsing.UISDC.WholeSpectrum.approach_both_nonpositive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.approach_both_nonpositive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.approach_zero_positive"
#check @LinIsing.UISDC.WholeSpectrum.approach_zero_positive
#print axioms LinIsing.UISDC.WholeSpectrum.approach_zero_positive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.approach_zero_positive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.connected_no_frontier"
#check @LinIsing.UISDC.WholeSpectrum.connected_no_frontier
#print axioms LinIsing.UISDC.WholeSpectrum.connected_no_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.connected_no_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.endpoint_representation"
#check @LinIsing.UISDC.WholeSpectrum.endpoint_representation
#print axioms LinIsing.UISDC.WholeSpectrum.endpoint_representation
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.endpoint_representation"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.exact_frontier"
#check @LinIsing.UISDC.WholeSpectrum.exact_frontier
#print axioms LinIsing.UISDC.WholeSpectrum.exact_frontier
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.exact_frontier"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.factor_neg"
#check @LinIsing.UISDC.WholeSpectrum.factor_neg
#print axioms LinIsing.UISDC.WholeSpectrum.factor_neg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.factor_neg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.factor_pos"
#check @LinIsing.UISDC.WholeSpectrum.factor_pos
#print axioms LinIsing.UISDC.WholeSpectrum.factor_pos
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.factor_pos"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.first_zero_approach"
#check @LinIsing.UISDC.WholeSpectrum.first_zero_approach
#print axioms LinIsing.UISDC.WholeSpectrum.first_zero_approach
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.first_zero_approach"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.high_component_labels"
#check @LinIsing.UISDC.WholeSpectrum.high_component_labels
#print axioms LinIsing.UISDC.WholeSpectrum.high_component_labels
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.high_component_labels"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.low_component_labels"
#check @LinIsing.UISDC.WholeSpectrum.low_component_labels
#print axioms LinIsing.UISDC.WholeSpectrum.low_component_labels
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.low_component_labels"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.manuscript_whole_spectrum"
#check @LinIsing.UISDC.WholeSpectrum.manuscript_whole_spectrum
#print axioms LinIsing.UISDC.WholeSpectrum.manuscript_whole_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.manuscript_whole_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.mixed_sign_spectral"
#check @LinIsing.UISDC.WholeSpectrum.mixed_sign_spectral
#print axioms LinIsing.UISDC.WholeSpectrum.mixed_sign_spectral
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.mixed_sign_spectral"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.normalized_high"
#check @LinIsing.UISDC.WholeSpectrum.normalized_high
#print axioms LinIsing.UISDC.WholeSpectrum.normalized_high
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.normalized_high"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.normalized_low"
#check @LinIsing.UISDC.WholeSpectrum.normalized_low
#print axioms LinIsing.UISDC.WholeSpectrum.normalized_low
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.normalized_low"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.peak_monotone"
#check @LinIsing.UISDC.WholeSpectrum.peak_monotone
#print axioms LinIsing.UISDC.WholeSpectrum.peak_monotone
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.peak_monotone"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.phase_component_at"
#check @LinIsing.UISDC.WholeSpectrum.phase_component_at
#print axioms LinIsing.UISDC.WholeSpectrum.phase_component_at
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.phase_component_at"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.positive_negative_mem"
#check @LinIsing.UISDC.WholeSpectrum.positive_negative_mem
#print axioms LinIsing.UISDC.WholeSpectrum.positive_negative_mem
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.positive_negative_mem"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.reflected_spectrum"
#check @LinIsing.UISDC.WholeSpectrum.reflected_spectrum
#print axioms LinIsing.UISDC.WholeSpectrum.reflected_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.reflected_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.shifted_component"
#check @LinIsing.UISDC.WholeSpectrum.shifted_component
#print axioms LinIsing.UISDC.WholeSpectrum.shifted_component
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.shifted_component"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.signed_component"
#check @LinIsing.UISDC.WholeSpectrum.signed_component
#print axioms LinIsing.UISDC.WholeSpectrum.signed_component
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.signed_component"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.spectrum_iff_nonpositive"
#check @LinIsing.UISDC.WholeSpectrum.spectrum_iff_nonpositive
#print axioms LinIsing.UISDC.WholeSpectrum.spectrum_iff_nonpositive
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.spectrum_iff_nonpositive"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.translated_spectrum"
#check @LinIsing.UISDC.WholeSpectrum.translated_spectrum
#print axioms LinIsing.UISDC.WholeSpectrum.translated_spectrum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.translated_spectrum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.WholeSpectrum.zero_monotone"
#check @LinIsing.UISDC.WholeSpectrum.zero_monotone
#print axioms LinIsing.UISDC.WholeSpectrum.zero_monotone
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.WholeSpectrum.zero_monotone"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Winding.shifted_gaussian_sum"
#check @LinIsing.UISDC.Winding.shifted_gaussian_sum
#print axioms LinIsing.UISDC.Winding.shifted_gaussian_sum
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Winding.shifted_gaussian_sum"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.Winding.windingDistance_isLeast"
#check @LinIsing.UISDC.Winding.windingDistance_isLeast
#print axioms LinIsing.UISDC.Winding.windingDistance_isLeast
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.Winding.windingDistance_isLeast"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.angularEnergy_offSegment"
#check @LinIsing.UISDC.angularEnergy_offSegment
#print axioms LinIsing.UISDC.angularEnergy_offSegment
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.angularEnergy_offSegment"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.complete_physical_main"
#check @LinIsing.UISDC.complete_physical_main
#print axioms LinIsing.UISDC.complete_physical_main
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.complete_physical_main"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.corner_identity"
#check @LinIsing.UISDC.corner_identity
#print axioms LinIsing.UISDC.corner_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.corner_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.diagonal_spectrum_iff"
#check @LinIsing.UISDC.diagonal_spectrum_iff
#print axioms LinIsing.UISDC.diagonal_spectrum_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.diagonal_spectrum_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.endpoint_factors_neg_of_low"
#check @LinIsing.UISDC.endpoint_factors_neg_of_low
#print axioms LinIsing.UISDC.endpoint_factors_neg_of_low
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.endpoint_factors_neg_of_low"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.endpoint_factors_pos_of_high"
#check @LinIsing.UISDC.endpoint_factors_pos_of_high
#print axioms LinIsing.UISDC.endpoint_factors_pos_of_high
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.endpoint_factors_pos_of_high"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.high_real_iff"
#check @LinIsing.UISDC.high_real_iff
#print axioms LinIsing.UISDC.high_real_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.high_real_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.joukowski_unit_iff"
#check @LinIsing.UISDC.joukowski_unit_iff
#print axioms LinIsing.UISDC.joukowski_unit_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.joukowski_unit_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.low_real_iff"
#check @LinIsing.UISDC.low_real_iff
#print axioms LinIsing.UISDC.low_real_iff
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.low_real_iff"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.magnetization_square_nonneg"
#check @LinIsing.UISDC.magnetization_square_nonneg
#print axioms LinIsing.UISDC.magnetization_square_nonneg
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.magnetization_square_nonneg"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.norm_p_sq"
#check @LinIsing.UISDC.norm_p_sq
#print axioms LinIsing.UISDC.norm_p_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.norm_p_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.norm_sinh_sq"
#check @LinIsing.UISDC.norm_sinh_sq
#print axioms LinIsing.UISDC.norm_sinh_sq
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.norm_sinh_sq"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.numerator_ne_zero_on_axis"
#check @LinIsing.UISDC.numerator_ne_zero_on_axis
#print axioms LinIsing.UISDC.numerator_ne_zero_on_axis
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.numerator_ne_zero_on_axis"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.offSpectrum_root_eq_diskRoot"
#check @LinIsing.UISDC.offSpectrum_root_eq_diskRoot
#print axioms LinIsing.UISDC.offSpectrum_root_eq_diskRoot
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.offSpectrum_root_eq_diskRoot"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.one_lt_norm_p_of_factors"
#check @LinIsing.UISDC.one_lt_norm_p_of_factors
#print axioms LinIsing.UISDC.one_lt_norm_p_of_factors
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.one_lt_norm_p_of_factors"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.onsite_subtraction"
#check @LinIsing.UISDC.onsite_subtraction
#print axioms LinIsing.UISDC.onsite_subtraction
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.onsite_subtraction"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physicalRoot_simple"
#check @LinIsing.UISDC.physicalRoot_simple
#print axioms LinIsing.UISDC.physicalRoot_simple
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physicalRoot_simple"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physicalRoot_spec"
#check @LinIsing.UISDC.physicalRoot_spec
#print axioms LinIsing.UISDC.physicalRoot_spec
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physicalRoot_spec"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physicalRoot_unique"
#check @LinIsing.UISDC.physicalRoot_unique
#print axioms LinIsing.UISDC.physicalRoot_unique
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physicalRoot_unique"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physical_functions"
#check @LinIsing.UISDC.physical_functions
#print axioms LinIsing.UISDC.physical_functions
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physical_functions"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physical_main"
#check @LinIsing.UISDC.physical_main
#print axioms LinIsing.UISDC.physical_main
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physical_main"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physical_moduli"
#check @LinIsing.UISDC.physical_moduli
#print axioms LinIsing.UISDC.physical_moduli
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physical_moduli"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.physical_real_identification"
#check @LinIsing.UISDC.physical_real_identification
#print axioms LinIsing.UISDC.physical_real_identification
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.physical_real_identification"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.realTwoSpin_origin"
#check @LinIsing.UISDC.realTwoSpin_origin
#print axioms LinIsing.UISDC.realTwoSpin_origin
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.realTwoSpin_origin"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|LinIsing.UISDC.real_profile_identity"
#check @LinIsing.UISDC.real_profile_identity
#print axioms LinIsing.UISDC.real_profile_identity
run_cmd Lean.logInfo "PAPER_ITEM_END|LinIsing.UISDC.real_profile_identity"
run_cmd Lean.logInfo "PAPER_ITEM_BEGIN|ODE_solution_unique_of_eventually"
#check @ODE_solution_unique_of_eventually
#print axioms ODE_solution_unique_of_eventually
run_cmd Lean.logInfo "PAPER_ITEM_END|ODE_solution_unique_of_eventually"
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/i|LinIsing.UISDC.Exhaustion.coupling_domains"
#print LinIsing.UISDC.Targets.couplingDomainsTarget
example : LinIsing.UISDC.Targets.couplingDomainsTarget := @LinIsing.UISDC.Exhaustion.coupling_domains
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/ii|LinIsing.UISDC.physical_functions"
#print LinIsing.UISDC.Targets.physicalFunctionsTarget
example : LinIsing.UISDC.External.publishedONGP → LinIsing.UISDC.Targets.physicalFunctionsTarget := @LinIsing.UISDC.physical_functions
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/iii|LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary"
#print LinIsing.UISDC.Targets.jointBoundaryTarget
example : LinIsing.UISDC.Targets.jointBoundaryTarget := @LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/iv|LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios"
#print LinIsing.UISDC.Targets.fixedRatioTarget
example : LinIsing.UISDC.Targets.fixedRatioTarget := @LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/v|LinIsing.UISDC.EqualRatio.equal_couplings"
#print LinIsing.UISDC.Targets.equalCouplingsTarget
example : LinIsing.UISDC.External.publishedONGP → LinIsing.UISDC.Targets.equalCouplingsTarget := @LinIsing.UISDC.EqualRatio.equal_couplings
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/vi|LinIsing.UISDC.FixedJets.manuscript_unified_vi"
#print LinIsing.UISDC.Quantitative.unifiedVITarget
example : LinIsing.UISDC.Quantitative.unifiedVITarget := @LinIsing.UISDC.FixedJets.manuscript_unified_vi
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/vii|LinIsing.UISDC.Quantitative.physical_sharp_asymptotics"
#print LinIsing.UISDC.Quantitative.unifiedVIITarget
example : LinIsing.UISDC.Quantitative.unifiedVIITarget := @LinIsing.UISDC.Quantitative.physical_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.thm:unified/viii|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence"
#print LinIsing.UISDC.Targets.differentialTranscendenceTarget
example : LinIsing.UISDC.Targets.differentialTranscendenceTarget := @LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.edge:new:budget|LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget"
#print LinIsing.UISDC.Collar.noncollinearBudgetTarget
example : LinIsing.UISDC.Collar.noncollinearBudgetTarget := @LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.iso:new:budget|LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget"
#print LinIsing.UISDC.Collar.isotropicBudgetTarget
example : LinIsing.UISDC.Collar.isotropicBudgetTarget := @LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.iso:new:radial:full|LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial"
#print LinIsing.UISDC.Radial.sharpRadialTarget
example : LinIsing.UISDC.Radial.sharpRadialTarget := @LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.neg:new:indicator|LinIsing.UISDC.Negative.physical_negative_indicator"
#print LinIsing.UISDC.Negative.negativeIndicatorTarget
example : LinIsing.UISDC.Negative.negativeIndicatorTarget := @LinIsing.UISDC.Negative.physical_negative_indicator
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.same-sequence|LinIsing.UISDC.Negative.physical_same_sequence"
#print LinIsing.UISDC.Negative.sameSequenceTarget
example : LinIsing.UISDC.Negative.sameSequenceTarget := @LinIsing.UISDC.Negative.physical_same_sequence
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.da:new:separant|LinIsing.UISDC.SeparantProof.manuscript_separant"
#print LinIsing.UISDC.Targets.separantCriterionTarget
example : LinIsing.UISDC.Targets.separantCriterionTarget := @LinIsing.UISDC.SeparantProof.manuscript_separant
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.da:radial|LinIsing.UISDC.Euler.manuscript_radial_derivation"
#print LinIsing.UISDC.Targets.radialDerivationTarget
example : LinIsing.UISDC.Targets.radialDerivationTarget := @LinIsing.UISDC.Euler.manuscript_radial_derivation
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.collar-side|LinIsing.UISDC.Orientation.collar_physical_side"
#print LinIsing.UISDC.Orientation.collarSidesTarget
example : LinIsing.UISDC.Orientation.collarSidesTarget := @LinIsing.UISDC.Orientation.collar_physical_side
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.negative-side|LinIsing.UISDC.Orientation.negative_physical_side"
#print LinIsing.UISDC.Orientation.negativeSidesTarget
example : LinIsing.UISDC.Orientation.negativeSidesTarget := @LinIsing.UISDC.Orientation.negative_physical_side
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.upper-mixed|LinIsing.UISDC.Orientation.upper_mixed_jets"
#print LinIsing.UISDC.Orientation.upperMixedTarget
example : LinIsing.UISDC.Orientation.upperMixedTarget := @LinIsing.UISDC.Orientation.upper_mixed_jets
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.lower-periods|LinIsing.UISDC.Orientation.lower_periods"
#print LinIsing.UISDC.Orientation.lowerPeriodsTarget
example : LinIsing.UISDC.Orientation.lowerPeriodsTarget := @LinIsing.UISDC.Orientation.lower_periods
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.lower-budget|LinIsing.UISDC.Orientation.lower_budget"
#print LinIsing.UISDC.Orientation.lowerBudgetTarget
example : LinIsing.UISDC.Orientation.lowerBudgetTarget := @LinIsing.UISDC.Orientation.lower_budget
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.lower-negative|LinIsing.UISDC.Orientation.lower_negative_family"
#print LinIsing.UISDC.Orientation.lowerNegativeTarget
example : LinIsing.UISDC.Orientation.lowerNegativeTarget := @LinIsing.UISDC.Orientation.lower_negative_family
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.lower-coordinate|LinIsing.UISDC.Orientation.lower_coordinate_transport"
#print LinIsing.UISDC.Orientation.lowerTransportTarget
example : LinIsing.UISDC.Orientation.lowerTransportTarget := @LinIsing.UISDC.Orientation.lower_coordinate_transport
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.negative-physical|LinIsing.UISDC.Orientation.negative_physical_indicator"
#print LinIsing.UISDC.Orientation.physicalNegativeTarget
example : LinIsing.UISDC.Orientation.physicalNegativeTarget := @LinIsing.UISDC.Orientation.negative_physical_indicator
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.negative-line|LinIsing.UISDC.Orientation.negative_line_indicators"
#print LinIsing.UISDC.Orientation.lineNegativeTarget
example : LinIsing.UISDC.Orientation.lineNegativeTarget := @LinIsing.UISDC.Orientation.negative_line_indicators
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.iii|LinIsing.UISDC.Orientation.manuscript_joint_boundary"
#print LinIsing.UISDC.Orientation.jointBoundaryTarget
example : LinIsing.UISDC.Orientation.jointBoundaryTarget := @LinIsing.UISDC.Orientation.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.vii|LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics"
#print LinIsing.UISDC.Orientation.sharpTarget
example : LinIsing.UISDC.Orientation.sharpTarget := @LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.eight|LinIsing.UISDC.complete_physical_main"
#print LinIsing.UISDC.Orientation.completePhysicalMainTarget
example : LinIsing.UISDC.Orientation.completePhysicalMainTarget := @LinIsing.UISDC.complete_physical_main
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.zero-dlr|LinIsing.UISDC.Gibbs.zero_magnetization_unique"
#print LinIsing.UISDC.Gibbs.zeroMagnetizationDLRTarget
example : LinIsing.UISDC.Gibbs.zeroMagnetizationDLRTarget := @LinIsing.UISDC.Gibbs.zero_magnetization_unique
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.ht-dlr|LinIsing.UISDC.Gibbs.high_dlr_unique"
#print LinIsing.UISDC.Gibbs.highDLRTarget
example : LinIsing.UISDC.Gibbs.highDLRTarget := @LinIsing.UISDC.Gibbs.high_dlr_unique
run_cmd Lean.logInfo "PAPER_EXPECTED|UISDC.repair-contract.ht-sites|LinIsing.UISDC.Gibbs.high_dlr_sites"
#print LinIsing.UISDC.Gibbs.highDLRSiteTarget
example : LinIsing.UISDC.Gibbs.highDLRSiteTarget := @LinIsing.UISDC.Gibbs.high_dlr_sites
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.EqualRatio.equal_couplings"
#print LinIsing.UISDC.EqualRatio.equal_couplings
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.EqualRatio.equal_couplings"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget"
#print LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Euler.manuscript_radial_derivation"
#print LinIsing.UISDC.Euler.manuscript_radial_derivation
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Euler.manuscript_radial_derivation"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Exhaustion.coupling_domains"
#print LinIsing.UISDC.Exhaustion.coupling_domains
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Exhaustion.coupling_domains"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.FixedJets.manuscript_unified_vi"
#print LinIsing.UISDC.FixedJets.manuscript_unified_vi
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.FixedJets.manuscript_unified_vi"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Gibbs.high_dlr_sites"
#print LinIsing.UISDC.Gibbs.high_dlr_sites
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Gibbs.high_dlr_sites"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Gibbs.high_dlr_unique"
#print LinIsing.UISDC.Gibbs.high_dlr_unique
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Gibbs.high_dlr_unique"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Gibbs.zero_magnetization_unique"
#print LinIsing.UISDC.Gibbs.zero_magnetization_unique
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Gibbs.zero_magnetization_unique"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Negative.physical_negative_indicator"
#print LinIsing.UISDC.Negative.physical_negative_indicator
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Negative.physical_negative_indicator"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Negative.physical_same_sequence"
#print LinIsing.UISDC.Negative.physical_same_sequence
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Negative.physical_same_sequence"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget"
#print LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.collar_physical_side"
#print LinIsing.UISDC.Orientation.collar_physical_side
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.collar_physical_side"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.lower_budget"
#print LinIsing.UISDC.Orientation.lower_budget
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.lower_budget"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.lower_coordinate_transport"
#print LinIsing.UISDC.Orientation.lower_coordinate_transport
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.lower_coordinate_transport"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.lower_negative_family"
#print LinIsing.UISDC.Orientation.lower_negative_family
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.lower_negative_family"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.lower_periods"
#print LinIsing.UISDC.Orientation.lower_periods
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.lower_periods"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.manuscript_joint_boundary"
#print LinIsing.UISDC.Orientation.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.manuscript_joint_boundary"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics"
#print LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.negative_line_indicators"
#print LinIsing.UISDC.Orientation.negative_line_indicators
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.negative_line_indicators"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.negative_physical_indicator"
#print LinIsing.UISDC.Orientation.negative_physical_indicator
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.negative_physical_indicator"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.negative_physical_side"
#print LinIsing.UISDC.Orientation.negative_physical_side
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.negative_physical_side"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Orientation.upper_mixed_jets"
#print LinIsing.UISDC.Orientation.upper_mixed_jets
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Orientation.upper_mixed_jets"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios"
#print LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary"
#print LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence"
#print LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Quantitative.physical_sharp_asymptotics"
#print LinIsing.UISDC.Quantitative.physical_sharp_asymptotics
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Quantitative.physical_sharp_asymptotics"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial"
#print LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.SeparantProof.manuscript_separant"
#print LinIsing.UISDC.SeparantProof.manuscript_separant
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.SeparantProof.manuscript_separant"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.complete_physical_main"
#print LinIsing.UISDC.complete_physical_main
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.complete_physical_main"
run_cmd Lean.logInfo "PAPER_PROOF_BEGIN|LinIsing.UISDC.physical_functions"
#print LinIsing.UISDC.physical_functions
run_cmd Lean.logInfo "PAPER_PROOF_END|LinIsing.UISDC.physical_functions"
#paper_dependency_graph "UISDC.graph.jsonl" [BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_analytic, BoundaryJets.Appendix.CollisionPeriodDecomposition.amplitude_zero, BoundaryJets.Appendix.collision_angular_stieltjes_reduction, BoundaryJets.Appendix.full_angular_square_profile, BoundaryJets.Appendix.gaussian_period_arbitrary_retention, BoundaryJets.Appendix.local_collision_half_decomposition, BoundaryJets.Appendix.local_collision_integer_decomposition, BoundaryJets.Appendix.local_collision_stieltjes, BoundaryJets.Appendix.local_period, BoundaryJets.Appendix.ordinary_partial_gaussian_integral, BoundaryJets.Differential.exists_analytic_implicit_branch, BoundaryJets.NegativeEdge.entropyPart_step_sharp, BoundaryJets.NegativeEdge.factorial_stirling_remainder_bounds, BoundaryJets.NegativeEdge.manuscript_nearest_saddle_orders, BoundaryJets.NegativeEdge.physical_model_midpoint_bounded, BoundaryJets.Physical.finite_ising_covariance_antitone, BoundaryJets.Physical.finite_ising_covariance_derivative, BoundaryJets.Physical.finite_ising_uniform_concave, BoundaryJets.Physical.finite_ising_uniform_response, BoundaryJets.Physical.finite_ising_uniform_secant_bound, BoundaryJets.Tails.TransferCollarInput.boundaryJet_log_modulus, BoundaryJets.Tails.TransferCollarInput.boundaryJet_sqrt_modulus, BoundaryJets.Tails.TransferCollarInput.continuous_closed_collar_jet, BoundaryJets.Tails.TransferCollarInput.exists_uniform_jet_majorant, BoundaryJets.Tails.TransferCollarInput.fullSum_analytic, BoundaryJets.Tails.TransferCollarInput.lower_boundaryJet_lipschitz, BoundaryJets.Tails.TransferDiskInput.coefficient_jet_explicit, BoundaryJets.Tails.TransferDiskInput.coefficient_norm_local, BoundaryJets.Tails.analyticAt_integral_of_common_bounded_disk, BoundaryJets.Tails.liftedDensity_integral, BoundaryJets.Tails.quantitative_transfer_rate, BoundaryJets.Tails.torus_gaussian_all_lifts, BoundaryJets.Tails.transfer_double_log_modulus, BoundaryJets.Tails.transfer_double_sqrt_modulus, BoundaryJets.Tails.transfer_pseries_summable, IsPreconnected.subset_connectedComponentIn, IsingManuscript.UISDC.Shape.affineCoordinates_total, IsingManuscript.UISDC.Shape.mixedPair_identity, IsingManuscript.UISDC.Shape.pair_squareDifferences, IsingManuscript.UISDC.Shape.quadratic_translate, IsingManuscript.UISDC.Shape.quadratic_translate_centered, IsingManuscript.UISDC.Shape.quarticFlux, IsingManuscript.UISDC.Shape.sum_append_last, IsingManuscript.UISDC.Shape.vandermondeSq_translate, IsingManuscript.UISDC.adjacent_resonant_index_step, IsingManuscript.UISDC.fullBlock_shapeExponent, IsingManuscript.UISDC.highestTailDerivative_spec, IsingManuscript.UISDC.localPeriod_singular_order_gap, IsingManuscript.UISDC.odd_resonant_indices, IsingManuscript.UISDC.radialOrder_admissible_in_higher_tail, IsingManuscript.UISDC.radialOrder_eq_highestTail_add, IsingManuscript.UISDC.shapeExponent_retained_monotone, IsingManuscript.UISDC.sharpTail_exponent_gap, LinIsing.ISO.actual_particle_site_sum, LinIsing.ISO.analytic_product_chain_jet, LinIsing.ISO.angular_taylor_coeffs, LinIsing.ISO.diskRoot_spec, LinIsing.ISO.endpoint_phase_inequality, LinIsing.ISO.iterated_conjugated, LinIsing.ISO.least_relation_exists, LinIsing.ISO.least_separant_germ_nonzero, LinIsing.ISO.order_without_collision_extension, LinIsing.ISO.particle_reflection, LinIsing.ISO.phase_graph_pointwise, LinIsing.ISO.physical_contour_gaps, LinIsing.ISO.physical_phase_estimate, LinIsing.ISO.physical_site_disk_germs, LinIsing.ISO.rational_germ_iff_cleared, LinIsing.ISO.rational_germ_of_polynomial, LinIsing.ISO.schwarz_reflect_zero_trace, LinIsing.ISO.small_particle_bound, LinIsing.ISO.stable_transfer_gap, LinIsing.ISO.torusMean_annular, LinIsing.ISO.torus_physical_residues, LinIsing.ISO.twice_pairCount_add, LinIsing.ManuscriptCauchy.cleared_formula, LinIsing.ManuscriptCauchy.column_degree, LinIsing.ManuscriptCauchy.evaluation_matrix, LinIsing.ManuscriptCauchy.kernel_cauchy, LinIsing.ManuscriptCauchy.reciprocal_step, LinIsing.ManuscriptCauchy.two_alternants, LinIsing.ManuscriptCauchy.two_family_cauchy, LinIsing.ManuscriptContours.all_coordinate_change, LinIsing.ManuscriptContours.angleBox_independent, LinIsing.ManuscriptContours.annular_angle_integral, LinIsing.ManuscriptContours.annular_circle_average, LinIsing.ManuscriptContours.coordinate_change, LinIsing.ManuscriptHadamard.row_bound_by_entry, LinIsing.ManuscriptHadamard.row_hadamard, LinIsing.UISDC.AnalyticDivision.divide_coordinate, LinIsing.UISDC.AnalyticDivision.factor_along_root, LinIsing.UISDC.Angular.pair_eq_sinh, LinIsing.UISDC.Angular.root_of_decaying, LinIsing.UISDC.Beta.radial_integral_positive, LinIsing.UISDC.Beta.slitIntegral_analytic, LinIsing.UISDC.Beta.slitIntegral_differentiableAt, LinIsing.UISDC.Beta.slitIntegral_formula, LinIsing.UISDC.Beta.slit_compact_denominator, LinIsing.UISDC.Branches.high_axis_zeros, LinIsing.UISDC.Branches.low_axis_nonzero, LinIsing.UISDC.Branches.positive_restriction, LinIsing.UISDC.Branches.prefix_analytic, LinIsing.UISDC.Branches.prefix_fourth_power, LinIsing.UISDC.Branches.radicand_in_right_halfplane, LinIsing.UISDC.CircleLogs.analytic_log_submean, LinIsing.UISDC.CircleLogs.deleted_numerator_lower, LinIsing.UISDC.CircleLogs.denominator_mean, LinIsing.UISDC.CircleLogs.numerator_mean, LinIsing.UISDC.CircleLogs.restore_numerators, LinIsing.UISDC.Cluster.absorb_row_gaussian, LinIsing.UISDC.Cluster.angular_row_absorption, LinIsing.UISDC.Cluster.cluster_decay, LinIsing.UISDC.Cluster.complete_all_hadamard, LinIsing.UISDC.Cluster.complete_gaussian, LinIsing.UISDC.Cluster.deleted_root_gaussian, LinIsing.UISDC.Cluster.deletion_on_polydisk, LinIsing.UISDC.Cluster.divided_block_identity, LinIsing.UISDC.Cluster.divided_block_quotient, LinIsing.UISDC.Cluster.manuscript_pair_estimate, LinIsing.UISDC.Cluster.norm_complete_det, LinIsing.UISDC.Cluster.ordinary_complete_gaussian, LinIsing.UISDC.Cluster.ordinary_is_pair_limit, LinIsing.UISDC.Cluster.ordinary_pair_square, LinIsing.UISDC.Cluster.pair_limit_allowed, LinIsing.UISDC.Cluster.physical_pair_estimate, LinIsing.UISDC.Cluster.root_gaussian, LinIsing.UISDC.Cluster.subarray_allowed, LinIsing.UISDC.Cluster.unordered_block, LinIsing.UISDC.Collar.exceptional_grid_value, LinIsing.UISDC.Collar.excluded_head_finite, LinIsing.UISDC.Collar.horizontal_double_derivative, LinIsing.UISDC.Collar.physical_horizontal_tail_derivative, LinIsing.UISDC.Components.chart_agreement, LinIsing.UISDC.Components.dense_obstructions, LinIsing.UISDC.Components.high_frontier_spectral, LinIsing.UISDC.Components.inward_component, LinIsing.UISDC.Components.joint_components, LinIsing.UISDC.Components.joint_dense_obstructions, LinIsing.UISDC.Components.joint_high_inward, LinIsing.UISDC.Components.local_agreement_closure, LinIsing.UISDC.Components.low_frontier_spectral, LinIsing.UISDC.Components.no_unramified_first_exit, LinIsing.UISDC.Components.physical_component, LinIsing.UISDC.Components.real_point_out, LinIsing.UISDC.Components.slice_components, LinIsing.UISDC.Components.slice_dense_obstructions, LinIsing.UISDC.DomainTopology.high_contractible, LinIsing.UISDC.DomainTopology.high_open, LinIsing.UISDC.DomainTopology.high_star, LinIsing.UISDC.DomainTopology.low_contractible, LinIsing.UISDC.DomainTopology.low_open, LinIsing.UISDC.EdgeSymmetry.reflected_prefix, LinIsing.UISDC.EdgeSymmetry.reflected_sites, LinIsing.UISDC.EdgeSymmetry.reflected_susceptibility, LinIsing.UISDC.EdgeSymmetry.swapped_sites, LinIsing.UISDC.EdgeSymmetry.swapped_susceptibility, LinIsing.UISDC.Endpoint.endpoint_mem_spectrum, LinIsing.UISDC.Endpoint.full_endpoint_equivalence, LinIsing.UISDC.Endpoint.positive_incidence, LinIsing.UISDC.EnergyField.energy_field_derivative, LinIsing.UISDC.EnergyField.negative_local_upper, LinIsing.UISDC.EnergyField.physical_plus_right_derivative, LinIsing.UISDC.EnergyField.reflected_plus_order, LinIsing.UISDC.EnergyField.temperature_slice_energy, LinIsing.UISDC.EnergyField.two_sided_from_flip, LinIsing.UISDC.EqualRatio.Fourier.angular_abs_sum_square_le, LinIsing.UISDC.EqualRatio.Fourier.fejerEndpointGroups_card, LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_finite, LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_periodDistance, LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_norm_sine, LinIsing.UISDC.EqualRatio.Fourier.fejerKernel_sine, LinIsing.UISDC.EqualRatio.Fourier.fejer_actual_site_density_group, LinIsing.UISDC.EqualRatio.Fourier.fejer_center_weight_sum, LinIsing.UISDC.EqualRatio.Fourier.fejer_direction_grouping, LinIsing.UISDC.EqualRatio.Fourier.fejer_endpoints_norm_bound, LinIsing.UISDC.EqualRatio.Fourier.fejer_gaussian_localization, LinIsing.UISDC.EqualRatio.Fourier.fejer_periodic_separated_sum, LinIsing.UISDC.EqualRatio.Fourier.fejer_sector_sum_bound, LinIsing.UISDC.EqualRatio.Fourier.graph_density_integrable, LinIsing.UISDC.EqualRatio.Fourier.periodDistance_sine_bound, LinIsing.UISDC.EqualRatio.Fourier.physical_center_weight_sum, LinIsing.UISDC.EqualRatio.Fourier.physical_centers_exist, LinIsing.UISDC.EqualRatio.Fourier.physical_group_graph, LinIsing.UISDC.EqualRatio.Fourier.physical_slope_lipschitz, LinIsing.UISDC.EqualRatio.Fourier.round_phase_mem_transferLiftIndices, LinIsing.UISDC.EqualRatio.Fourier.signed_group_graph, LinIsing.UISDC.EqualRatio.Fourier.stationary_fejer_nat_group_sum, LinIsing.UISDC.EqualRatio.Fourier.stationary_group_phase_separation, LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_log_modulus, LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.boundaryJet_sqrt_modulus, LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.lower_boundaryJet_lipschitz, LinIsing.UISDC.EqualRatio.Summation.ShellCollarData.particleJet_uniform_gaussian, LinIsing.UISDC.EqualRatio.actual_equal_physical_seeds, LinIsing.UISDC.EqualRatio.actual_graph_density_bound, LinIsing.UISDC.EqualRatio.actual_square_modes, LinIsing.UISDC.EqualRatio.all_signed_square_shells, LinIsing.UISDC.EqualRatio.both_circle_reflection, LinIsing.UISDC.EqualRatio.both_constrained_shifts, LinIsing.UISDC.EqualRatio.both_particle_neg_energy, LinIsing.UISDC.EqualRatio.both_particle_upper_reflection, LinIsing.UISDC.EqualRatio.both_real_identifications, LinIsing.UISDC.EqualRatio.character_radius_sector, LinIsing.UISDC.EqualRatio.common_coefficient, LinIsing.UISDC.EqualRatio.common_density, LinIsing.UISDC.EqualRatio.common_pair, LinIsing.UISDC.EqualRatio.common_root, LinIsing.UISDC.EqualRatio.compact_graph_filled, LinIsing.UISDC.EqualRatio.descended_analytic, LinIsing.UISDC.EqualRatio.diagonal_bond_sum, LinIsing.UISDC.EqualRatio.diagonal_coefficients, LinIsing.UISDC.EqualRatio.diagonal_finite_field, LinIsing.UISDC.EqualRatio.diagonal_finite_pair, LinIsing.UISDC.EqualRatio.diagonal_gibbs_mean, LinIsing.UISDC.EqualRatio.diagonal_published_site, LinIsing.UISDC.EqualRatio.diagonal_spectral_data, LinIsing.UISDC.EqualRatio.energy_field_on_cover, LinIsing.UISDC.EqualRatio.equal_connected_lattice, LinIsing.UISDC.EqualRatio.equal_couplings, LinIsing.UISDC.EqualRatio.equal_particle, LinIsing.UISDC.EqualRatio.equal_radius, LinIsing.UISDC.EqualRatio.equal_real_space_coefficient, LinIsing.UISDC.EqualRatio.equal_regions, LinIsing.UISDC.EqualRatio.equal_temperature_field, LinIsing.UISDC.EqualRatio.exponential_preimage, LinIsing.UISDC.EqualRatio.exterior_cover_fibers, LinIsing.UISDC.EqualRatio.exterior_normalization, LinIsing.UISDC.EqualRatio.exterior_on_physical_line, LinIsing.UISDC.EqualRatio.far_two_density, LinIsing.UISDC.EqualRatio.far_two_integral, LinIsing.UISDC.EqualRatio.field_from_long_input, LinIsing.UISDC.EqualRatio.finite_head_disk, LinIsing.UISDC.EqualRatio.full_budget_moduli, LinIsing.UISDC.EqualRatio.graph_cubature_gaussian, LinIsing.UISDC.EqualRatio.graph_fejer_localization, LinIsing.UISDC.EqualRatio.graph_pair_limit, LinIsing.UISDC.EqualRatio.graph_retained_zeros, LinIsing.UISDC.EqualRatio.graph_site_and_group, LinIsing.UISDC.EqualRatio.high_biholomorphism, LinIsing.UISDC.EqualRatio.high_frontier_norm, LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_bound, LinIsing.UISDC.EqualRatio.isotropic_coefficient_far_isBigO, LinIsing.UISDC.EqualRatio.isotropic_complete_first, LinIsing.UISDC.EqualRatio.isotropic_even_coefficient_reflection, LinIsing.UISDC.EqualRatio.isotropic_far_tail_bound, LinIsing.UISDC.EqualRatio.isotropic_high_eighth_order, LinIsing.UISDC.EqualRatio.isotropic_high_fourth_root_bound, LinIsing.UISDC.EqualRatio.isotropic_high_tail_identity, LinIsing.UISDC.EqualRatio.isotropic_low_even_from_particles, LinIsing.UISDC.EqualRatio.isotropic_low_sixth_from_haar_and_parity, LinIsing.UISDC.EqualRatio.isotropic_low_sixth_order, LinIsing.UISDC.EqualRatio.isotropic_low_tail_identity, LinIsing.UISDC.EqualRatio.lens_onto_disk, LinIsing.UISDC.EqualRatio.literal_shell_four_sides, LinIsing.UISDC.EqualRatio.literal_shell_sector_sum, LinIsing.UISDC.EqualRatio.literal_signed_site_shell, LinIsing.UISDC.EqualRatio.low_covering, LinIsing.UISDC.EqualRatio.manuscript_coefficient, LinIsing.UISDC.EqualRatio.manuscript_equal_cover, LinIsing.UISDC.EqualRatio.manuscript_isotropic_budget, LinIsing.UISDC.EqualRatio.manuscript_low_onsite, LinIsing.UISDC.EqualRatio.normalized_angular_identity, LinIsing.UISDC.EqualRatio.normalized_diagonal_phase, LinIsing.UISDC.EqualRatio.onsite_analytic, LinIsing.UISDC.EqualRatio.onsite_real, LinIsing.UISDC.EqualRatio.origin_all_jets, LinIsing.UISDC.EqualRatio.origin_disk_envelope, LinIsing.UISDC.EqualRatio.origin_particle_taylor, LinIsing.UISDC.EqualRatio.outside_biholomorphism, LinIsing.UISDC.EqualRatio.particle_deck, LinIsing.UISDC.EqualRatio.particle_filter_uniform, LinIsing.UISDC.EqualRatio.physical_equal_forms, LinIsing.UISDC.EqualRatio.physical_equal_universal_cover, LinIsing.UISDC.EqualRatio.physical_high_origin, LinIsing.UISDC.EqualRatio.physical_scalar_analytic_identity, LinIsing.UISDC.EqualRatio.physical_sector_all_jets, LinIsing.UISDC.EqualRatio.physical_sector_disk_envelope, LinIsing.UISDC.EqualRatio.positive_square_modes, LinIsing.UISDC.EqualRatio.published_equal_seed, LinIsing.UISDC.EqualRatio.real_diagonal_origin, LinIsing.UISDC.EqualRatio.real_diagonal_particle, LinIsing.UISDC.EqualRatio.real_disk_extension_locally, LinIsing.UISDC.EqualRatio.real_graph_gaussian_cube_le, LinIsing.UISDC.EqualRatio.real_graph_gaussian_integral, LinIsing.UISDC.EqualRatio.real_reduced_identity, LinIsing.UISDC.EqualRatio.reciprocalLow, LinIsing.UISDC.EqualRatio.reciprocal_low_analytic, LinIsing.UISDC.EqualRatio.reciprocal_low_even, LinIsing.UISDC.EqualRatio.reciprocal_low_even_taylor, LinIsing.UISDC.EqualRatio.reciprocal_low_fourth_bound, LinIsing.UISDC.EqualRatio.reciprocal_low_leading, LinIsing.UISDC.EqualRatio.reciprocal_low_odd_derivative, LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_factorization, LinIsing.UISDC.EqualRatio.reciprocal_low_sixth_from_even_taylor, LinIsing.UISDC.EqualRatio.reciprocal_parity_normal_taylor, LinIsing.UISDC.EqualRatio.reciprocal_two_particle_leading, LinIsing.UISDC.EqualRatio.reflected_energy_jet, LinIsing.UISDC.EqualRatio.shell_cauchy_preserving_height, LinIsing.UISDC.EqualRatio.signed_common_coefficient, LinIsing.UISDC.EqualRatio.signed_common_density, LinIsing.UISDC.EqualRatio.signed_exceptions_eq, LinIsing.UISDC.EqualRatio.signed_fourier_lattice, LinIsing.UISDC.EqualRatio.signed_one_particle, LinIsing.UISDC.EqualRatio.signed_regular_coefficient, LinIsing.UISDC.EqualRatio.sin_sq_full_circle_complex, LinIsing.UISDC.EqualRatio.sinh_fibers, LinIsing.UISDC.EqualRatio.site_eq_sector, LinIsing.UISDC.EqualRatio.squareSidePoint_inj, LinIsing.UISDC.EqualRatio.squareSidePoint_surj, LinIsing.UISDC.EqualRatio.sum_sinh, LinIsing.UISDC.EqualRatio.symmetric_integer_natAbs_sum, LinIsing.UISDC.EqualRatio.twoParticleFactor_second_error, LinIsing.UISDC.EqualRatio.twoParticleHaarMean, LinIsing.UISDC.EqualRatio.two_particle_haar_mean_bound, LinIsing.UISDC.EqualRatio.uniform_graph_filled, LinIsing.UISDC.Euler.clearing_identity, LinIsing.UISDC.Euler.coefficient_fractions_exist, LinIsing.UISDC.Euler.euler_iterate_holomorphic, LinIsing.UISDC.Euler.evaluate_normal_polynomial, LinIsing.UISDC.Euler.evaluate_ordinary_polynomial, LinIsing.UISDC.Euler.flattened_relation_nonzero, LinIsing.UISDC.Euler.fraction_value_independent, LinIsing.UISDC.Euler.line_cleared_of_rational, LinIsing.UISDC.Euler.manuscript_radial_derivation, LinIsing.UISDC.Euler.manuscript_radial_over_fraction_field, LinIsing.UISDC.Euler.normal_polynomial_ne_zero, LinIsing.UISDC.Euler.ordinary_polynomial_ne_zero, LinIsing.UISDC.Euler.ordinary_to_euler_over_rational_field, LinIsing.UISDC.Euler.physical_radial_transcendence, LinIsing.UISDC.Euler.physical_rational_radial, LinIsing.UISDC.Euler.physical_slice_euler, LinIsing.UISDC.Euler.physical_slice_euler_iterates, LinIsing.UISDC.Euler.polynomial_frequently_regular, LinIsing.UISDC.Euler.primitive_identity_on_domain, LinIsing.UISDC.Euler.primitive_identity_on_slice, LinIsing.UISDC.Euler.primitive_normal_polynomial, LinIsing.UISDC.Euler.propagate_radial_polynomial, LinIsing.UISDC.Euler.radial_transcendence_from_fixed_line, LinIsing.UISDC.Euler.rational_radial_from_fixed_line, LinIsing.UISDC.Euler.rational_radial_iff_cleared, LinIsing.UISDC.Euler.rational_radial_impossible, LinIsing.UISDC.Euler.restore_on_prescribed_line, LinIsing.UISDC.Euler.stirling_matrix_det, LinIsing.UISDC.Euler.stirling_matrix_unit, LinIsing.UISDC.Euler.stirling_sum_step, LinIsing.UISDC.Euler.temperature_iterates, LinIsing.UISDC.Euler.temperature_matrix_action, LinIsing.UISDC.Euler.weighted_jet_derivative, LinIsing.UISDC.Euler.weighted_jet_euler, LinIsing.UISDC.Exhaustion.compact_sublevel, LinIsing.UISDC.Exhaustion.coupling_domains, LinIsing.UISDC.Exhaustion.line_submean, LinIsing.UISDC.Exhaustion.physical_pseudoconvex, LinIsing.UISDC.External.ongp_origin, LinIsing.UISDC.External.ongp_plus_onsite, LinIsing.UISDC.External.published_oneBody, LinIsing.UISDC.External.published_pair, LinIsing.UISDC.External.published_root_is_angular, LinIsing.UISDC.External.realW_gt_one, LinIsing.UISDC.FixedJets.all_order_arc_congr, LinIsing.UISDC.FixedJets.all_order_chart_transport, LinIsing.UISDC.FixedJets.all_order_physical_normalization, LinIsing.UISDC.FixedJets.all_upper_jets_reflected, LinIsing.UISDC.FixedJets.arc_from_physical_normalization, LinIsing.UISDC.FixedJets.full_angular_jet_disk, LinIsing.UISDC.FixedJets.manuscript_boundary_derivatives, LinIsing.UISDC.FixedJets.manuscript_finite_physical_jets, LinIsing.UISDC.FixedJets.manuscript_negative_curve_all_orders, LinIsing.UISDC.FixedJets.manuscript_negative_temperature_all_orders, LinIsing.UISDC.FixedJets.manuscript_unequal_temperature_jets, LinIsing.UISDC.FixedJets.manuscript_unified_vi, LinIsing.UISDC.FixedJets.negative_odd_disk, LinIsing.UISDC.FixedJets.negative_upper_physical_data, LinIsing.UISDC.FixedJets.oriented_line_susceptibility, LinIsing.UISDC.FixedJets.physical_chart_transport, LinIsing.UISDC.FixedJets.prime_head_allowed, LinIsing.UISDC.FixedJets.reflect_frontier, LinIsing.UISDC.FixedJets.reflect_represents, LinIsing.UISDC.FixedJets.upper_prescribed_edge, LinIsing.UISDC.Fourth.angularMoment_surface, LinIsing.UISDC.Fourth.angular_test_normalization, LinIsing.UISDC.Fourth.ball_divergence_radial, LinIsing.UISDC.Fourth.binomial_series, LinIsing.UISDC.Fourth.cube_divergence, LinIsing.UISDC.Fourth.div_degree_identity, LinIsing.UISDC.Fourth.divergence_smul, LinIsing.UISDC.Fourth.every_positive_radial_law, LinIsing.UISDC.Fourth.exact_exponential_bound, LinIsing.UISDC.Fourth.exact_moment_recurrence, LinIsing.UISDC.Fourth.large_binomial_bound, LinIsing.UISDC.Fourth.manuscript_exponential_moment, LinIsing.UISDC.Fourth.manuscript_fourth_moment, LinIsing.UISDC.Fourth.moment_divergence_homogeneous, LinIsing.UISDC.Fourth.moment_rising, LinIsing.UISDC.Fourth.moment_surface_flux, LinIsing.UISDC.Fourth.moment_unit_ball_flux, LinIsing.UISDC.Fourth.radial_denominator, LinIsing.UISDC.Fourth.radial_mass_pos, LinIsing.UISDC.Fourth.separated_integral, LinIsing.UISDC.Fourth.simple_moment_recurrence, LinIsing.UISDC.Fourth.sphere_divergence_bound, LinIsing.UISDC.Fourth.surface_moment_inequality, LinIsing.UISDC.Fourth.uniform_exp_bound, LinIsing.UISDC.Fourth.unit_ball_weighted_divergence, LinIsing.UISDC.Fourth.vandermonde_tangent_exact, LinIsing.UISDC.Fourth.weighted_divergence, LinIsing.UISDC.Frontier.frontier_endpoint, LinIsing.UISDC.Frontier.rank_deficient_endpoint, LinIsing.UISDC.Frontier.rank_two_interior, LinIsing.UISDC.Frontier.spectrum_isClosed, LinIsing.UISDC.Gaussian.differential_vandermonde_self, LinIsing.UISDC.Gaussian.gaussian_derivative_determinant, LinIsing.UISDC.Gaussian.integral_mixed_derivative_determinant, LinIsing.UISDC.Gaussian.vandermonde_gaussian_original, LinIsing.UISDC.Gibbs.IntegerShift.centered_contraction, LinIsing.UISDC.Gibbs.IntegerShift.centered_tendsto, LinIsing.UISDC.Gibbs.IntegerShift.projection_test, LinIsing.UISDC.Gibbs.IntegerShift.square_projection, LinIsing.UISDC.Gibbs.all_dlr_same_local_law, LinIsing.UISDC.Gibbs.boundary_energy_decomposition, LinIsing.UISDC.Gibbs.box_as_average, LinIsing.UISDC.Gibbs.box_correlation, LinIsing.UISDC.Gibbs.box_moment_limit, LinIsing.UISDC.Gibbs.box_vector_ae, LinIsing.UISDC.Gibbs.conditional_flip, LinIsing.UISDC.Gibbs.conditional_integrable, LinIsing.UISDC.Gibbs.conditioned_gibbs, LinIsing.UISDC.Gibbs.conditioned_probability, LinIsing.UISDC.Gibbs.coordinate_mean_limit, LinIsing.UISDC.Gibbs.cylinder_limit_of_order, LinIsing.UISDC.Gibbs.cylinder_monotone_comparisons, LinIsing.UISDC.Gibbs.dlr_finite_comparison, LinIsing.UISDC.Gibbs.dlr_local_expectation, LinIsing.UISDC.Gibbs.dlr_local_limit, LinIsing.UISDC.Gibbs.dlr_sandwich, LinIsing.UISDC.Gibbs.eq_of_local_laws, LinIsing.UISDC.Gibbs.event_integral_bound, LinIsing.UISDC.Gibbs.finiteComparison, LinIsing.UISDC.Gibbs.finite_pair_test, LinIsing.UISDC.Gibbs.finite_spin_flip, LinIsing.UISDC.Gibbs.finite_spin_mean, LinIsing.UISDC.Gibbs.gibbs_local_expectation, LinIsing.UISDC.Gibbs.high_dlr_sites, LinIsing.UISDC.Gibbs.high_dlr_unique, LinIsing.UISDC.Gibbs.homogeneousGibbs_iff_zeroFieldDLR, LinIsing.UISDC.Gibbs.homogeneous_state_clustered, LinIsing.UISDC.Gibbs.homogeneous_susceptibility, LinIsing.UISDC.Gibbs.infinite_one_site_bound, LinIsing.UISDC.Gibbs.level_pair_limit, LinIsing.UISDC.Gibbs.monotone_expectation_of_updates, LinIsing.UISDC.Gibbs.moving_coordinate, LinIsing.UISDC.Gibbs.moving_weight, LinIsing.UISDC.Gibbs.nested_coordinate, LinIsing.UISDC.Gibbs.order_from_updates, LinIsing.UISDC.Gibbs.physical_boundary_order, LinIsing.UISDC.Gibbs.physical_conditional_spin, LinIsing.UISDC.Gibbs.physical_local_limit, LinIsing.UISDC.Gibbs.physical_plus_correlation, LinIsing.UISDC.Gibbs.physical_projection, LinIsing.UISDC.Gibbs.physical_series_prefix, LinIsing.UISDC.Gibbs.physical_single_update, LinIsing.UISDC.Gibbs.physical_tail_representative, LinIsing.UISDC.Gibbs.plus_boundaryMean, LinIsing.UISDC.Gibbs.published_box_limit, LinIsing.UISDC.Gibbs.real_site_majorant, LinIsing.UISDC.Gibbs.representative_subsequence, LinIsing.UISDC.Gibbs.represented_second_moment, LinIsing.UISDC.Gibbs.sandwich_local, LinIsing.UISDC.Gibbs.saturated_magnetization, LinIsing.UISDC.Gibbs.shell_error, LinIsing.UISDC.Gibbs.single_site_sandwich, LinIsing.UISDC.Gibbs.spinSplit, LinIsing.UISDC.Gibbs.tail_outside, LinIsing.UISDC.Gibbs.total_gap, LinIsing.UISDC.Gibbs.upper_bound_in_larger_volume, LinIsing.UISDC.Gibbs.zero_magnetization_unique, LinIsing.UISDC.Graph.finite_secant_of_graph_ghs, LinIsing.UISDC.Graph.pin_bond, LinIsing.UISDC.Graph.repeated_fields, LinIsing.UISDC.Graph.simpleGraph_iff_labelled, LinIsing.UISDC.Graph.squareBox_GHS, LinIsing.UISDC.ImplicitSupport.exists_analytic_scalar_root, LinIsing.UISDC.InteriorSite.bilateral_geometric, LinIsing.UISDC.InteriorSite.chosen_site_differentiable, LinIsing.UISDC.InteriorSite.chosen_site_summable, LinIsing.UISDC.InteriorSite.compact_chosen_site, LinIsing.UISDC.InteriorSite.compact_double_site, LinIsing.UISDC.InteriorSite.compact_full_site, LinIsing.UISDC.InteriorSite.compact_global_particle, LinIsing.UISDC.InteriorSite.compact_joint_majorant, LinIsing.UISDC.InteriorSite.compact_mixed_majorant, LinIsing.UISDC.InteriorSite.compact_series_differentiable, LinIsing.UISDC.InteriorSite.cube_measure_real, LinIsing.UISDC.InteriorSite.double_site_independent, LinIsing.UISDC.InteriorSite.double_site_safe_radii_ordered, LinIsing.UISDC.InteriorSite.double_site_swap, LinIsing.UISDC.InteriorSite.fixed_double_site, LinIsing.UISDC.InteriorSite.full_site_differentiable, LinIsing.UISDC.InteriorSite.global_particle_differentiable, LinIsing.UISDC.InteriorSite.mixed_disk_estimate, LinIsing.UISDC.InteriorSite.pair_order, LinIsing.UISDC.InteriorSite.physical_mixed_series, LinIsing.UISDC.InteriorSite.physical_site_clause, LinIsing.UISDC.InteriorSite.physical_zero_jet, LinIsing.UISDC.InteriorSite.safe_circle_gap, LinIsing.UISDC.InteriorSite.scalar_jet_series, LinIsing.UISDC.InteriorSite.second_jet_first_analytic, LinIsing.UISDC.InteriorSite.site_weight_bound, LinIsing.UISDC.InteriorSite.site_weight_differentiable, LinIsing.UISDC.InteriorSite.site_weight_swap, LinIsing.UISDC.InteriorSite.susceptibility_differentiable, LinIsing.UISDC.JointRoot.compact_complex_strip, LinIsing.UISDC.JointRoot.compact_modulus_gap, LinIsing.UISDC.JointRoot.complex_equation_near_real, LinIsing.UISDC.JointRoot.coupling_analytic, LinIsing.UISDC.JointRoot.joint_at_real, LinIsing.UISDC.JointRoot.on_real, LinIsing.UISDC.JointRoot.positive_physical_value, LinIsing.UISDC.Lines.actual_slice_factors, LinIsing.UISDC.Lines.critical_profile, LinIsing.UISDC.Lines.exceptional_locally_finite, LinIsing.UISDC.Lines.first_tip_not_contact, LinIsing.UISDC.Lines.high_interior_positive, LinIsing.UISDC.Lines.high_slice_frontier, LinIsing.UISDC.Lines.high_slice_star, LinIsing.UISDC.Lines.high_tips, LinIsing.UISDC.Lines.joukowski_on_line, LinIsing.UISDC.Lines.line_edge_derivative, LinIsing.UISDC.Lines.line_ratio_derivative, LinIsing.UISDC.Lines.line_transverse_bound, LinIsing.UISDC.Lines.locally_finite_contact_heights, LinIsing.UISDC.Lines.locally_isolated_contacts, LinIsing.UISDC.Lines.low_half_plane, LinIsing.UISDC.Lines.low_profile_bounds, LinIsing.UISDC.Lines.low_slice_frontier, LinIsing.UISDC.Lines.manuscript_prescribed_edges, LinIsing.UISDC.Lines.physical_line_strict, LinIsing.UISDC.Lines.physical_slice_frontier_chart, LinIsing.UISDC.Lines.prescribed_prime_boundary, LinIsing.UISDC.Lines.regular_line_dense, LinIsing.UISDC.Lines.regular_line_prime_chart, LinIsing.UISDC.Lines.regular_off_contacts, LinIsing.UISDC.Lines.same_line_prime_values, LinIsing.UISDC.Lines.signed_inverse_real, LinIsing.UISDC.Lines.signed_profiles_analytic, LinIsing.UISDC.Lines.slice_interior, LinIsing.UISDC.Lines.slice_topology, LinIsing.UISDC.Lines.tip_limits, LinIsing.UISDC.Lines.unit_angular_norm, LinIsing.UISDC.LocalPeriod.cutoff_representative, LinIsing.UISDC.LocalPeriod.exists_analytic_scalar_root, LinIsing.UISDC.LocalPeriod.expansion_axis, LinIsing.UISDC.LocalPeriod.factored_denominator, LinIsing.UISDC.LocalPeriod.implicit_quadratic_pole, LinIsing.UISDC.LocalPeriod.literal_gaussian_value, LinIsing.UISDC.LocalPeriod.literal_period_value, LinIsing.UISDC.LocalPeriod.manuscript_local_period, LinIsing.UISDC.LocalPeriod.quadratic_bound, LinIsing.UISDC.LocalPeriod.quadratic_real, LinIsing.UISDC.LocalPeriod.representative_periods, LinIsing.UISDC.Negative.Transport.all_jets_of_sided_equality, LinIsing.UISDC.Negative.Transport.analytic_coordinate_exact, LinIsing.UISDC.Negative.Transport.analytic_extension_test, LinIsing.UISDC.Negative.Transport.analytic_target_of_local_coordinate, LinIsing.UISDC.Negative.Transport.analytic_unit_exact, LinIsing.UISDC.Negative.Transport.cauchyProduct_analyticTaylorCoefficient, LinIsing.UISDC.Negative.Transport.cauchyProduct_analytic_inverse, LinIsing.UISDC.Negative.Transport.coefficient_initial_segment_envelope, LinIsing.UISDC.Negative.Transport.coefficient_on_shrinking_disk, LinIsing.UISDC.Negative.Transport.collar_half_limits, LinIsing.UISDC.Negative.Transport.composeCoefficients_analytic, LinIsing.UISDC.Negative.Transport.composeCoefficients_inverse, LinIsing.UISDC.Negative.Transport.coordinate_upper, LinIsing.UISDC.Negative.Transport.curve_family_admissible, LinIsing.UISDC.Negative.Transport.curve_produces_family, LinIsing.UISDC.Negative.Transport.edge_energy_coordinate, LinIsing.UISDC.Negative.Transport.energy_field_slice_indicator, LinIsing.UISDC.Negative.Transport.full_reduced_coupling_indicator, LinIsing.UISDC.Negative.Transport.global_odd_from_angular_site, LinIsing.UISDC.Negative.Transport.graph_of_physical_coordinate, LinIsing.UISDC.Negative.Transport.high_radicand_regular, LinIsing.UISDC.Negative.Transport.jetAt_add, LinIsing.UISDC.Negative.Transport.jetAt_comp, LinIsing.UISDC.Negative.Transport.jetAt_mul, LinIsing.UISDC.Negative.Transport.logarithm_in_angular_coefficient, LinIsing.UISDC.Negative.Transport.manuscript_analytic_transport, LinIsing.UISDC.Negative.Transport.manuscript_real_analytic_transport, LinIsing.UISDC.Negative.Transport.negative_family_side, LinIsing.UISDC.Negative.Transport.negative_particle_coupling_energy, LinIsing.UISDC.Negative.Transport.nonramified_coordinate, LinIsing.UISDC.Negative.Transport.odd_normalization_powers, LinIsing.UISDC.Negative.Transport.physical_coordinate_analytics, LinIsing.UISDC.Negative.Transport.physical_coupling_indicator, LinIsing.UISDC.Negative.Transport.physical_curve_obstruction, LinIsing.UISDC.Negative.Transport.physical_high_unit, LinIsing.UISDC.Negative.Transport.physical_negative_half_side, LinIsing.UISDC.Negative.Transport.physical_transport, LinIsing.UISDC.Negative.Transport.preimage_side_neBot, LinIsing.UISDC.Negative.Transport.product_upper, LinIsing.UISDC.Negative.Transport.real_limsup_eq_of_indicator_eq, LinIsing.UISDC.Negative.Transport.sided_analytic_composition, LinIsing.UISDC.Negative.Transport.sided_physical_normalization, LinIsing.UISDC.Negative.Transport.singleton_admissible, LinIsing.UISDC.Negative.Transport.singleton_odd_series, LinIsing.UISDC.Negative.Transport.sum_coupling_from_angular_sites, LinIsing.UISDC.Negative.Transport.transfer_sided_obstruction, LinIsing.UISDC.Negative.Transport.transport_indicator_combined, LinIsing.UISDC.Negative.Transport.truncation_disk_bound, LinIsing.UISDC.Negative.Transport.whole_side_jets_of_collar, LinIsing.UISDC.Negative.Transport.zero_radius_of_positive_indicator, LinIsing.UISDC.Negative.WindingSeries.actual_correction_series, LinIsing.UISDC.Negative.WindingSeries.physical_model_error_from_series, LinIsing.UISDC.Negative.actual_beta_tail_small, LinIsing.UISDC.Negative.actual_middle_winding_pair, LinIsing.UISDC.Negative.actual_nonresonant_kernel, LinIsing.UISDC.Negative.actual_odd_particle_jet_sum, LinIsing.UISDC.Negative.actual_odd_torus_term, LinIsing.UISDC.Negative.actual_pole_region_formula, LinIsing.UISDC.Negative.actual_shortest_winding, LinIsing.UISDC.Negative.actual_winding_reflection, LinIsing.UISDC.Negative.all_index_majorant_log, LinIsing.UISDC.Negative.all_index_physical_bound, LinIsing.UISDC.Negative.all_inward_angular_roots, LinIsing.UISDC.Negative.all_middle_models_upper, LinIsing.UISDC.Negative.all_middle_orders_eventually, LinIsing.UISDC.Negative.all_other_physical_model_mass, LinIsing.UISDC.Negative.all_other_physical_model_mass_window, LinIsing.UISDC.Negative.all_windings_partition, LinIsing.UISDC.Negative.analytic_phase_uniform_estimates, LinIsing.UISDC.Negative.analytic_remainder_discard, LinIsing.UISDC.Negative.analytic_selected_root, LinIsing.UISDC.Negative.angular_cube_volume, LinIsing.UISDC.Negative.angular_exp_perturbation, LinIsing.UISDC.Negative.angular_jet_disk_estimate, LinIsing.UISDC.Negative.angular_log_estimate, LinIsing.UISDC.Negative.angular_product_logs, LinIsing.UISDC.Negative.at_prescribed_coth, LinIsing.UISDC.Negative.auxiliary_cauchy, LinIsing.UISDC.Negative.auxiliary_differentiable, LinIsing.UISDC.Negative.auxiliary_particle_uniform_sum, LinIsing.UISDC.Negative.beta_branch_positive_scale, LinIsing.UISDC.Negative.beta_joint_factor, LinIsing.UISDC.Negative.beta_joint_one, LinIsing.UISDC.Negative.bounded_disk_coefficient, LinIsing.UISDC.Negative.canonical_rough_pole, LinIsing.UISDC.Negative.center_divided_weight, LinIsing.UISDC.Negative.center_gamma_jet, LinIsing.UISDC.Negative.centeredPhaseAverage_deriv_close, LinIsing.UISDC.Negative.centeredPhaseAverage_quadratic_bound, LinIsing.UISDC.Negative.chart_pole_torus_measurable, LinIsing.UISDC.Negative.common_averaged_phase_derivative, LinIsing.UISDC.Negative.common_box_calculus, LinIsing.UISDC.Negative.common_center_jets, LinIsing.UISDC.Negative.common_even_angular_jets, LinIsing.UISDC.Negative.common_even_phase_variation, LinIsing.UISDC.Negative.common_full_phase_expansion, LinIsing.UISDC.Negative.common_holomorphic_pole, LinIsing.UISDC.Negative.common_moving_pole, LinIsing.UISDC.Negative.common_phase_derivative_ratio, LinIsing.UISDC.Negative.common_phase_scalar_estimates, LinIsing.UISDC.Negative.common_physical_angular_log, LinIsing.UISDC.Negative.common_physical_anisotropy_log, LinIsing.UISDC.Negative.common_physical_center_residue, LinIsing.UISDC.Negative.common_physical_derivative_log, LinIsing.UISDC.Negative.common_physical_moving_density, LinIsing.UISDC.Negative.common_physical_phase_moment, LinIsing.UISDC.Negative.common_physical_residue_log, LinIsing.UISDC.Negative.common_sharp_moving_pole, LinIsing.UISDC.Negative.common_weighted_taylor, LinIsing.UISDC.Negative.compact_chart_imaginary_margin, LinIsing.UISDC.Negative.compact_neutral_model_upper, LinIsing.UISDC.Negative.compact_parameter_jet_upper, LinIsing.UISDC.Negative.compact_physical_jet_upper, LinIsing.UISDC.Negative.compact_winding_moduli, LinIsing.UISDC.Negative.complete_integrand_eq_weight, LinIsing.UISDC.Negative.complete_jet_on_prescribed_sequence, LinIsing.UISDC.Negative.component_forces_zero_type, LinIsing.UISDC.Negative.density_gaussian_log, LinIsing.UISDC.Negative.discard_exponents, LinIsing.UISDC.Negative.discarded_relative_to_selected, LinIsing.UISDC.Negative.discarded_sum_bound, LinIsing.UISDC.Negative.doubled_gaussian_scale, LinIsing.UISDC.Negative.doubled_physical_beta_model, LinIsing.UISDC.Negative.factorial_product_stirling, LinIsing.UISDC.Negative.first_two_winding_integrals, LinIsing.UISDC.Negative.fixed_free_integral_holomorphic, LinIsing.UISDC.Negative.free_integral_is_physical, LinIsing.UISDC.Negative.free_kernel_analytic_at_center, LinIsing.UISDC.Negative.free_kernel_is_physical, LinIsing.UISDC.Negative.full_model_amplitude, LinIsing.UISDC.Negative.full_prescribed_coefficient, LinIsing.UISDC.Negative.gamma_particle_model_midpoint, LinIsing.UISDC.Negative.gaussian_on_coefficient_range, LinIsing.UISDC.Negative.half_gaussian_maximum, LinIsing.UISDC.Negative.hessian_close_uniform, LinIsing.UISDC.Negative.hessian_real_bounds, LinIsing.UISDC.Negative.higher_winding_log_margin, LinIsing.UISDC.Negative.independentHalfTurn_preserving, LinIsing.UISDC.Negative.integer_gamma_cost, LinIsing.UISDC.Negative.integral_all_coefficients, LinIsing.UISDC.Negative.left_grid_chain, LinIsing.UISDC.Negative.left_midpoint_loss, LinIsing.UISDC.Negative.linear_rouche, LinIsing.UISDC.Negative.local_inward_angular_disk, LinIsing.UISDC.Negative.log_gamma_shift, LinIsing.UISDC.Negative.loss_moment_bounds, LinIsing.UISDC.Negative.matched_winding_densities, LinIsing.UISDC.Negative.middle_window_scales, LinIsing.UISDC.Negative.moving_pole_taylor_bound, LinIsing.UISDC.Negative.negative_real_ray_enters, LinIsing.UISDC.Negative.negative_winding_angles, LinIsing.UISDC.Negative.neutral_expansion_cost, LinIsing.UISDC.Negative.neutral_log_expansion, LinIsing.UISDC.Negative.neutral_model_log_cost, LinIsing.UISDC.Negative.neutral_winding_comparison, LinIsing.UISDC.Negative.nonresonant_integer_distance, LinIsing.UISDC.Negative.normalization_norm, LinIsing.UISDC.Negative.off_center_ratio_bound, LinIsing.UISDC.Negative.only_selected_winding, LinIsing.UISDC.Negative.oriented_pole_coefficient, LinIsing.UISDC.Negative.original_pole_windings, LinIsing.UISDC.Negative.other_models_on_grid, LinIsing.UISDC.Negative.paired_linear_cancellation, LinIsing.UISDC.Negative.paired_log_residual, LinIsing.UISDC.Negative.parameter_series_differentiable, LinIsing.UISDC.Negative.particle_parameter_jet_holomorphic, LinIsing.UISDC.Negative.phase_from_complex_loss, LinIsing.UISDC.Negative.physical_adjacent_model_midpoint, LinIsing.UISDC.Negative.physical_all_j_individual, LinIsing.UISDC.Negative.physical_angular_log, LinIsing.UISDC.Negative.physical_angular_pair_limit, LinIsing.UISDC.Negative.physical_anisotropy_log, LinIsing.UISDC.Negative.physical_auxiliary_particle_estimate, LinIsing.UISDC.Negative.physical_auxiliary_particle_series, LinIsing.UISDC.Negative.physical_beta_majorant_cost_uniform, LinIsing.UISDC.Negative.physical_beta_ratio, LinIsing.UISDC.Negative.physical_beta_value, LinIsing.UISDC.Negative.physical_borel_pole_kernel, LinIsing.UISDC.Negative.physical_boundary_jet_series, LinIsing.UISDC.Negative.physical_center_jets, LinIsing.UISDC.Negative.physical_center_residue, LinIsing.UISDC.Negative.physical_component_jet_bound, LinIsing.UISDC.Negative.physical_derivative_log, LinIsing.UISDC.Negative.physical_discarded_modes, LinIsing.UISDC.Negative.physical_far_kernel, LinIsing.UISDC.Negative.physical_first_winding_beta, LinIsing.UISDC.Negative.physical_first_winding_beta_cutoff, LinIsing.UISDC.Negative.physical_full_middle_estimate, LinIsing.UISDC.Negative.physical_full_pole_expansion, LinIsing.UISDC.Negative.physical_global_dispersion, LinIsing.UISDC.Negative.physical_higher_windings, LinIsing.UISDC.Negative.physical_holomorphic_pole, LinIsing.UISDC.Negative.physical_indicator_individual, LinIsing.UISDC.Negative.physical_integrated_pole, LinIsing.UISDC.Negative.physical_inward_damping, LinIsing.UISDC.Negative.physical_inward_disks, LinIsing.UISDC.Negative.physical_inward_holomorphy, LinIsing.UISDC.Negative.physical_log_model, LinIsing.UISDC.Negative.physical_model_eventually_ne_zero, LinIsing.UISDC.Negative.physical_model_integer_identification, LinIsing.UISDC.Negative.physical_model_real_part, LinIsing.UISDC.Negative.physical_moving_density, LinIsing.UISDC.Negative.physical_moving_pole, LinIsing.UISDC.Negative.physical_negative_gaussian, LinIsing.UISDC.Negative.physical_negative_indicator, LinIsing.UISDC.Negative.physical_no_component_extension, LinIsing.UISDC.Negative.physical_parameter_series, LinIsing.UISDC.Negative.physical_particle_angular_coefficients, LinIsing.UISDC.Negative.physical_particle_jet_estimate, LinIsing.UISDC.Negative.physical_phase_moment, LinIsing.UISDC.Negative.physical_pointwise_extraction, LinIsing.UISDC.Negative.physical_radial_angular_law, LinIsing.UISDC.Negative.physical_radial_error, LinIsing.UISDC.Negative.physical_radial_size, LinIsing.UISDC.Negative.physical_residue_log_at_root, LinIsing.UISDC.Negative.physical_resonant_kernel_split, LinIsing.UISDC.Negative.physical_resonant_reindex, LinIsing.UISDC.Negative.physical_resonant_winding_formula, LinIsing.UISDC.Negative.physical_rough_factor, LinIsing.UISDC.Negative.physical_rough_pole_size, LinIsing.UISDC.Negative.physical_rough_residue, LinIsing.UISDC.Negative.physical_rough_rouche_circle, LinIsing.UISDC.Negative.physical_same_sequence, LinIsing.UISDC.Negative.physical_scalar_origin, LinIsing.UISDC.Negative.physical_selected_kernel, LinIsing.UISDC.Negative.physical_sharp_moving_pole, LinIsing.UISDC.Negative.physical_short_rotated, LinIsing.UISDC.Negative.physical_taylor_center_jets, LinIsing.UISDC.Negative.physical_torus_measurable, LinIsing.UISDC.Negative.physical_uniform_rough_scalar, LinIsing.UISDC.Negative.physical_upper_root, LinIsing.UISDC.Negative.physical_weighted_taylor, LinIsing.UISDC.Negative.physical_winding_bounds, LinIsing.UISDC.Negative.physical_winding_pair_relative, LinIsing.UISDC.Negative.physical_winding_pair_relative_cutoff, LinIsing.UISDC.Negative.physical_winding_shape, LinIsing.UISDC.Negative.physical_winding_sum, LinIsing.UISDC.Negative.physical_zero_gap_continuation, LinIsing.UISDC.Negative.positive_beta_real_mass, LinIsing.UISDC.Negative.positive_winding_angles, LinIsing.UISDC.Negative.prefactor_integral_powers, LinIsing.UISDC.Negative.prescribed_actual_pole, LinIsing.UISDC.Negative.prescribed_order_on_every_odd_multiple, LinIsing.UISDC.Negative.prescribed_other_mass, LinIsing.UISDC.Negative.prescribed_pair_comparison, LinIsing.UISDC.Negative.prescribed_phase_exp, LinIsing.UISDC.Negative.prescribed_quadratic_loss, LinIsing.UISDC.Negative.prescribed_quadratic_loss_window, LinIsing.UISDC.Negative.prescribed_winding_laurent, LinIsing.UISDC.Negative.quantitative_linear_rouche, LinIsing.UISDC.Negative.radial_scale_bounds, LinIsing.UISDC.Negative.raw_weight_factor, LinIsing.UISDC.Negative.realSlope_hasDerivAt, LinIsing.UISDC.Negative.realSlope_interval, LinIsing.UISDC.Negative.real_density_error, LinIsing.UISDC.Negative.real_pole_separation, LinIsing.UISDC.Negative.real_winding_energy, LinIsing.UISDC.Negative.reflected_winding_field, LinIsing.UISDC.Negative.regular_coth_at_resonance, LinIsing.UISDC.Negative.regular_side_extension, LinIsing.UISDC.Negative.resonant_gap, LinIsing.UISDC.Negative.retained_and_discarded_bound, LinIsing.UISDC.Negative.right_grid_chain, LinIsing.UISDC.Negative.right_midpoint_loss, LinIsing.UISDC.Negative.rouche_zero_location, LinIsing.UISDC.Negative.rough_density_at_root, LinIsing.UISDC.Negative.rough_error_mass, LinIsing.UISDC.Negative.rough_field_tube, LinIsing.UISDC.Negative.rough_log_at_root, LinIsing.UISDC.Negative.rough_loss_pole, LinIsing.UISDC.Negative.rough_spectral_value, LinIsing.UISDC.Negative.saddle_middle_ratio, LinIsing.UISDC.Negative.scalar_family_angular_box, LinIsing.UISDC.Negative.scalar_family_rough_box, LinIsing.UISDC.Negative.schwarz_inner_derivative, LinIsing.UISDC.Negative.selected_log_model_attains, LinIsing.UISDC.Negative.selected_model_indicator, LinIsing.UISDC.Negative.separate_phase_remainder, LinIsing.UISDC.Negative.shape_gamma_stirling, LinIsing.UISDC.Negative.shape_remainder_reduction, LinIsing.UISDC.Negative.sharp_winding_in_any_disk, LinIsing.UISDC.Negative.simple_coth_pole, LinIsing.UISDC.Negative.sineHalfDiv_mul, LinIsing.UISDC.Negative.small_dispersion_norm, LinIsing.UISDC.Negative.small_field_uniform_disk, LinIsing.UISDC.Negative.split_moving_pole, LinIsing.UISDC.Negative.split_unit_windings, LinIsing.UISDC.Negative.summable_gaussian_half_growth, LinIsing.UISDC.Negative.summable_odd_jet_majorant, LinIsing.UISDC.Negative.summed_mode_error, LinIsing.UISDC.Negative.tail_exponential_decay, LinIsing.UISDC.Negative.telescope_grid_loss, LinIsing.UISDC.Negative.torus_winding_integrals, LinIsing.UISDC.Negative.uniform_all_index_bound, LinIsing.UISDC.Negative.uniform_canonical_rough_pole, LinIsing.UISDC.Negative.uniform_center_constants, LinIsing.UISDC.Negative.uniform_chart_log_two_point, LinIsing.UISDC.Negative.uniform_discarded_modes, LinIsing.UISDC.Negative.uniform_full_pole_expansion, LinIsing.UISDC.Negative.uniform_integrated_pole, LinIsing.UISDC.Negative.uniform_nonresonant_kernel, LinIsing.UISDC.Negative.uniform_particle_gradient, LinIsing.UISDC.Negative.uniform_physical_rough_pole_size, LinIsing.UISDC.Negative.uniform_pointwise_extraction, LinIsing.UISDC.Negative.uniform_quotient_difference, LinIsing.UISDC.Negative.uniform_resonant_kernel_split, LinIsing.UISDC.Negative.uniform_resonant_winding_formula, LinIsing.UISDC.Negative.uniform_rough_density_at_root, LinIsing.UISDC.Negative.uniform_rough_error_mass, LinIsing.UISDC.Negative.uniform_rough_field_tube, LinIsing.UISDC.Negative.uniform_rough_log_at_root, LinIsing.UISDC.Negative.uniform_rough_loss_pole, LinIsing.UISDC.Negative.uniform_rough_residue, LinIsing.UISDC.Negative.uniform_rough_rouche_circle, LinIsing.UISDC.Negative.uniform_rough_slope_size, LinIsing.UISDC.Negative.uniform_selected_kernel, LinIsing.UISDC.Negative.uniform_signed_model_cost, LinIsing.UISDC.Negative.uniform_winding_bounds, LinIsing.UISDC.Negative.unit_windings_of_true_coefficient, LinIsing.UISDC.Negative.unwrapped_angle_analytic, LinIsing.UISDC.Negative.unwrapped_real_angles, LinIsing.UISDC.Negative.whole_jet_comparison, LinIsing.UISDC.Negative.winding_ball_moment, LinIsing.UISDC.Negative.winding_beta_moment, LinIsing.UISDC.Negative.winding_count, LinIsing.UISDC.Negative.winding_pole_analytic_at_root, LinIsing.UISDC.Negative.winding_value_eq_zero, LinIsing.UISDC.Negative.zero_section_continuous, LinIsing.UISDC.Noncollinear.actual_positive_cutoff_split, LinIsing.UISDC.Noncollinear.actual_power_is_physical, LinIsing.UISDC.Noncollinear.actual_transfer_source, LinIsing.UISDC.Noncollinear.admissible_head_germ, LinIsing.UISDC.Noncollinear.anisotropy_square_root, LinIsing.UISDC.Noncollinear.beta_square_root_rotation, LinIsing.UISDC.Noncollinear.boundary_pole_forces_resonance, LinIsing.UISDC.Noncollinear.chart_filled_differentiable, LinIsing.UISDC.Noncollinear.closed_coefficient_jets, LinIsing.UISDC.Noncollinear.closed_family_margin, LinIsing.UISDC.Noncollinear.collar_mixed_physical_powers, LinIsing.UISDC.Noncollinear.common_thermal_rectangle, LinIsing.UISDC.Noncollinear.compact_physical_period_limit, LinIsing.UISDC.Noncollinear.compact_root_neighborhood, LinIsing.UISDC.Noncollinear.complete_negative_even, LinIsing.UISDC.Noncollinear.complete_negative_odd_trace, LinIsing.UISDC.Noncollinear.complete_power_identity, LinIsing.UISDC.Noncollinear.complete_scaled_parity_limit, LinIsing.UISDC.Noncollinear.cos_quartic_estimate, LinIsing.UISDC.Noncollinear.directional_cauchy_holomorphic, LinIsing.UISDC.Noncollinear.edge_increment_estimate, LinIsing.UISDC.Noncollinear.eqOn_mixed_jet, LinIsing.UISDC.Noncollinear.eventual_angular_gap, LinIsing.UISDC.Noncollinear.exponential_linear_cost, LinIsing.UISDC.Noncollinear.extended_head_analytic, LinIsing.UISDC.Noncollinear.extended_head_physical, LinIsing.UISDC.Noncollinear.family_branch_region, LinIsing.UISDC.Noncollinear.finite_kernel_regular, LinIsing.UISDC.Noncollinear.finite_trace_sum, LinIsing.UISDC.Noncollinear.folded_jet_majorant, LinIsing.UISDC.Noncollinear.gamma_center, LinIsing.UISDC.Noncollinear.gaussian_radial_scalar, LinIsing.UISDC.Noncollinear.holomorphic_partial, LinIsing.UISDC.Noncollinear.interior_physical_analytic, LinIsing.UISDC.Noncollinear.jets_holomorphic, LinIsing.UISDC.Noncollinear.leading_period_ne_zero, LinIsing.UISDC.Noncollinear.line_derivative_circle, LinIsing.UISDC.Noncollinear.manuscript_noncollinear_budget, LinIsing.UISDC.Noncollinear.manuscript_positive_even_periods, LinIsing.UISDC.Noncollinear.manuscript_retained_block, LinIsing.UISDC.Noncollinear.measured_zero_momentum, LinIsing.UISDC.Noncollinear.mixed_cauchy_holomorphic, LinIsing.UISDC.Noncollinear.mixed_jet_holomorphic, LinIsing.UISDC.Noncollinear.negative_even_particle_limit, LinIsing.UISDC.Noncollinear.noncollinear_budget_all_cutoffs, LinIsing.UISDC.Noncollinear.norm_fderiv_cauchy, LinIsing.UISDC.Noncollinear.normal_physical_powers, LinIsing.UISDC.Noncollinear.numerator_factorization, LinIsing.UISDC.Noncollinear.odd_gamma_disks, LinIsing.UISDC.Noncollinear.odd_particle_disks, LinIsing.UISDC.Noncollinear.original_particle_density, LinIsing.UISDC.Noncollinear.parity_tail_bounded, LinIsing.UISDC.Noncollinear.phaseUnit_analytic, LinIsing.UISDC.Noncollinear.physical_even_power, LinIsing.UISDC.Noncollinear.physical_finite_gap, LinIsing.UISDC.Noncollinear.physical_finite_head_germ, LinIsing.UISDC.Noncollinear.physical_full_head_trace, LinIsing.UISDC.Noncollinear.physical_head_regular_region, LinIsing.UISDC.Noncollinear.physical_interior_jets, LinIsing.UISDC.Noncollinear.physical_kernel_normalization, LinIsing.UISDC.Noncollinear.physical_pair_limit, LinIsing.UISDC.Noncollinear.physical_positive_cutoff, LinIsing.UISDC.Noncollinear.physical_positive_cutoff_jets, LinIsing.UISDC.Noncollinear.physical_positive_cutoff_limit, LinIsing.UISDC.Noncollinear.physical_positive_density, LinIsing.UISDC.Noncollinear.physical_power_budget, LinIsing.UISDC.Noncollinear.physical_rate_laplace, LinIsing.UISDC.Noncollinear.physical_ray_head_tail, LinIsing.UISDC.Noncollinear.physical_scaled_mixed_bound, LinIsing.UISDC.Noncollinear.physical_scaled_uniform_bound, LinIsing.UISDC.Noncollinear.physical_selected_member, LinIsing.UISDC.Noncollinear.physical_shorter_moduli, LinIsing.UISDC.Noncollinear.physical_tail_series, LinIsing.UISDC.Noncollinear.physical_transfer_family, LinIsing.UISDC.Noncollinear.positiveAmplitude_analytic, LinIsing.UISDC.Noncollinear.positiveDenominator_remainder, LinIsing.UISDC.Noncollinear.positive_center_coefficient, LinIsing.UISDC.Noncollinear.positive_center_raw, LinIsing.UISDC.Noncollinear.positive_common_half_plane, LinIsing.UISDC.Noncollinear.positive_cutoff_lower_orders, LinIsing.UISDC.Noncollinear.positive_dispersion_taylor, LinIsing.UISDC.Noncollinear.positive_even_leading_period_rotated, LinIsing.UISDC.Noncollinear.positive_particle_lower_orders, LinIsing.UISDC.Noncollinear.positive_radial_log_scale, LinIsing.UISDC.Noncollinear.positive_ray_half_power, LinIsing.UISDC.Noncollinear.positive_regular_complement, LinIsing.UISDC.Noncollinear.positive_unrestricted_particle_limit, LinIsing.UISDC.Noncollinear.power_identity_on_regular_sheet, LinIsing.UISDC.Noncollinear.power_sum_physical, LinIsing.UISDC.Noncollinear.primary_transfer_exponent, LinIsing.UISDC.Noncollinear.promote_selected_period, LinIsing.UISDC.Noncollinear.radial_cpow_factor, LinIsing.UISDC.Noncollinear.regular_upper_term_vanish, LinIsing.UISDC.Noncollinear.scaled_leibniz, LinIsing.UISDC.Noncollinear.scaled_two_sided, LinIsing.UISDC.Noncollinear.selected_lower_coefficients, LinIsing.UISDC.Noncollinear.selected_positive_lower_scale, LinIsing.UISDC.Noncollinear.signed_inward_damping, LinIsing.UISDC.Noncollinear.sine_pair, LinIsing.UISDC.Noncollinear.true_noncollinear_integral, LinIsing.UISDC.Noncollinear.uniform_compact_holomorphic_family, LinIsing.UISDC.Noncollinear.uniform_filled_block, LinIsing.UISDC.Noncollinear.upper_real_W, LinIsing.UISDC.Orientation.actual_noncollinear_conjugation, LinIsing.UISDC.Orientation.angular_root_conj_upper, LinIsing.UISDC.Orientation.both_physical_orientations, LinIsing.UISDC.Orientation.coefficient_upper_conjugated, LinIsing.UISDC.Orientation.collar_comparison_region, LinIsing.UISDC.Orientation.collar_physical_side, LinIsing.UISDC.Orientation.conjugate_modulus, LinIsing.UISDC.Orientation.conjugate_uniform_limit, LinIsing.UISDC.Orientation.conjugate_uniform_series, LinIsing.UISDC.Orientation.every_negative_regular_face, LinIsing.UISDC.Orientation.lower_actual_jets, LinIsing.UISDC.Orientation.lower_budget, LinIsing.UISDC.Orientation.lower_budget_all_cutoffs, LinIsing.UISDC.Orientation.lower_chart_at, LinIsing.UISDC.Orientation.lower_coeff_mixed, LinIsing.UISDC.Orientation.lower_compact_indicator, LinIsing.UISDC.Orientation.lower_coordinate_transport, LinIsing.UISDC.Orientation.lower_head, LinIsing.UISDC.Orientation.lower_inward_germ, LinIsing.UISDC.Orientation.lower_inward_reflect, LinIsing.UISDC.Orientation.lower_mixed_eq, LinIsing.UISDC.Orientation.lower_negative_domain, LinIsing.UISDC.Orientation.lower_negative_domain_open, LinIsing.UISDC.Orientation.lower_negative_family, LinIsing.UISDC.Orientation.lower_periods, LinIsing.UISDC.Orientation.lower_prescribed_family, LinIsing.UISDC.Orientation.lower_tail_mixed, LinIsing.UISDC.Orientation.manuscript_joint_boundary, LinIsing.UISDC.Orientation.manuscript_sharp_asymptotics, LinIsing.UISDC.Orientation.mirror_collar_admissible, LinIsing.UISDC.Orientation.negative_line_indicators, LinIsing.UISDC.Orientation.negative_physical_indicator, LinIsing.UISDC.Orientation.negative_physical_side, LinIsing.UISDC.Orientation.original_coeff_reflect, LinIsing.UISDC.Orientation.original_tail_reflect, LinIsing.UISDC.Orientation.raw_coefficient_reflect, LinIsing.UISDC.Orientation.raw_full_reflect, LinIsing.UISDC.Orientation.reflected_admissible, LinIsing.UISDC.Orientation.reflected_center_constant, LinIsing.UISDC.Orientation.reflected_collar_parameter, LinIsing.UISDC.Orientation.reflected_log, LinIsing.UISDC.Orientation.reflected_mixed_derivative, LinIsing.UISDC.Orientation.reflected_parameter, LinIsing.UISDC.Orientation.scaled_parameter_reflection, LinIsing.UISDC.Orientation.scaled_reflection, LinIsing.UISDC.Orientation.selected_line_reduced_and_energy, LinIsing.UISDC.Orientation.upper_mixed_jets, LinIsing.UISDC.Periods.affine_beta_integrable, LinIsing.UISDC.Periods.affine_beta_period, LinIsing.UISDC.Periods.affine_radial_density, LinIsing.UISDC.Periods.betaBranchPower_compatible_logs, LinIsing.UISDC.Periods.independent_affine_integral, LinIsing.UISDC.Periods.manuscript_beta_period, LinIsing.UISDC.Periods.manuscript_gaussian_period, LinIsing.UISDC.PhysicalBoundary.actual_coupling_full_sum, LinIsing.UISDC.PhysicalBoundary.angular_factor_unit, LinIsing.UISDC.PhysicalBoundary.full_joint_obstruction, LinIsing.UISDC.PhysicalBoundary.global_even_from_angular_site, LinIsing.UISDC.PhysicalBoundary.manuscript_fixed_ratios, LinIsing.UISDC.PhysicalBoundary.manuscript_joint_boundary, LinIsing.UISDC.PhysicalBoundary.oriented_curve_family, LinIsing.UISDC.PhysicalBoundary.oriented_singleton_admissible, LinIsing.UISDC.PhysicalBoundary.physical_chart_obstruction, LinIsing.UISDC.PhysicalBoundary.positive_physical_chart_limit, LinIsing.UISDC.PhysicalBoundary.positive_transverse_leading, LinIsing.UISDC.PhysicalBoundary.pullback_upper_extension, LinIsing.UISDC.PhysicalBoundary.regular_normal_section, LinIsing.UISDC.PhysicalBoundary.selected_curve_obstruction, LinIsing.UISDC.PhysicalBoundary.selected_face_dense, LinIsing.UISDC.PhysicalBoundary.selected_line_obstructions, LinIsing.UISDC.PhysicalBoundary.upper_transverse_obstruction, LinIsing.UISDC.PhysicalDifferential.all_cleared_germs_of_fixed_boundaries, LinIsing.UISDC.PhysicalDifferential.all_rational_germs_of_fixed_boundaries, LinIsing.UISDC.PhysicalDifferential.manuscript_differential_over_rational_fields, LinIsing.UISDC.PhysicalDifferential.manuscript_differential_transcendence, LinIsing.UISDC.PhysicalDifferential.prescribed_germs_of_fixed_boundaries, LinIsing.UISDC.PhysicalResidues.annulus_root_inside, LinIsing.UISDC.PhysicalResidues.even_fourier_cosine, LinIsing.UISDC.PhysicalResidues.filled_pair_analytic, LinIsing.UISDC.PhysicalResidues.outer_density_site, LinIsing.UISDC.PhysicalResidues.physical_inner_residues, LinIsing.UISDC.PhysicalResidues.physical_real_site, LinIsing.UISDC.PhysicalResidues.power_normalization, LinIsing.UISDC.PhysicalResidues.real_site_unit_contour, LinIsing.UISDC.PhysicalResidues.weighted_pair_factor, LinIsing.UISDC.Profiles.exact_pullbacks, LinIsing.UISDC.Profiles.profileP_bijection, LinIsing.UISDC.Profiles.profileQ_bijection, LinIsing.UISDC.Profiles.profile_deriv_pos, LinIsing.UISDC.Profiles.profile_hasDerivAt, LinIsing.UISDC.Profiles.profile_surjective, LinIsing.UISDC.Quantitative.physical_sharp_asymptotics, LinIsing.UISDC.Radial.Arithmetic.adjacent_prime_family_every_interval, LinIsing.UISDC.Radial.Arithmetic.angle_endpoint_exclusion, LinIsing.UISDC.Radial.Arithmetic.conjugate_endpoint, LinIsing.UISDC.Radial.Arithmetic.crt_excludes_grid, LinIsing.UISDC.Radial.Arithmetic.dense_prime_arc, LinIsing.UISDC.Radial.Arithmetic.first_grid_pair, LinIsing.UISDC.Radial.Arithmetic.four_distinct_angles, LinIsing.UISDC.Radial.Arithmetic.half_trace_independence, LinIsing.UISDC.Radial.Arithmetic.matching_two_traces, LinIsing.UISDC.Radial.Arithmetic.normalizedTrace_primitive_root, LinIsing.UISDC.Radial.Arithmetic.positive_first_resonances, LinIsing.UISDC.Radial.Arithmetic.prime_all_endpoints_excluded, LinIsing.UISDC.Radial.Arithmetic.prime_pair_excludes_nonmultiples, LinIsing.UISDC.Radial.Arithmetic.prime_pair_has_opposite_conjugates, LinIsing.UISDC.Radial.Arithmetic.prime_polynomial_zero, LinIsing.UISDC.Radial.Arithmetic.primitive_real_trace, LinIsing.UISDC.Radial.Arithmetic.smaller_plus_exceptions, LinIsing.UISDC.Radial.Arithmetic.smaller_sums_excluded, LinIsing.UISDC.Radial.Arithmetic.trace_minus_two_both_signs, LinIsing.UISDC.Radial.Arithmetic.twice_p_grid_representative, LinIsing.UISDC.Radial.Chart.actual_full_radial_top, LinIsing.UISDC.Radial.Chart.actual_higher_energy_jets, LinIsing.UISDC.Radial.Chart.actual_higher_radial_jets, LinIsing.UISDC.Radial.Chart.actual_particle_center_sum, LinIsing.UISDC.Radial.Chart.all_four_to_physical, LinIsing.UISDC.Radial.Chart.all_smaller_jets, LinIsing.UISDC.Radial.Chart.analytic_chart_image_open, LinIsing.UISDC.Radial.Chart.avoid_head_events, LinIsing.UISDC.Radial.Chart.blocked_upper_circle, LinIsing.UISDC.Radial.Chart.central_physical_point, LinIsing.UISDC.Radial.Chart.central_sinh_side, LinIsing.UISDC.Radial.Chart.chart_at_regular_temperature, LinIsing.UISDC.Radial.Chart.chart_deformation_on_axis, LinIsing.UISDC.Radial.Chart.chart_permutation, LinIsing.UISDC.Radial.Chart.closed_collar_lipschitz, LinIsing.UISDC.Radial.Chart.compact_real_head_glue, LinIsing.UISDC.Radial.Chart.complex_radial_denominator, LinIsing.UISDC.Radial.Chart.complex_radial_remainder_separated, LinIsing.UISDC.Radial.Chart.complex_tangent_taylor, LinIsing.UISDC.Radial.Chart.core_slices_physical, LinIsing.UISDC.Radial.Chart.disk_in_closed_energy_strip, LinIsing.UISDC.Radial.Chart.energy_amplitude_phase, LinIsing.UISDC.Radial.Chart.energy_chart_transport, LinIsing.UISDC.Radial.Chart.energy_chart_transport_into, LinIsing.UISDC.Radial.Chart.equal_physical_jets, LinIsing.UISDC.Radial.Chart.exterior_particle_germ, LinIsing.UISDC.Radial.Chart.finite_unrotated_periods, LinIsing.UISDC.Radial.Chart.first_to_full_raw, LinIsing.UISDC.Radial.Chart.fixed_sides_box_stokes, LinIsing.UISDC.Radial.Chart.frontier_in_coordinate, LinIsing.UISDC.Radial.Chart.genuine_annular_correction, LinIsing.UISDC.Radial.Chart.genuine_straightened_box, LinIsing.UISDC.Radial.Chart.horizontal_jet_derivative, LinIsing.UISDC.Radial.Chart.horizontal_segment_trace, LinIsing.UISDC.Radial.Chart.isolate_highest_increment, LinIsing.UISDC.Radial.Chart.joint_chart_remainder, LinIsing.UISDC.Radial.Chart.lift_central_sinh, LinIsing.UISDC.Radial.Chart.literal_real_chart, LinIsing.UISDC.Radial.Chart.literal_vertical_chart, LinIsing.UISDC.Radial.Chart.manuscript_complete_energy_jets, LinIsing.UISDC.Radial.Chart.manuscript_equal_s_jets, LinIsing.UISDC.Radial.Chart.manuscript_equal_scalar_boundary, LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_boundary, LinIsing.UISDC.Radial.Chart.manuscript_equal_temperature_jets, LinIsing.UISDC.Radial.Chart.manuscript_interval_traces, LinIsing.UISDC.Radial.Chart.manuscript_physical_interval, LinIsing.UISDC.Radial.Chart.manuscript_prime_no_real_extension, LinIsing.UISDC.Radial.Chart.manuscript_prime_scalar_obstruction, LinIsing.UISDC.Radial.Chart.manuscript_radial_remainder, LinIsing.UISDC.Radial.Chart.manuscript_regular_energy_disk, LinIsing.UISDC.Radial.Chart.manuscript_resonant_tail_moduli, LinIsing.UISDC.Radial.Chart.manuscript_sharp_radial, LinIsing.UISDC.Radial.Chart.next_cutoff_budget, LinIsing.UISDC.Radial.Chart.nonzero_top_excludes_Ck, LinIsing.UISDC.Radial.Chart.normalized_prime_increment, LinIsing.UISDC.Radial.Chart.odd_first_zeta_logarithm, LinIsing.UISDC.Radial.Chart.on_physical_collar, LinIsing.UISDC.Radial.Chart.original_compatible_leading, LinIsing.UISDC.Radial.Chart.original_radial_point_top, LinIsing.UISDC.Radial.Chart.original_vertical_point_top, LinIsing.UISDC.Radial.Chart.outward_composed_jet, LinIsing.UISDC.Radial.Chart.outward_derivative, LinIsing.UISDC.Radial.Chart.parity_tail_exact, LinIsing.UISDC.Radial.Chart.physical_closed_arc, LinIsing.UISDC.Radial.Chart.physical_energy_coordinate, LinIsing.UISDC.Radial.Chart.physical_finite_head_disk, LinIsing.UISDC.Radial.Chart.physical_head_selected_disk, LinIsing.UISDC.Radial.Chart.physical_prime_particle, LinIsing.UISDC.Radial.Chart.physical_quarter_conj, LinIsing.UISDC.Radial.Chart.plus_exterior_sum_jet, LinIsing.UISDC.Radial.Chart.positive_four_constants, LinIsing.UISDC.Radial.Chart.prime_ray_zero, LinIsing.UISDC.Radial.Chart.prime_scalar_boundary, LinIsing.UISDC.Radial.Chart.prime_scalar_ray_analytic, LinIsing.UISDC.Radial.Chart.prime_scalar_ray_inside, LinIsing.UISDC.Radial.Chart.prime_zeta_first, LinIsing.UISDC.Radial.Chart.punctured_constant_phase, LinIsing.UISDC.Radial.Chart.quadratic_coordinate_symmetry, LinIsing.UISDC.Radial.Chart.quadratic_zero_sum_separation, LinIsing.UISDC.Radial.Chart.radial_beta_branch, LinIsing.UISDC.Radial.Chart.radial_center_mass, LinIsing.UISDC.Radial.Chart.radial_linear_bounds, LinIsing.UISDC.Radial.Chart.radial_literal_gaussian, LinIsing.UISDC.Radial.Chart.radial_point_top, LinIsing.UISDC.Radial.Chart.radial_scaled_limit, LinIsing.UISDC.Radial.Chart.reflected_amplitude_phase, LinIsing.UISDC.Radial.Chart.reflected_first_centers, LinIsing.UISDC.Radial.Chart.reflected_four_constants, LinIsing.UISDC.Radial.Chart.regular_equal_dense, LinIsing.UISDC.Radial.Chart.regular_temperature_obstruction, LinIsing.UISDC.Radial.Chart.regular_unit_product_top, LinIsing.UISDC.Radial.Chart.resonant_budget_traces, LinIsing.UISDC.Radial.Chart.resonant_chain_formula, LinIsing.UISDC.Radial.Chart.resonant_increment_before_scaling, LinIsing.UISDC.Radial.Chart.resonant_tail_eq, LinIsing.UISDC.Radial.Chart.right_germ_top_bounded, LinIsing.UISDC.Radial.Chart.rotated_annulus_denominator, LinIsing.UISDC.Radial.Chart.same_parity_number, LinIsing.UISDC.Radial.Chart.scalar_blocked_closed, LinIsing.UISDC.Radial.Chart.scalar_frontier, LinIsing.UISDC.Radial.Chart.scalar_inward_component, LinIsing.UISDC.Radial.Chart.scalar_low_even, LinIsing.UISDC.Radial.Chart.scalar_observable_conj, LinIsing.UISDC.Radial.Chart.scaled_error_weight, LinIsing.UISDC.Radial.Chart.selected_regular_head, LinIsing.UISDC.Radial.Chart.selected_signed_head_term, LinIsing.UISDC.Radial.Chart.signed_prime_angle_dense, LinIsing.UISDC.Radial.Chart.signed_prime_obstruction, LinIsing.UISDC.Radial.Chart.signed_scalar_observable, LinIsing.UISDC.Radial.Chart.signed_scalar_smooth, LinIsing.UISDC.Radial.Chart.smaller_particle_radial, LinIsing.UISDC.Radial.Chart.smaller_zeta_bounded, LinIsing.UISDC.Radial.Chart.smooth_box_analytic, LinIsing.UISDC.Radial.Chart.source_weight_to_appendix, LinIsing.UISDC.Radial.Chart.strictly_concave_phase, LinIsing.UISDC.Radial.Chart.true_annulus_sheet, LinIsing.UISDC.Radial.Chart.uniformly_to_real_trace, LinIsing.UISDC.Radial.Chart.unrotated_core_upper, LinIsing.UISDC.Radial.Chart.verticalDenominator, LinIsing.UISDC.Radial.Diagonal.admissible_trace_not_small, LinIsing.UISDC.Radial.Diagonal.algebraic_cosine_trichotomy, LinIsing.UISDC.Radial.Diagonal.all_parity_three_blocks, LinIsing.UISDC.Radial.Diagonal.all_primitive_scaled_jets, LinIsing.UISDC.Radial.Diagonal.diagonal_amplitude_ne_zero, LinIsing.UISDC.Radial.Diagonal.diagonal_first_cos, LinIsing.UISDC.Radial.Diagonal.diagonal_lower_grid, LinIsing.UISDC.Radial.Diagonal.diagonal_lower_regular, LinIsing.UISDC.Radial.Diagonal.diagonal_no_endpoint, LinIsing.UISDC.Radial.Diagonal.diagonal_raw_full, LinIsing.UISDC.Radial.Diagonal.diagonal_reflected_centers, LinIsing.UISDC.Radial.Diagonal.diagonal_signed_reflection, LinIsing.UISDC.Radial.Diagonal.diagonal_vertical_limit, LinIsing.UISDC.Radial.Diagonal.equal_trace_two_roots, LinIsing.UISDC.Radial.Diagonal.every_arc_high_prime_power, LinIsing.UISDC.Radial.Diagonal.every_arc_low_prime_power, LinIsing.UISDC.Radial.Diagonal.every_short_arc_high_admissible, LinIsing.UISDC.Radial.Diagonal.every_short_arc_low_admissible, LinIsing.UISDC.Radial.Diagonal.exists_asymptotic_congruence_budget, LinIsing.UISDC.Radial.Diagonal.exists_high_prime_power_budget, LinIsing.UISDC.Radial.Diagonal.exists_low_prime_power_budget, LinIsing.UISDC.Radial.Diagonal.exterior_reflected_paths, LinIsing.UISDC.Radial.Diagonal.fixed_prime_diagonal_arc, LinIsing.UISDC.Radial.Diagonal.integral_excludes_endpoint, LinIsing.UISDC.Radial.Diagonal.manuscript_asymptotic_arc_orders, LinIsing.UISDC.Radial.Diagonal.manuscript_dyadic_vertical, LinIsing.UISDC.Radial.Diagonal.manuscript_explicit_arc_orders, LinIsing.UISDC.Radial.Diagonal.odd_extremal_primitive_trace, LinIsing.UISDC.Radial.Diagonal.physical_diagonal_full, LinIsing.UISDC.Radial.Diagonal.physical_diagonal_particle, LinIsing.UISDC.Radial.Diagonal.physical_prime_power_HT, LinIsing.UISDC.Radial.Diagonal.physical_prime_power_LT, LinIsing.UISDC.Radial.Diagonal.physical_vertical_germ, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_center_iff, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_even_center_iff, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_even_grid, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_grid, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_first_lcm_grid, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_even_grid_empty, LinIsing.UISDC.Radial.Diagonal.primitive_diagonal_lower_grid_empty, LinIsing.UISDC.Radial.Diagonal.primitive_pair_trace_transport, LinIsing.UISDC.Radial.Diagonal.primitive_physical_obstruction, LinIsing.UISDC.Radial.Diagonal.primitive_upper_polar, LinIsing.UISDC.Radial.Diagonal.reduced_diagonal_centers, LinIsing.UISDC.Radial.Diagonal.two_complex_constants, LinIsing.UISDC.Radial.Diagonal.upper_particle_real_limit, LinIsing.UISDC.Radial.Diagonal.vertical_higher_energy, LinIsing.UISDC.Radial.FixedPrime.cos_sqrt_convex, LinIsing.UISDC.Radial.FixedPrime.every_quadrant_point_near, LinIsing.UISDC.Radial.FixedPrime.manuscript_fixed_unequal_prime_arc, LinIsing.UISDC.Radial.FixedPrime.mesh_end_gaps, LinIsing.UISDC.Radial.FixedPrime.unequal_first_blocked, LinIsing.UISDC.Radial.larger_modulus_excluded, LinIsing.UISDC.Radial.log_two_point_modulus, LinIsing.UISDC.Radial.manuscript_high_from_top, LinIsing.UISDC.Radial.manuscript_low_from_top, LinIsing.UISDC.Radial.selected_amplitudes_ne_zero, LinIsing.UISDC.Radial.sqrt_two_point_modulus, LinIsing.UISDC.RealLattice.angular_log_scalar, LinIsing.UISDC.RealLattice.axis_entire_extension, LinIsing.UISDC.RealLattice.axis_higher_particles, LinIsing.UISDC.RealLattice.bidisk_propagation, LinIsing.UISDC.RealLattice.bulk_prefactor, LinIsing.UISDC.RealLattice.compatible_angular_normalizations, LinIsing.UISDC.RealLattice.complete_real_angular, LinIsing.UISDC.RealLattice.complex_angular_site, LinIsing.UISDC.RealLattice.complex_scaled_site, LinIsing.UISDC.RealLattice.cylinder_anisotropy_ratio, LinIsing.UISDC.RealLattice.independent_chain_sum, LinIsing.UISDC.RealLattice.physical_first_lattice, LinIsing.UISDC.RealLattice.physical_kernel_eq, LinIsing.UISDC.RealLattice.physical_local_compatible_roots, LinIsing.UISDC.RealLattice.physical_rectangle_identity, LinIsing.UISDC.RealLattice.physical_site_zero_angle, LinIsing.UISDC.RealLattice.physical_x_axis, LinIsing.UISDC.RealLattice.positive_angular_scaling, LinIsing.UISDC.RealLattice.real_disk_identity, LinIsing.UISDC.RealLattice.real_scaled_site, LinIsing.UISDC.RealLattice.regular_physical_kernel, LinIsing.UISDC.RealLattice.section_eq, LinIsing.UISDC.RealLattice.sum_horizontal, LinIsing.UISDC.RealLattice.summable_modes_at_zero, LinIsing.UISDC.RealLattice.unscaled_angular_differentiable, LinIsing.UISDC.RealPlane.equal_even_moments, LinIsing.UISDC.RealPlane.manuscript_from_sources, LinIsing.UISDC.RealPlane.periodic_is_plus, LinIsing.UISDC.RealPlane.plane_axis_limit, LinIsing.UISDC.RealPlane.real_spin_identification, LinIsing.UISDC.RealPlane.state_and_order_parameter, LinIsing.UISDC.RealPlane.unordered_plane_series, LinIsing.UISDC.RealRadialCalculus.half_sharp_taylor_expansion, LinIsing.UISDC.RealRadialCalculus.jet_chain_weighted_taylor, LinIsing.UISDC.RealRadialCalculus.log_sharp_taylor_expansion, LinIsing.UISDC.RegularFace.component_on_side, LinIsing.UISDC.RegularFace.continue_kernel_line, LinIsing.UISDC.RegularFace.double_analytic, LinIsing.UISDC.RegularFace.doubled_jacobian, LinIsing.UISDC.RegularFace.edge_frontier_on_ball, LinIsing.UISDC.RegularFace.locally_flat_spectrum, LinIsing.UISDC.RegularFace.manuscript_regular_faces, LinIsing.UISDC.RegularFace.no_corner_product, LinIsing.UISDC.RegularFace.noncollinear_on_first, LinIsing.UISDC.RegularFace.opposite_impossible, LinIsing.UISDC.RegularFace.other_factor_of_corner, LinIsing.UISDC.RegularFace.physical_area, LinIsing.UISDC.RegularFace.physical_edge_chart, LinIsing.UISDC.RegularFace.physical_edge_coordinates, LinIsing.UISDC.RegularFace.physical_edge_side, LinIsing.UISDC.RegularFace.physical_regular_density, LinIsing.UISDC.RegularFace.prime_phase_mesh, LinIsing.UISDC.RegularFace.prime_points_first_face, LinIsing.UISDC.RegularFace.regular_first_face, LinIsing.UISDC.RegularFace.representation_unique, LinIsing.UISDC.RegularFace.strict_free, LinIsing.UISDC.RegularFace.structure_of_regular, LinIsing.UISDC.ResolventAverage.joint_angular_square_average, LinIsing.UISDC.ResolventAverage.joint_cauchy_symmetric, LinIsing.UISDC.SeparantProof.ODE.exists_normalized_primitive, LinIsing.UISDC.SeparantProof.ODE.exists_solution_on_disk, LinIsing.UISDC.SeparantProof.arc_zero, LinIsing.UISDC.SeparantProof.chart_germ_extends, LinIsing.UISDC.SeparantProof.corridor_connected, LinIsing.UISDC.SeparantProof.corridor_field_collars, LinIsing.UISDC.SeparantProof.differential_at_of_physical_arcs, LinIsing.UISDC.SeparantProof.equal_temperature_holomorphic, LinIsing.UISDC.SeparantProof.extension_of_open_restriction, LinIsing.UISDC.SeparantProof.finiteJet_comp_hasDerivAt, LinIsing.UISDC.SeparantProof.holomorphic_ode_local_uniqueness, LinIsing.UISDC.SeparantProof.manuscript_equal_scalar_germs, LinIsing.UISDC.SeparantProof.manuscript_equal_temperature_germs, LinIsing.UISDC.SeparantProof.manuscript_positive_s_energy_germ, LinIsing.UISDC.SeparantProof.manuscript_separant, LinIsing.UISDC.SeparantProof.manuscript_separant_rational, LinIsing.UISDC.SeparantProof.nonzero_separant_germ, LinIsing.UISDC.SeparantProof.obstruction_collar_of_jets, LinIsing.UISDC.SeparantProof.ode_continuation_across_collar, LinIsing.UISDC.SeparantProof.topPolynomial_partial, LinIsing.UISDC.SeparantProof.top_implicit, LinIsing.UISDC.SeparantProof.uniform_holomorphic_ode_existence, LinIsing.UISDC.SiteAnnulus.chosen_radius_safe, LinIsing.UISDC.SiteAnnulus.common_annular_gap, LinIsing.UISDC.SiteAnnulus.unit_nonvanishing, LinIsing.UISDC.SiteAnnulus.unit_value, LinIsing.UISDC.SliceSpectrum.ImaginarySpectralPeriod.eq_int_pi, LinIsing.UISDC.SliceSpectrum.analytic_comp_cosine_quartic, LinIsing.UISDC.SliceSpectrum.analytic_comp_neg_cosine_quartic, LinIsing.UISDC.SliceSpectrum.anisotropic_opening_coefficient_pos, LinIsing.UISDC.SliceSpectrum.band, LinIsing.UISDC.SliceSpectrum.collinear_both_edges, LinIsing.UISDC.SliceSpectrum.collinear_fixed_ratio_criterion, LinIsing.UISDC.SliceSpectrum.collinear_spectral_line, LinIsing.UISDC.SliceSpectrum.collinear_spectral_line_locally_finite, LinIsing.UISDC.SliceSpectrum.collinear_unit_norm_spectral, LinIsing.UISDC.SliceSpectrum.cos_residue, LinIsing.UISDC.SliceSpectrum.critical_first_edge_quartic, LinIsing.UISDC.SliceSpectrum.critical_inverse_profile_derivatives, LinIsing.UISDC.SliceSpectrum.critical_profile_derivatives, LinIsing.UISDC.SliceSpectrum.critical_second_edge_quartic, LinIsing.UISDC.SliceSpectrum.critical_spectral_width_quartic, LinIsing.UISDC.SliceSpectrum.critical_width_coefficient_identity, LinIsing.UISDC.SliceSpectrum.double_edge_unit_norm, LinIsing.UISDC.SliceSpectrum.equal_ratio_rightBand, LinIsing.UISDC.SliceSpectrum.equation_locally_uniform, LinIsing.UISDC.SliceSpectrum.finiteVolumeZeros_near, LinIsing.UISDC.SliceSpectrum.grid_equations_approximate, LinIsing.UISDC.SliceSpectrum.imaginary, LinIsing.UISDC.SliceSpectrum.irrational_imaginary_spectral_period_eq_zero, LinIsing.UISDC.SliceSpectrum.irrational_spectrum_no_nonzero_period, LinIsing.UISDC.SliceSpectrum.literal_grid_dense, LinIsing.UISDC.SliceSpectrum.negative_face_displacement, LinIsing.UISDC.SliceSpectrum.no_isolated_spectral_points, LinIsing.UISDC.SliceSpectrum.odd_even_prime_volume_closures, LinIsing.UISDC.SliceSpectrum.openingScaledCoth_strictMonoOn, LinIsing.UISDC.SliceSpectrum.physical_rouche_persistence, LinIsing.UISDC.SliceSpectrum.physical_width_quartic, LinIsing.UISDC.SliceSpectrum.primeRationalGrid_dense, LinIsing.UISDC.SliceSpectrum.prime_volume_closure, LinIsing.UISDC.SliceSpectrum.rational_period, LinIsing.UISDC.SliceSpectrum.real_edge_equation_deriv, LinIsing.UISDC.SliceSpectrum.reciprocal, LinIsing.UISDC.SliceSpectrum.rightBand_endpoints, LinIsing.UISDC.SliceSpectrum.rightBand_eq_Icc, LinIsing.UISDC.SliceSpectrum.rouche_persistence, LinIsing.UISDC.SliceSpectrum.rouche_zero_in_ball, LinIsing.UISDC.SliceSpectrum.safe_to_finite, LinIsing.UISDC.SliceSpectrum.selected_endpoint_on_line, LinIsing.UISDC.SliceSpectrum.selected_negative_grid, LinIsing.UISDC.SliceSpectrum.selected_phase_negative_grid, LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_classification, LinIsing.UISDC.SliceSpectrum.simultaneous_cosine_reduced_ratio, LinIsing.UISDC.SliceSpectrum.slab, LinIsing.UISDC.SliceSpectrum.spectral_period_re_zero, LinIsing.UISDC.SliceSpectrum.square_subset_closure_deletedPrimeCosineGrid, LinIsing.UISDC.SliceSpectrum.square_subset_closure_primeCosineGrid, LinIsing.UISDC.SliceSpectrum.square_subset_closure_safeCosineParameters, LinIsing.UISDC.SliceSpectrum.symmetries, LinIsing.UISDC.SpectralCollinear.polar_square, LinIsing.UISDC.SpectralDisplacement.affine_negative_inverse, LinIsing.UISDC.SpectralDisplacement.negative_face_derivative, LinIsing.UISDC.SpectralDisplacement.odd_adjacent_index, LinIsing.UISDC.SpectralDisplacement.odd_multiples_frequent, LinIsing.UISDC.SpectralDisplacement.rational_index_at_multiple, LinIsing.UISDC.SpectralDisplacement.sampled_negative_inverse, LinIsing.UISDC.SpectralLens.div_real_pos, LinIsing.UISDC.SpectralLens.global_axis_root, LinIsing.UISDC.SpectralLens.high_closure_preconnected, LinIsing.UISDC.SpectralLens.high_closure_strips, LinIsing.UISDC.SpectralLens.negative_regular_physical_sheet, LinIsing.UISDC.SpectralLens.negative_regular_principal_root, LinIsing.UISDC.SpectralLens.physical_principal_root, LinIsing.UISDC.SpectralLens.product_real_pos_on_lens, LinIsing.UISDC.SpectralLens.ratio_normalization, LinIsing.UISDC.SpectralLens.sinh_product_real, LinIsing.UISDC.SpectralLens.sinh_product_real_pos, LinIsing.UISDC.Transfer.SourceData.manuscript_transfer, LinIsing.UISDC.Transfer.SourceData.normal_jet_majorant, LinIsing.UISDC.Transfer.SourceData.particle_estimate, LinIsing.UISDC.Transfer.power_eq_aggregate, LinIsing.UISDC.Transfer.sine_weight_physical, LinIsing.UISDC.Transfer.total_momentum_lift, LinIsing.UISDC.Transfer.transfer_power_derivative_estimate, LinIsing.UISDC.WholeSpectrum.approach_both_nonpositive, LinIsing.UISDC.WholeSpectrum.approach_zero_positive, LinIsing.UISDC.WholeSpectrum.connected_no_frontier, LinIsing.UISDC.WholeSpectrum.endpoint_representation, LinIsing.UISDC.WholeSpectrum.exact_frontier, LinIsing.UISDC.WholeSpectrum.factor_neg, LinIsing.UISDC.WholeSpectrum.factor_pos, LinIsing.UISDC.WholeSpectrum.first_zero_approach, LinIsing.UISDC.WholeSpectrum.high_component_labels, LinIsing.UISDC.WholeSpectrum.low_component_labels, LinIsing.UISDC.WholeSpectrum.manuscript_whole_spectrum, LinIsing.UISDC.WholeSpectrum.mixed_sign_spectral, LinIsing.UISDC.WholeSpectrum.normalized_high, LinIsing.UISDC.WholeSpectrum.normalized_low, LinIsing.UISDC.WholeSpectrum.peak_monotone, LinIsing.UISDC.WholeSpectrum.phase_component_at, LinIsing.UISDC.WholeSpectrum.positive_negative_mem, LinIsing.UISDC.WholeSpectrum.reflected_spectrum, LinIsing.UISDC.WholeSpectrum.shifted_component, LinIsing.UISDC.WholeSpectrum.signed_component, LinIsing.UISDC.WholeSpectrum.spectrum_iff_nonpositive, LinIsing.UISDC.WholeSpectrum.translated_spectrum, LinIsing.UISDC.WholeSpectrum.zero_monotone, LinIsing.UISDC.Winding.shifted_gaussian_sum, LinIsing.UISDC.Winding.windingDistance_isLeast, LinIsing.UISDC.angularEnergy_offSegment, LinIsing.UISDC.complete_physical_main, LinIsing.UISDC.corner_identity, LinIsing.UISDC.diagonal_spectrum_iff, LinIsing.UISDC.endpoint_factors_neg_of_low, LinIsing.UISDC.endpoint_factors_pos_of_high, LinIsing.UISDC.high_real_iff, LinIsing.UISDC.joukowski_unit_iff, LinIsing.UISDC.low_real_iff, LinIsing.UISDC.magnetization_square_nonneg, LinIsing.UISDC.norm_p_sq, LinIsing.UISDC.norm_sinh_sq, LinIsing.UISDC.numerator_ne_zero_on_axis, LinIsing.UISDC.offSpectrum_root_eq_diskRoot, LinIsing.UISDC.one_lt_norm_p_of_factors, LinIsing.UISDC.onsite_subtraction, LinIsing.UISDC.physicalRoot_simple, LinIsing.UISDC.physicalRoot_spec, LinIsing.UISDC.physicalRoot_unique, LinIsing.UISDC.physical_functions, LinIsing.UISDC.physical_main, LinIsing.UISDC.physical_moduli, LinIsing.UISDC.physical_real_identification, LinIsing.UISDC.realTwoSpin_origin, LinIsing.UISDC.real_profile_identity, ODE_solution_unique_of_eventually]
