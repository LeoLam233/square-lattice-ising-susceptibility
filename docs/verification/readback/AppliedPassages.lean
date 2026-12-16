import IsoManuscript
import BoundaryJetsManuscript
import PaperAuditSupport

/-!
Closed, explicitly applied legacy terms in the correspondence table.
This is a readback tool, not a new premise or a new mathematical theorem.
The kernel computes the type in the empty local context. The direct
application of the named old declaration is mandatory; local mathematical
hypotheses are kept. Reject any remaining source parameter by name.
-/
open LinIsing.UISDC
open Lean Elab Command
set_option pp.fullNames true
set_option pp.proofs false
set_option maxHeartbeats 0

elab "#applied " n:ident " => " stx:term : command => liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize stx none)
  if e.hasMVar || e.hasFVar then throwError "not a closed expression: {e}"
  unless e.getUsedConstants.contains n.getId do throwError "missing declared target {n}"
  let .ok ty := Kernel.check (← getEnv) {} e | throwError "kernel rejection: {n}"
  unless ← Meta.isProp ty do throwError "not a proof: {n}"
  let forbidden := #[``LinIsing.ISO.PublishedSiteExpansion,``LinIsing.ISO.PublishedEnergyResponse,
    ``IsotropicResponse.PeriodicExpansion,``IsotropicResponse.IsotropicBoundaryValues,
    ``External.publishedONGP,``Graph.publishedFiniteGraphGHS,``Graph.publishedSimpleGraphGHS,
    ``BoundaryJets.Physical.FiniteIsingGHS,``BoundaryJets.Physical.FiniteIsingGKS2,
    ``RealPlane.OrderedPlaneSeries,``RealPlane.FiniteBoundaryComparison,``RealPlane.BoxStates,
    ``RealPlane.HomogeneousPairMixture,``RealPlane.PlaneFormFactorsAt]
  let mut t := ty
  while t.isForall do
    for k in t.bindingDomain!.getUsedConstants do
      if forbidden.contains k then throwError "residual source parameter: {k}"
    t := t.bindingBody!
  logInfo m!"APPLIED_KERNEL_CHECK|{n.getId}\n{ty}"

-- Table: 1,2
#applied LinIsing.UISDC.IsotropicResponse.physical_identifications =>
  (@IsotropicResponse.physical_identifications (RealSpin.iso_ff RealSpin.scalar_expansion) (RealSpin.iso_boundary RealSpin.scalar_expansion) RealSpin.Four.simple_graph_ghs)
-- Table: 1,2
#applied LinIsing.UISDC.IsotropicResponse.manuscript_from_sources =>
  (@IsotropicResponse.manuscript_from_sources (RealSpin.iso_ff RealSpin.scalar_expansion) (RealSpin.iso_boundary RealSpin.scalar_expansion) RealSpin.Four.simple_graph_ghs)
-- Table: 1,4
#applied LinIsing.UISDC.IsotropicResponse.isotropic_plane_series =>
  (@IsotropicResponse.isotropic_plane_series (RealSpin.iso_ff RealSpin.scalar_expansion))
-- Table: 1,4
#applied LinIsing.UISDC.IsotropicResponse.site_expansion =>
  (@IsotropicResponse.site_expansion (RealSpin.iso_ff RealSpin.scalar_expansion) (RealSpin.iso_boundary RealSpin.scalar_expansion))
-- Table: 1,17
#applied LinIsing.UISDC.IsotropicResponse.fixed_field_slope =>
  (@IsotropicResponse.fixed_field_slope RealSpin.Four.finite_graph_ghs)
-- Table: 1,17
#applied LinIsing.UISDC.EnergyField.genuine_local_slope =>
  (fun (β Jx Jy : ℝ) => @EnergyField.genuine_local_slope β Jx Jy RealSpin.Four.finite_graph_ghs)
-- Table: 1,17
#applied LinIsing.UISDC.EnergyField.plus_uniform_secant =>
  (@EnergyField.plus_uniform_secant RealSpin.Four.finite_graph_ghs)
-- Table: 1,17
#applied LinIsing.UISDC.IsotropicResponse.energy_response =>
  (@IsotropicResponse.energy_response RealSpin.isotropic_sites_and_response.1 (RealSpin.iso_boundary RealSpin.scalar_expansion) RealSpin.Four.simple_graph_ghs)
-- Table: 3
#applied LinIsing.ISO.normalized_statistical_identity =>
  (@LinIsing.ISO.normalized_statistical_identity RealSpin.isotropic_sites_and_response.1)
-- Table: 4
#applied LinIsing.ISO.real_site_expansion_raw =>
  (@LinIsing.ISO.real_site_expansion_raw RealSpin.isotropic_sites_and_response.1)
-- Table: 25,45,47
#applied LinIsing.UISDC.External.ongp_plus_onsite =>
  (@External.ongp_plus_onsite RealSpin.Equality.via_equilibrium)
-- Table: 25,45,47
#applied LinIsing.UISDC.physical_real_identification =>
  (@physical_real_identification RealSpin.Equality.via_equilibrium)
-- Table: 25,28,45,47
#applied LinIsing.UISDC.physical_functions =>
  (@physical_functions RealSpin.Equality.via_equilibrium)
-- Table: 25,49
#applied BoundaryJets.Physical.finite_ising_uniform_secant_bound =>
  (@BoundaryJets.Physical.finite_ising_uniform_secant_bound RealSpin.Four.box_ghs)
-- Table: 25,49
#applied BoundaryJets.Physical.finite_ising_covariance_antitone =>
  (@BoundaryJets.Physical.finite_ising_covariance_antitone RealSpin.Four.box_ghs)
-- Table: 25,49
#applied LinIsing.UISDC.EnergyField.energy_field_derivative =>
  (@EnergyField.energy_field_derivative RealSpin.Equality.via_equilibrium RealSpin.Four.finite_graph_ghs)
-- Table: 25,49
#applied LinIsing.UISDC.EnergyField.temperature_slice_energy =>
  (@EnergyField.temperature_slice_energy RealSpin.Equality.via_equilibrium RealSpin.Four.finite_graph_ghs)
-- Table: 26,77
#applied LinIsing.UISDC.RealPlane.manuscript_from_sources =>
  (@RealPlane.manuscript_from_sources RealSpin.scalar_expansion RealSpin.Edges.finite_comparison RealSpin.Equality.boxes_all RealSpin.Equality.mixture_all)
-- Table: 31,48
#applied LinIsing.UISDC.EqualRatio.equal_couplings =>
  (@EqualRatio.equal_couplings RealSpin.Equality.via_equilibrium)
-- Table: 45
#applied LinIsing.UISDC.RealPlane.unordered_plane_series =>
  (fun (p : Phase) (x y : ℝ) (h : realPhase p x y) => @RealPlane.unordered_plane_series p x y (RealSpin.scalar_expansion p x y h) (fun v => (RealSpin.Particles.positive_series h v).summable))
-- Table: 45
#applied LinIsing.UISDC.RealPlane.plane_axis_limit =>
  (fun (p : Phase) (x y : ℝ) (h : realPhase p x y) => @RealPlane.plane_axis_limit p x y h (RealSpin.real_plane_expansion p x y h))
-- Table: 47
#applied LinIsing.UISDC.RealPlane.equal_even_moments =>
  (fun (x y : ℝ) (hx : 0<x) (hy : 0<y) => @RealPlane.equal_even_moments x y (RealSpin.Equality.mixture_all x y hx hy))
-- Table: 47
#applied LinIsing.UISDC.RealPlane.periodic_is_plus =>
  (fun (p : Phase) (x y : ℝ) (h : realPhase p x y) => @RealPlane.periodic_is_plus p x y (RealSpin.real_plane_expansion p x y h) (RealSpin.Edges.finite_comparison x y h.1 h.2.1))
-- Table: 47
#applied LinIsing.UISDC.RealPlane.state_and_order_parameter =>
  (fun (p : Phase) (x y : ℝ) (h : realPhase p x y) => @RealPlane.state_and_order_parameter p x y h (RealSpin.real_plane_expansion p x y h) (RealSpin.Edges.finite_comparison x y h.1 h.2.1) (RealSpin.Equality.boxes_all x y h.1 h.2.1) (RealSpin.Equality.mixture_all x y h.1 h.2.1))
-- Table: 47
#applied LinIsing.UISDC.RealPlane.real_spin_identification =>
  (@RealPlane.real_spin_identification RealSpin.scalar_expansion RealSpin.Edges.finite_comparison RealSpin.Equality.boxes_all RealSpin.Equality.mixture_all)
-- Table: S12
#applied LinIsing.UISDC.EqualRatio.equal_temperature_field =>
  (fun (p : Phase) (s J : ℝ) (hJ : 0<J) (hs : s∈LinIsing.ISO.realInterval (EqualRatio.shortPhase p)) => @EqualRatio.equal_temperature_field p s J hJ hs RealSpin.Equality.via_equilibrium RealSpin.Four.finite_graph_ghs)

run_cmd Lean.logInfo "ALL_26_APPLIED_TERMS_CHECKED"
