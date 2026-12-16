# From the manuscripts to Lean

The links pair passages in the two TeX sources with a first declaration to inspect. The [declaration index](declarations.tsv) includes the supporting results and their source lines. The [passage index](targets.tsv) records the SHA-256 of each passage with LF separators.

## Isotropic susceptibility

| ID | Manuscript | Lean |
| --- | --- | --- |
| 1 | [Physical phases, the energy field and the full lattice sum](../../isotropic-susceptibility.tex#L51-L81) | [`isotropic_sites_and_response`](../../lean/isotropic/IsingCommon/RealIsotropicClosed.lean#L10) |
| 2 | [Main theorem](../../isotropic-susceptibility.tex#L82-L89) | [`revised_isotropic`](../../lean/isotropic/IsingCommon/ExactShortComplete.lean#L51) |
| 3 | [Energy coordinates, normalization and particle parity](../../isotropic-susceptibility.tex#L91-L113) | [`revised_isotropic`](../../lean/isotropic/IsingCommon/ExactShortComplete.lean#L51) |
| 4 | [Unit fugacity, angular kernel and boundary conditions](../../isotropic-susceptibility.tex#L114-L170) | [`iso_ff`](../../lean/isotropic/IsingCommon/RealShortReduction.lean#L26) |
| 5 | [Pair product on a common contour](../../isotropic-susceptibility.tex#L171-L182) | [`physical_pair_bound`](../../lean/isotropic/IsingCommon/ISOPairBound.lean#L60) |
| 6 | [Summation order, lattice symmetries and the origin](../../isotropic-susceptibility.tex#L183-L280) | [`physical_site_interchange`](../../lean/isotropic/IsingCommon/ISOSiteAnalytic.lean#L82) |
| 7 | [Decay on an angular graph](../../isotropic-susceptibility.tex#L304-L314) | [`physical_phase_estimate`](../../lean/isotropic/IsingCommon/ISOCompactPhase.lean#L59) |
| 8 | [Denominators on the deformed contour](../../isotropic-susceptibility.tex#L356-L369) | [`physical_contour_gaps`](../../lean/isotropic/IsingCommon/ISOContourGap.lean#L70) |
| 9 | [Site derivatives and the high-particle tail](../../isotropic-susceptibility.tex#L401-L413) | [`physical_site_tail`](../../lean/isotropic/IsingCommon/ISOTailTrace.lean#L63) |
| 10 | [Deformation at fixed total angle](../../isotropic-susceptibility.tex#L475-L493) | [`physical_constrained_graph_integral`](../../lean/isotropic/IsingCommon/ISOPhysicalConstrained.lean#L53) |
| 11 | [Local expansion, least resonant order, endpoints and angular mass](../../isotropic-susceptibility.tex#L494-L670) | [`surface_normalization`](../../lean/isotropic/IsingCommon/ExactSurface.lean#L55) |
| 12 | [Leading term at the first resonance](../../isotropic-susceptibility.tex#L692-L719) | [`exact_first`](../../lean/isotropic/IsingCommon/ExactShortComplete.lean#L34) |
| 13 | [Physical direction, amplitude and remainders](../../isotropic-susceptibility.tex#L720-L800) | [`constant`](../../lean/isotropic/IsingCommon/ExactConstants.lean#L21) |
| 14 | [Density, physical branches and the full series](../../isotropic-susceptibility.tex#L801-L825) | [`physical_reduced_boundary`](../../lean/isotropic/IsingCommon/ISOBoundaryGrowth.lean#L71) |
| 15 | [One-sided traces of the lower derivatives](../../isotropic-susceptibility.tex#L826-L835) | [`physical_regular_energy_traces`](../../lean/isotropic/IsingCommon/ISORegularEnergyTrace.lean#L55) |
| 16 | [Boundary traces, the separant and rational coefficients](../../isotropic-susceptibility.tex#L836-L902) | [`physical_separant`](../../lean/isotropic/IsingCommon/ISOSeparantReflection.lean#L82) |
| 17 | [Finite GHS and the two field derivatives](../../isotropic-susceptibility.tex#L905-L953) | [`finite_graph_ghs`](../../lean/isotropic/IsingCommon/RealFiniteGHS.lean#L68) |
| 18 | [First five-particle resonance and four centers](../../isotropic-susceptibility.tex#L954-L969) | [`endpoints`](../../lean/isotropic/IsingCommon/ExactFiveGrid.lean#L52) |
| 19 | [Gaussian constants at odd orders](../../isotropic-susceptibility.tex#L971-L990) | [`J_gaussian`](../../lean/isotropic/IsingCommon/ExactConstants.lean#L57) |
| 20 | [Logarithmic coefficient for the five-particle term and full sum](../../isotropic-susceptibility.tex#L992-L1009) | [`normalized`](../../lean/isotropic/IsingCommon/ExactFiveAmplitude.lean#L49) |
| 21 | [Radial substitution and four equal amplitudes](../../isotropic-susceptibility.tex#L1011-L1030) | [`polar_point`](../../lean/isotropic/IsingCommon/ExactNickel.lean#L31) |
| 22 | [Physical prefactor, exact amplitude and rounding](../../isotropic-susceptibility.tex#L1032-L1042) | [`physical_radial`](../../lean/isotropic/IsingCommon/ExactRadial.lean#L83) |
| 23 | [Lagrange inversion, logarithmic terms and averaging](../../isotropic-susceptibility.tex#L1043-L1057) | [`s_tanh`](../../lean/isotropic/IsingCommon/ExactSuppress.lean#L20) |
| 24 | [Numerical comparison using OEIS A002906 through degree 2043](../../isotropic-susceptibility.tex#L1059-L1071) | [`exact_complex_table`](../../docs/verification/semantics/TableMeaning.lean#L12) |
| S01 | [Real phase, exterior branch and piecewise linear contour](../../isotropic-susceptibility.tex#L281-L302) | [`continued_phase_interior`](../../lean/isotropic/IsingCommon/ISOGraphLift.lean#L66) |
| S02 | [Fixed total angle and the one-particle case](../../isotropic-susceptibility.tex#L466-L473) | [`physical_constrained_graph_integral`](../../lean/isotropic/IsingCommon/ISOPhysicalConstrained.lean#L53) |
| S03 | [Density of the two parity grids and endpoint exclusion](../../isotropic-susceptibility.tex#L671-L691) | [`grid_hits_avoiding_finite`](../../lean/isotropic/IsingCommon/ISOMesh.lean#L91) |

## Anisotropic susceptibility

| ID | Manuscript | Lean |
| --- | --- | --- |
| 25 | [Lattice, independent couplings, field and continuation](../../anisotropic-susceptibility-boundary-jets.tex#L137-L221) | [`revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| 26 | [Theorem 2.1](../../anisotropic-susceptibility-boundary-jets.tex#L222-L314) | [`revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| 27 | [Coupling domains](../../anisotropic-susceptibility-boundary-jets.tex#L225-L229) | [`coupling_domains`](../../lean/anisotropic/IsingCommon/UISDCExhaustion.lean#L252) |
| 28 | [The physical functions](../../anisotropic-susceptibility-boundary-jets.tex#L230-L234) | [`revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| 29 | [The joint boundary](../../anisotropic-susceptibility-boundary-jets.tex#L235-L242) | [`manuscript_joint_boundary`](../../lean/anisotropic/IsingCommon/UISDCCompletePhysicalMain.lean#L23) |
| 30 | [Fixed anisotropy](../../anisotropic-susceptibility-boundary-jets.tex#L243-L247) | [`manuscript_fixed_ratios`](../../lean/anisotropic/IsingCommon/UISDCPhysicalFixedRatios.lean#L66) |
| 31 | [Equal couplings](../../anisotropic-susceptibility-boundary-jets.tex#L248-L263) | [`equal_couplings`](../../lean/anisotropic/IsingCommon/UISDCEqualProofMain.lean#L28) |
| 32 | [Boundary derivatives](../../anisotropic-susceptibility-boundary-jets.tex#L264-L285) | [`manuscript_boundary_derivatives`](../../lean/anisotropic/IsingCommon/ManuscriptPlaneIdentification.lean#L18) |
| 33 | [Sharp asymptotics](../../anisotropic-susceptibility-boundary-jets.tex#L286-L303) | [`manuscript_sharp_asymptotics`](../../lean/anisotropic/IsingCommon/UISDCCompletePhysicalMain.lean#L27) |
| 34 | [Differential transcendence](../../anisotropic-susceptibility-boundary-jets.tex#L304-L312) | [`revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| 35 | [Endpoint incidence determines the spectral frontier](../../anisotropic-susceptibility-boundary-jets.tex#L338-L348) | [`full_endpoint_equivalence`](../../lean/anisotropic/IsingCommon/UISDCEndpoint.lean#L140) |
| 36 | [Exact physical domains and branches](../../anisotropic-susceptibility-boundary-jets.tex#L381-L399) | [`coupling_domains`](../../lean/anisotropic/IsingCommon/UISDCExhaustion.lean#L252) |
| 37 | [The whole spectral set](../../anisotropic-susceptibility-boundary-jets.tex#L468-L474) | [`manuscript_whole_spectrum`](../../lean/anisotropic/IsingCommon/UISDCWholeSpectrum.lean#L105) |
| 38 | [Canonical transfer root](../../anisotropic-susceptibility-boundary-jets.tex#L497-L509) | [`compact_complex_strip`](../../lean/anisotropic/IsingCommon/UISDCRootStrip.lean#L22) |
| 39 | [Regular faces, coordinates, and dense phases](../../anisotropic-susceptibility-boundary-jets.tex#L525-L543) | [`manuscript_regular_faces`](../../lean/anisotropic/IsingCommon/UISDCManuscriptFaces.lean#L36) |
| 40 | [Temperature domains at each positive coupling ratio](../../anisotropic-susceptibility-boundary-jets.tex#L601-L736) | [`manuscript_fixed_ratios`](../../lean/anisotropic/IsingCommon/UISDCPhysicalFixedRatios.lean#L66) |
| 41 | [Regular points on each prescribed line](../../anisotropic-susceptibility-boundary-jets.tex#L737-L745) | [`manuscript_prescribed_edges`](../../lean/anisotropic/IsingCommon/UISDCManuscriptSlices.lean#L63) |
| 42 | [Periods, local width and accumulation of finite-volume zeros](../../anisotropic-susceptibility-boundary-jets.tex#L792-L863) | [`band`](../../lean/anisotropic/IsingCommon/UISDCSpectrumSet.lean#L43) |
| 43 | [Inward deformation and componentwise continuation](../../anisotropic-susceptibility-boundary-jets.tex#L866-L875) | [`inward_component`](../../lean/anisotropic/IsingCommon/UISDCInwardComponent.lean#L20) |
| 44 | [Disk and exterior coordinates](../../anisotropic-susceptibility-boundary-jets.tex#L904-L916) | [`diagonal_spectrum_iff`](../../lean/anisotropic/IsingCommon/UISDCGeometry.lean#L140) |
| 45 | [Physical expansion and the vacuum term](../../anisotropic-susceptibility-boundary-jets.tex#L959-L1023) | [`real_plane_expansion`](../../lean/anisotropic/IsingCommon/RealExpansion.lean#L54) |
| 46 | [The pair product and the two-circle lattice integral](../../anisotropic-susceptibility-boundary-jets.tex#L1024-L1088) | [`double_site_independent`](../../lean/anisotropic/IsingCommon/UISDCPhysicalContours.lean#L97) |
| 47 | [Ordered limits, Gibbs states and summation over sites](../../anisotropic-susceptibility-boundary-jets.tex#L1089-L1199) | [`all_widths`](../../lean/anisotropic/IsingCommon/RealAllWidths.lean#L80) |
| 48 | [Equal couplings, low temperature and the origin](../../anisotropic-susceptibility-boundary-jets.tex#L1200-L1271) | [`equal_couplings`](../../lean/anisotropic/IsingCommon/UISDCEqualProofMain.lean#L28) |
| 49 | [Field normalization, phase-dependent derivatives and temperature slices](../../anisotropic-susceptibility-boundary-jets.tex#L1272-L1315) | [`finite_graph_ghs`](../../lean/anisotropic/IsingCommon/RealFiniteGHS.lean#L68) |
| 50 | [A retained collision block](../../anisotropic-susceptibility-boundary-jets.tex#L1350-L1364) | [`manuscript_retained_block`](../../lean/anisotropic/IsingCommon/UISDCManuscriptGaussian.lean#L164) |
| 51 | [Tail derivatives at a noncollinear edge](../../anisotropic-susceptibility-boundary-jets.tex#L1386-L1412) | [`noncollinear_budget_all_cutoffs`](../../lean/anisotropic/IsingCommon/UISDCNoncollinearBudget.lean#L64) |
| 52 | [Tail derivatives at an isotropic edge](../../anisotropic-susceptibility-boundary-jets.tex#L1505-L1526) | [`manuscript_isotropic_budget`](../../lean/anisotropic/IsingCommon/UISDCEqualProofBudgetManuscript.lean#L1004) |
| 53 | [Lattice coordinates and grouping by direction](../../anisotropic-susceptibility-boundary-jets.tex#L1528-L1567) | [`fejer_sector_sum_bound`](../../lean/anisotropic/IsingCommon/UISDCEqualProofGroups.lean#L543) |
| 54 | [Decay on the angular contour](../../anisotropic-susceptibility-boundary-jets.tex#L1568-L1579) | [`physical_phase_estimate`](../../lean/anisotropic/IsingCommon/ISOCompactPhase.lean#L59) |
| 55 | [Summation on a lattice shell](../../anisotropic-susceptibility-boundary-jets.tex#L1683-L1691) | [`fejer_sector_sum_bound`](../../lean/anisotropic/IsingCommon/UISDCEqualProofGroups.lean#L543) |
| 56 | [Shell sums, parity tails and moduli of continuity](../../anisotropic-susceptibility-boundary-jets.tex#L1692-L1769) | [`boundaryJet_sqrt_modulus`](../../lean/anisotropic/IsingCommon/UISDCEqualProofBudgetManuscript.lean#L470) |
| 57 | [Deformation with fixed real collision charts](../../anisotropic-susceptibility-boundary-jets.tex#L1789-L1797) | [`fixed_sides_box_stokes`](../../lean/anisotropic/IsingCommon/UISDCEqualProofUnrotated.lean#L21) |
| 58 | [Complete finite jets](../../anisotropic-susceptibility-boundary-jets.tex#L1995-L2006) | [`manuscript_complete_energy_jets`](../../lean/anisotropic/IsingCommon/UISDCEqualProofIntervalHead.lean#L83) |
| 59 | [Full-tail noncancellation at a positive edge](../../anisotropic-susceptibility-boundary-jets.tex#L2047-L2072) | [`manuscript_positive_even_periods`](../../lean/anisotropic/IsingCommon/UISDCManuscriptPhysicalPeriods.lean#L110) |
| 60 | [Exchange of axes, conjugation and the two negative edges](../../anisotropic-susceptibility-boundary-jets.tex#L2122-L2142) | [`negative_physical_indicator`](../../lean/anisotropic/IsingCommon/UISDCCompletePhysicalMain.lean#L15) |
| 61 | [The first equality resonance](../../anisotropic-susceptibility-boundary-jets.tex#L2165-L2174) | [`angle_endpoint_exclusion`](../../lean/anisotropic/IsingCommon/UISDCEqualProofPrimeArithmetic.lean#L696) |
| 62 | [A sharp first-particle period](../../anisotropic-susceptibility-boundary-jets.tex#L2223-L2237) | [`prime_zeta_first`](../../lean/anisotropic/IsingCommon/UISDCEqualProofZetaDerivative.lean#L44) |
| 63 | [Physical measure, integral constants and errors](../../anisotropic-susceptibility-boundary-jets.tex#L2238-L2312) | [`manuscript_sharp_radial`](../../lean/anisotropic/IsingCommon/UISDCEqualProofSharpManuscript.lean#L1055) |
| 64 | [Sharp radial remainders for the reduced susceptibility](../../anisotropic-susceptibility-boundary-jets.tex#L2313-L2342) | [`manuscript_sharp_radial`](../../lean/anisotropic/IsingCommon/UISDCEqualProofSharpManuscript.lean#L1055) |
| 65 | [The first diagonal resonance](../../anisotropic-susceptibility-boundary-jets.tex#L2404-L2424) | [`all_primitive_scaled_jets`](../../lean/anisotropic/IsingCommon/UISDCEqualProofDiagonalAllAngles.lean#L124) |
| 66 | [Primitive orders, density and arc length](../../anisotropic-susceptibility-boundary-jets.tex#L2425-L2507) | [`manuscript_explicit_arc_orders`](../../lean/anisotropic/IsingCommon/UISDCEqualProofDiagonalArcs.lean#L82) |
| 67 | [Exact full-index indicator](../../anisotropic-susceptibility-boundary-jets.tex#L2550-L2571) | [`physical_negative_indicator`](../../lean/anisotropic/IsingCommon/UISDCLocalUniformJetBound.lean#L205) |
| 68 | [Traces, pole decomposition, windings and uniform bounds](../../anisotropic-susceptibility-boundary-jets.tex#L2582-L2748) | [`complete_integrand_eq_weight`](../../lean/anisotropic/IsingCommon/UISDCLocalPhysicalDensity.lean#L66) |
| 69 | [Fourth moment of the Vandermonde determinant, complex beta integral and residues](../../anisotropic-susceptibility-boundary-jets.tex#L2749-L2898) | [`manuscript_fourth_moment`](../../lean/anisotropic/IsingCommon/UISDCLocalFourthRadialLaw.lean#L75) |
| 70 | [The two nearest windings](../../anisotropic-susceptibility-boundary-jets.tex#L2899-L2909) | [`physical_winding_pair_relative`](../../lean/anisotropic/IsingCommon/UISDCLocalWindingPairRelative.lean#L114) |
| 71 | [Upper envelope and model amplitude](../../anisotropic-susceptibility-boundary-jets.tex#L2977-L3031) | [`compact_physical_jet_upper`](../../lean/anisotropic/IsingCommon/UISDCLocalUniformJetBound.lean#L141) |
| 72 | [A dominant particle number](../../anisotropic-susceptibility-boundary-jets.tex#L3032-L3044) | [`middle_window_scales`](../../lean/anisotropic/IsingCommon/UISDCLocalWindowMass.lean#L13) |
| 73 | [Complex remainders, phase and lower bound on the same subsequence](../../anisotropic-susceptibility-boundary-jets.tex#L3045-L3142) | [`physical_same_sequence`](../../lean/anisotropic/IsingCommon/UISDCLocalFullPrescribedCoefficient.lean#L76) |
| 74 | [Analytic coordinate and factor transport](../../anisotropic-susceptibility-boundary-jets.tex#L3149-L3160) | [`manuscript_real_analytic_transport`](../../lean/anisotropic/IsingCommon/UISDCLocalFormalTransport.lean#L103) |
| 75 | [Unramified changes of variable, prefactors and zero radius](../../anisotropic-susceptibility-boundary-jets.tex#L3161-L3193) | [`negative_physical_indicator`](../../lean/anisotropic/IsingCommon/UISDCCompletePhysicalMain.lean#L15) |
| 76 | [Separant criterion](../../anisotropic-susceptibility-boundary-jets.tex#L3204-L3211) | [`manuscript_separant`](../../lean/anisotropic/IsingCommon/UISDCSepProofManuscript.lean#L911) |
| 77 | [Assembly of the physical germs and the main theorem](../../anisotropic-susceptibility-boundary-jets.tex#L3246-L3349) | [`revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| 78 | [The radial derivation](../../anisotropic-susceptibility-boundary-jets.tex#L3350-L3357) | [`manuscript_radial_derivation`](../../lean/anisotropic/IsingCommon/UISDCEulerPhysical.lean#L33) |
| 79 | [Radial derivatives and physical normalization](../../anisotropic-susceptibility-boundary-jets.tex#L3358-L3391) | [`manuscript_radial_derivation`](../../lean/anisotropic/IsingCommon/UISDCEulerPhysical.lean#L33) |
| 80 | [A pointwise bound for the complete pair product](../../anisotropic-susceptibility-boundary-jets.tex#L3410-L3427) | [`physical_pair_estimate`](../../lean/anisotropic/IsingCommon/UISDCPairLimits.lean#L59) |
| 81 | [Periods at fixed total momentum](../../anisotropic-susceptibility-boundary-jets.tex#L3553-L3573) | [`manuscript_gaussian_period`](../../lean/anisotropic/IsingCommon/UISDCLocalManuscriptPeriods.lean#L44) |
| 82 | [Derivatives of a transfer sum](../../anisotropic-susceptibility-boundary-jets.tex#L3613-L3643) | [`manuscript_transfer`](../../lean/anisotropic/IsingCommon/UISDCLocalManuscriptTransfer.lean#L62) |
| 83 | [A scalar integral for a fixed collision](../../anisotropic-susceptibility-boundary-jets.tex#L3676-L3707) | [`manuscript_local_period`](../../lean/anisotropic/IsingCommon/UISDCLocalManuscriptCollision.lean#L67) |
| S04 | [Endpoint signs in each phase](../../anisotropic-susceptibility-boundary-jets.tex#L778-L782) | [`high_sign`](../../docs/verification/examples/PaperEdges.lean#L13) |
| S05 | [Complex parameter chart and uniform derivative bounds](../../anisotropic-susceptibility-boundary-jets.tex#L782-L790) | [`doubled_determinant`](../../docs/verification/examples/PaperEdges.lean#L86) |
| S06 | [Quadratic spectral width and fourth-order remainder](../../anisotropic-susceptibility-boundary-jets.tex#L792-L807) | [`band`](../../lean/anisotropic/IsingCommon/UISDCSpectrumSet.lean#L43) |
| S07 | [Imaginary axis, double zeros and periods](../../anisotropic-susceptibility-boundary-jets.tex#L808-L818) | [`imaginary`](../../lean/anisotropic/IsingCommon/UISDCSpectrumSet.lean#L85) |
| S08 | [Finite spectral zeros for both parities](../../anisotropic-susceptibility-boundary-jets.tex#L819-L830) | [`grid_equations_approximate`](../../lean/anisotropic/IsingCommon/UISDCSpectrumLocallyUniform.lean#L20) |
| S09 | [Principal root in the high-temperature lens and displacement at the negative endpoint](../../anisotropic-susceptibility-boundary-jets.tex#L831-L850) | [`product_real_pos_on_lens`](../../lean/anisotropic/IsingCommon/UISDCSpectrumPhysicalLens.lean#L53) |
| S10 | [Collinearity criterion away from the imaginary axis](../../anisotropic-susceptibility-boundary-jets.tex#L851-L862) | [`collinear_both_edges`](../../lean/anisotropic/IsingCommon/UISDCSpectrumCollinearEdges.lean#L17) |
| S11 | [Detours in the unramified Riemann domain](../../anisotropic-susceptibility-boundary-jets.tex#L896-L902) | [`no_unramified_first_exit`](../../lean/anisotropic/IsingCommon/UISDCPhysicalPathContinuation.lean#L206) |
| S12 | [Low-temperature descent, branch values and energy factor](../../anisotropic-susceptibility-boundary-jets.tex#L947-L957) | [`particle_deck`](../../lean/anisotropic/IsingCommon/UISDCEqualDescent.lean#L59) |
| S13 | [Noncollinear endpoint and physical power](../../anisotropic-susceptibility-boundary-jets.tex#L1316-L1348) | [`boundary_pole_forces_resonance`](../../lean/anisotropic/IsingCommon/UISDCManuscriptTransferCollar.lean#L588) |
| S14 | [Parity tail beyond the first singular order](../../anisotropic-susceptibility-boundary-jets.tex#L1467-L1470) | [`noncollinear_budget_all_cutoffs`](../../lean/anisotropic/IsingCommon/UISDCNoncollinearBudget.lean#L64) |
| S15 | [Common sign in the angular constraint and the kernel](../../anisotropic-susceptibility-boundary-jets.tex#L1483-L1503) | [`signed_common_density`](../../lean/anisotropic/IsingCommon/UISDCEqualProofSigned.lean#L24) |
| S16 | [Shrinking disks and a retained block in one direction](../../anisotropic-susceptibility-boundary-jets.tex#L1639-L1682) | [`graph_site_and_group`](../../lean/anisotropic/IsingCommon/UISDCEqualProofShellBounds.lean#L657) |
| S17 | [Fejér grouping of nearby directions](../../anisotropic-susceptibility-boundary-jets.tex#L1683-L1716) | [`fejer_actual_site_density_group`](../../lean/anisotropic/IsingCommon/UISDCEqualProofGroups.lean#L153) |
| S18 | [Exceptional orders and centers on the real graph](../../anisotropic-susceptibility-boundary-jets.tex#L1771-L1787) | [`signed_exceptions_eq`](../../lean/anisotropic/IsingCommon/UISDCEqualProofFinite.lean#L52) |
| S19 | [Three-particle example at x = 1 with negative sign](../../anisotropic-susceptibility-boundary-jets.tex#L1891-L1896) | [`branch_values`](../../docs/verification/examples/PaperThree.lean#L38) |
| S20 | [Continuation without collisions, one particle and reflection](../../anisotropic-susceptibility-boundary-jets.tex#L1974-L1994) | [`signed_regular_coefficient`](../../lean/anisotropic/IsingCommon/UISDCEqualProofFinite.lean#L78) |
| S21 | [First finite resonance for prime phases at the positive endpoint](../../anisotropic-susceptibility-boundary-jets.tex#L2022-L2045) | [`physical_positive_cutoff`](../../lean/anisotropic/IsingCommon/UISDCPhysicalCutoffPeriod.lean#L101) |
| S22 | [Off-diagonal prime family and the four angles](../../anisotropic-susceptibility-boundary-jets.tex#L2143-L2163) | [`four_distinct_angles`](../../lean/anisotropic/IsingCommon/UISDCEqualProofPrimeArithmetic.lean#L879) |
| S23 | [Four phases and amplitudes in independent angular coordinates](../../anisotropic-susceptibility-boundary-jets.tex#L2204-L2221) | [`positive_four_constants`](../../lean/anisotropic/IsingCommon/UISDCEqualProofSharpManuscript.lean#L233) |
| S24 | [Attainment of both moduli by the physical tails](../../anisotropic-susceptibility-boundary-jets.tex#L2384-L2400) | [`resonant_chain_formula`](../../lean/anisotropic/IsingCommon/UISDCEqualProofResonantIncrement.lean#L43) |
| S25 | [Angular roots, inward domain and full sum at the negative odd edge](../../anisotropic-susceptibility-boundary-jets.tex#L2508-L2548) | [`common_physical_anisotropy_log`](../../lean/anisotropic/IsingCommon/UISDCLocalUniformMovingDensity.lean#L14) |
| S26 | [Nearest windings and the complex model](../../anisotropic-susceptibility-boundary-jets.tex#L2961-L2975) | [`full_model_amplitude`](../../lean/anisotropic/IsingCommon/UISDCLocalNeutralModel.lean#L34) |
| S27 | [Boundary arc chosen for the order of a proposed differential equation](../../anisotropic-susceptibility-boundary-jets.tex#L3194-L3202) | [`obstruction_collar_of_jets`](../../lean/anisotropic/IsingCommon/UISDCSepProofPhysicalCollar.lean#L21) |
| S28 | [Fixed total angle and normalization of the pair factors](../../anisotropic-susceptibility-boundary-jets.tex#L3392-L3408) | [`physical_pair_limit`](../../lean/anisotropic/IsingCommon/UISDCNoncollinearArray.lean#L66) |
| S29 | [Gaussian mass and common translation](../../anisotropic-susceptibility-boundary-jets.tex#L3539-L3551) | [`vandermonde_gaussian_original`](../../lean/anisotropic/IsingCommon/UISDCLocalGaussianIBP.lean#L123) |
| S30 | [All lifts of the momentum plane](../../anisotropic-susceptibility-boundary-jets.tex#L3604-L3611) | [`total_momentum_lift`](../../lean/anisotropic/IsingCommon/UISDCLocalTransferRectangle.lean#L34) |
