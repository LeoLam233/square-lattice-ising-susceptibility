# Formalization coverage

The [statement table](targets.tsv) uses line numbers in the **v1.1.0** sources for the [isotropic paper](https://github.com/LeoLam233/square-lattice-ising-susceptibility/blob/v1.1.0/isotropic-susceptibility.tex) and the [anisotropic paper](https://github.com/LeoLam233/square-lattice-ising-susceptibility/blob/v1.1.0/anisotropic-susceptibility-boundary-jets.tex). The table and the [Lean declarations](declarations.tsv) share the identifiers in their first columns.

[Mathematical inputs](EXTERNAL_INPUTS.md) · [Hypotheses and sources](external-inputs.tsv) · [Build and replay](../../REPRODUCE.md) · [Verification results](../../TECHNICAL_VERIFICATION.md)

## Isotropic susceptibility

[`LinIsing.UISDC.IsotropicResponse.manuscript_from_sources`](../../lean/isotropic/IsingCommon/ManuscriptIsotropicResponse.lean#L176) assumes the periodic expansion at equal positive couplings, the isotropic boundary values at each fixed displacement and the finite simple-graph GHS inequality. It derives the site expansion and the magnetic response, then proves the natural boundary and differential transcendence in both phases.

The [isotropic project](../../lean/isotropic/IsoManuscript.lean) proves the pair-product bound, contour deformations and estimates on the infinite tail. At the resonances used in the proof, it establishes divergence of the relevant derivative along the chosen ray and boundedness of the lower derivatives. The [current paper](../../isotropic-susceptibility.pdf#page=9) goes further by evaluating the leading coefficient in Proposition 6 and working out the five-particle example in Appendix B.

## Anisotropic susceptibility

[`LinIsing.UISDC.RealPlane.manuscript_from_sources`](../../lean/anisotropic/IsingCommon/ManuscriptPlaneIdentification.lean#L148) takes the ordered plane expansion in each real phase, the finite boundary comparison, the box limits and clustering, and the translation-invariant mixture theorem for pair observables. From these hypotheses the proof identifies the plus-state correlations with the plane expansion.

The [anisotropic project](../../lean/anisotropic/BoundaryJetsManuscript.lean) proves all eight parts of Theorem 2.1, including joint nonextension, the fixed-ratio results, boundary derivatives in both orientations for every first index from two onwards, sharp asymptotics and differential transcendence. The last part includes the isotropic physical germs at each positive physical base point. The integral estimates include measurability of the factors and the choice of cutoff representative.

The separate [field derivative theorem](../../lean/anisotropic/IsingCommon/UISDCManuscriptFieldResponse.lean#L1195) uses the real spin identification and finite labelled-graph GHS, derived from the simple-graph inequality. In both projects the field derivative is two-sided at high temperature and a right derivative in the low-temperature plus phase.

## Source attribution

The attribution table lists the modules reused from Dehao Lin’s earlier collection and their upstream revisions. Its code carries an MIT license and its documentation a separate license notice. The standalone ZIPs include the license notices of the pinned dependencies. [Imported module attribution](upstream-source-attribution.tsv) · [Pinned upstream source](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/fd0fd6ebe8b82a00184735ad06c0db483923c244/lean) · [License notices](../../third-party/ising-bulk-natural-boundary/)
