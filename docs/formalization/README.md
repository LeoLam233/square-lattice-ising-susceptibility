# Formalization coverage

## Isotropic susceptibility

`LinIsing.UISDC.IsotropicResponse.manuscript_from_sources` takes the periodic real-axis expansion specialized to equal positive couplings, the isotropic boundary values at each fixed displacement, and the finite simple-graph GHS inequality. It derives the site expansion and the physical energy-field response, then proves the manuscript's natural-boundary and differential-transcendence conclusions. The project covers the pair-product and full-tail bounds, the first-resonance divergence and its passage to the full sum, the physical low-temperature branches, and the series normalization. The magnetic response is a two-sided derivative in the high-temperature phase and a right derivative in the low-temperature plus phase. [Physical entry](../../lean/isotropic/IsingCommon/ManuscriptIsotropicResponse.lean) · [Imports](../../lean/isotropic/IsoManuscript.lean)

## Anisotropic susceptibility

`LinIsing.UISDC.RealPlane.manuscript_from_sources` takes the ordered plane expansion in each open real phase, the finite GKS boundary comparison, the thermodynamic box-state and clustering data, and the homogeneous plus/minus mixture specialized to pair observables. It derives the physical state and site-series identification and supplies the eight statements of the main theorem. These cover the complex coupling domains, the physical holomorphic sums, joint nonextension, fixed positive ratios, equal couplings, regular boundary derivatives, sharp asymptotics and differential transcendence. `LinIsing.UISDC.EnergyField.energy_field_derivative` separately establishes the physical field derivative using finite labelled-graph GHS, derived from simple-graph GHS. The analytic transfer and collar integrals also have formal measurability and cutoff-representative proofs. [Physical entry](../../lean/anisotropic/IsingCommon/ManuscriptPlaneIdentification.lean#L133) · [Field derivative](../../lean/anisotropic/IsingCommon/UISDCManuscriptFieldResponse.lean#L1195) · [Imports](../../lean/anisotropic/BoundaryJetsManuscript.lean)

## Manuscript correspondence

The target table identifies 84 statements by line number in the released TeX. The declaration table lists 631 target and substep mappings. Match the tables by the identifier in the first column. The real-variable theorem register gives the cited formulas and theorems, the quantifiers and hypotheses, the Lean premise names, and their use in each proof. [Manuscript targets](targets.tsv) · [Lean declaration mappings](declarations.tsv) · [External theorem register](EXTERNAL_INPUTS.md) · [Detailed theorem table](external-inputs.tsv)

## Source attribution

Both projects retain the imported Lean material identified in the source-attribution table from Dehao Lin's earlier eight-paper collection, with its MIT code license and accompanying documentation license notice. The third-party dependency sources distributed in the standalone ZIPs retain the notices from their pinned Git revisions. [Imported module attribution](upstream-source-attribution.tsv) · [Pinned upstream source](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/fd0fd6ebe8b82a00184735ad06c0db483923c244/lean) · [License notices](../../third-party/ising-bulk-natural-boundary/)
