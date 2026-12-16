# From finite spins to the susceptibility

Each project builds separately with Lean 4.34.1. The two main theorems are closed. A common real-temperature argument starts with finite spin configurations and supplies the inputs used by the complex analysis.

| Paper | Main theorem | Manuscript |
| --- | --- | --- |
| Isotropic | [`LinIsing.ISO.Sharp.revised_isotropic`](../../lean/isotropic/IsingCommon/ExactShortComplete.lean#L51) | [Main theorem, Proposition 6 and appendices](PASSAGES.md#isotropic-susceptibility) |
| Anisotropic | [`LinIsing.UISDC.RealSpin.Equality.revised_anisotropic`](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) | [Theorem 2.1 and supporting results](PASSAGES.md#anisotropic-susceptibility) |

## Common real-temperature argument

1. The [periodic two-spin function](../../lean/anisotropic/IsingCommon/ManuscriptPeriodicModel.lean#L14) is a ratio of Boltzmann sums on finite rectangles. The [length limit](../../lean/anisotropic/IsingCommon/RealRootGrids.lean#L97) gives a cylinder of fixed circumference. Its [finite-width formula](../../lean/anisotropic/IsingCommon/RealAllWidths.lean#L80) and the [width limit](../../lean/anisotropic/IsingCommon/RealPlaneLimit.lean#L26) give the [plane expansion](../../lean/anisotropic/IsingCommon/RealExpansion.lean) at every displacement. At low temperature the vacuum term is subtracted once.
2. The [isotropic specialization](../../lean/isotropic/IsingCommon/RealShortReduction.lean#L26) identifies the periodic and plus boundary values at equal couplings. The anisotropic proof obtains [box limits and the mixture of translation-invariant Gibbs states](../../lean/anisotropic/IsingCommon/StateClosure.lean#L64) for all positive directional couplings. The susceptibility theorems concern the two open phases.
3. The [finite-graph GHS inequality](../../lean/anisotropic/IsingCommon/RealFiniteGHS.lean#L69) controls the field response. With the field in energy units, susceptibility is β times the full sum of connected correlations. The derivative is two-sided at high temperature and a right derivative in the low-temperature plus phase.

The [theorem table](EXTERNAL_INPUTS.md) pairs each earlier hypothesis with its Lean proof. [PhysicalPorts.lean](../verification/readback/PhysicalPorts.lean) checks the original types. [AppliedPassages.lean](../verification/readback/AppliedPassages.lean) checks the applications of the earlier theorems to the supplied proofs.

## Isotropic susceptibility

The [site expansion and field response](../../lean/isotropic/IsingCommon/RealIsotropicClosed.lean#L10) identify the physical functions in the natural-boundary and differential-transcendence theorems. At the first resonance, [Proposition 6](../../lean/isotropic/IsingCommon/ExactShortComplete.lean#L17) gives the positive amplitude, the limits of lower derivatives, the odd logarithmic term and the even inverse-square-root term. The [odd-order estimate](../../lean/isotropic/IsingCommon/ExactUniform.lean#L41) extends to the physical side of the real boundary.

Appendix B has two distinct calculations. The proof of the [five-particle singularity](../../lean/isotropic/IsingCommon/ExactTwoSides.lean#L79), [radial expansion](../../lean/isotropic/IsingCommon/ExactRadial.lean#L83) and [rounding of the physical amplitude](../../lean/isotropic/IsingCommon/ExactRounding.lean#L55) uses the analytic susceptibility. The [numerical comparison](../verification/semantics/TableMeaning.lean#L12) takes 2,044 integers from OEIS A002906 as data and verifies the transformation, 42 averaging steps, interpolation and all twelve rounded components. The analytic theorem is independent of these data.

## Anisotropic susceptibility

The [physical theorem](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L75) combines the spin identification and field derivatives with all eight assertions of Theorem 2.1. These include joint nonextension, natural boundaries at each fixed positive coupling ratio, boundary derivatives, sharp asymptotics and differential transcendence. The [field and slice formulas](../../lean/anisotropic/IsingCommon/StateCurrent.lean#L53) distinguish the independent couplings from the one-dimensional temperature variable.

## Reading the sources

[Manuscript passages](PASSAGES.md) · [Mapped declarations](declarations.tsv) · [TeX line ranges](../verification/line-map.tsv) · [Build and replay](../../REPRODUCE.md) · [Verification results](../../TECHNICAL_VERIFICATION.md)

The [index](PASSAGES.md) covers the main theorem, two propositions and five lemmas in the isotropic paper. For the anisotropic paper it covers six theorems, five propositions, sixteen lemmas and four corollaries, including the results of Appendix A. The [proof of Corollary 11.1](../../lean/anisotropic/IsingCommon/UISDCEulerPhysical.lean#L33) applies differential transcendence along a fixed line to the radial derivation in two variables.

## Source attribution

The attribution table lists the modules reused from Dehao Lin’s earlier collection and their upstream revisions. Its code carries an MIT license and its documentation a separate license notice. The v1.1.0 standalone ZIPs include the license notices of the pinned dependencies. [Imported module attribution](upstream-source-attribution.tsv) · [Pinned upstream source](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/fd0fd6ebe8b82a00184735ad06c0db483923c244/lean) · [License notices](../../third-party/ising-bulk-natural-boundary/)
