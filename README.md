# Square-lattice Ising susceptibility

Three papers on the full zero-field susceptibility of the square-lattice Ising model in the high- and low-temperature phases. The isotropic and anisotropic boundary papers have independent Lean 4 formalizations.

| Paper | Current manuscript | Lean 4 project | Archived preprint (v1.0.0) |
| --- | --- | --- | --- |
| Natural boundary and differential transcendence of the isotropic square-lattice Ising susceptibility | [PDF, 14 pages](isotropic-susceptibility.pdf) · [TeX](isotropic-susceptibility.tex) | [Project](lean/isotropic/) · [Root](lean/isotropic/IsoManuscript.lean) · [Main theorem](lean/isotropic/IsingCommon/ExactShortComplete.lean#L51) | [10.5281/zenodo.24684773](https://doi.org/10.5281/zenodo.24684773) |
| Boundary jets of the anisotropic square-lattice Ising susceptibility | [PDF, 49 pages](anisotropic-susceptibility-boundary-jets.pdf) · [TeX](anisotropic-susceptibility-boundary-jets.tex) | [Project](lean/anisotropic/) · [Root](lean/anisotropic/BoundaryJetsManuscript.lean) · [Main theorem](lean/anisotropic/IsingCommon/StateCurrent.lean#L75) | [10.5281/zenodo.24684820](https://doi.org/10.5281/zenodo.24684820) |
| Mixed Differential-Algebraic Independence of the Full Square-Lattice Ising Susceptibility | [PDF, 9 pages](mixed-ising-susceptibility/mixed_ising_susceptibility.pdf) · [TeX](mixed-ising-susceptibility/mixed_ising_susceptibility.tex) · [Notes](mixed-ising-susceptibility/) | | |

## Results

**Isotropic susceptibility.** In both phases, the unit circle in $s=\sinh(2\beta J)$ is a natural boundary for the reduced susceptibility and its physical branches. Both are differentially transcendental over $\mathbb C(s)$. The proof bounds the infinite particle tail and shows that the first resonant singularity survives in the full sum.

**Anisotropic susceptibility.** The paper identifies the two domains of holomorphy in the independent complex couplings and proves that the susceptibility cannot be continued through any finite boundary point. For every fixed finite positive coupling ratio, both the physical and reduced susceptibilities have a natural boundary and are differentially transcendental. At selected isotropic resonances, sharp radial asymptotics give Hölder regularity of exponent $1/2$ of the last continuous derivative at low temperature and log-Lipschitz regularity at high temperature. The paper also gives an exact Taylor coefficient growth indicator at selected negative noncollinear high-temperature edges.

**Mixed derivatives.** In each phase, all mixed derivatives of the reduced susceptibility, including the function itself, are algebraically independent over $\mathbb C(K_h,K_v)$. The proof identifies the first coefficient of the normalized particle series with a pole at each primitive root of unity of odd prime order.

## Formalization and reproduction

Both formalizations start from finite Ising spin systems. They prove the form-factor expansion, the required Gibbs-state identities and the finite-graph GHS inequality. The two main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The isotropic proof includes the leading singular term in Proposition 6 and the five-particle calculation in Appendix B. The anisotropic proof includes all eight assertions of Theorem 2.1 and the magnetic response in both phases. The formalization notes in the PDFs refer to the earlier [v1.1.0 release](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/tag/v1.1.0).

[Proof overview](docs/formalization/) · [Manuscript passages and Lean declarations](docs/formalization/PASSAGES.md) · [Build and replay](REPRODUCE.md) · [Verification results](TECHNICAL_VERIFICATION.md)

## Authorship and citation

**Dehao Lin**, School of Physics, Sun Yat-sen University. [ORCID 0009-0001-4551-8490](https://orcid.org/0009-0001-4551-8490)

Dehao Lin directed the research and set the scope of the papers. OpenAI Codex contributed to developing and simplifying the arguments, drafting and revising the manuscripts, checking formulas and references, and preparing the sources and PDFs.

[Citation metadata](CITATION.cff) · [Paper citations and archive metadata](docs/CITATION.md) · [Source attribution](docs/formalization/README.md#source-attribution)

## Earlier and related work

- The [manuscript archive](archive/before-2026-11-24/) contains the versions preceding the November 24, 2026 revision. The preceding 42-page boundary-jets paper and its formalization are in [release v1.0.0](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/tag/v1.0.0).
- Section 8 of the 34-page reconstruction introduces the coefficient-pole argument developed in the mixed derivatives paper. [PDF](alternative-proof/ising-susceptibility-reconstructed.pdf) · [TeX](alternative-proof/ising-susceptibility-reconstructed.tex)
- The [earlier collection](https://github.com/LeoLam233/ising-bulk-natural-boundary) gives two proofs in each of four settings covering the two isotropic phases, fixed anisotropy and independent complex couplings.
