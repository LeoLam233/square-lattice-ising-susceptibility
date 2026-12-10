# Square-lattice Ising susceptibility

Three papers on the full zero-field susceptibility of the square-lattice Ising model in the high- and low-temperature phases. The isotropic and anisotropic boundary papers have independent Lean 4 formalizations.

| Paper | Current manuscript | Lean project (v1.1.0) | Archived preprint (v1.0.0) |
| --- | --- | --- | --- |
| Natural boundary and differential transcendence of the isotropic square-lattice Ising susceptibility | [PDF, 13 pages](isotropic-susceptibility.pdf) · [TeX](isotropic-susceptibility.tex) | [Project](lean/isotropic/) · [Root](lean/isotropic/IsoManuscript.lean) · [Physical theorem](lean/isotropic/IsingCommon/ManuscriptIsotropicResponse.lean#L176) | [10.5281/zenodo.24684773](https://doi.org/10.5281/zenodo.24684773) |
| Boundary jets of the anisotropic square-lattice Ising susceptibility | [PDF, 44 pages](anisotropic-susceptibility-boundary-jets.pdf) · [TeX](anisotropic-susceptibility-boundary-jets.tex) | [Project](lean/anisotropic/) · [Root](lean/anisotropic/BoundaryJetsManuscript.lean) · [Physical theorem](lean/anisotropic/IsingCommon/ManuscriptPlaneIdentification.lean#L148) | [10.5281/zenodo.24684820](https://doi.org/10.5281/zenodo.24684820) |
| Mixed Differential-Algebraic Independence of the Full Square-Lattice Ising Susceptibility | [PDF, 6 pages](mixed-ising-susceptibility/mixed_ising_susceptibility.pdf) · [TeX](mixed-ising-susceptibility/mixed_ising_susceptibility.tex) · [Paper and supporting documents](mixed-ising-susceptibility/) | | |

## Results

The isotropic paper proves that the unit circle in `s = sinh(2βJ)` is a natural boundary for the complete reduced susceptibility in both phases and for its physical counterparts with the appropriate branch of the temperature factor. The physical and reduced germs are differentially transcendental over the rational functions in `s`. The proof controls the infinite tail and shows that the first resonant singularity persists in the full sum.

The anisotropic paper identifies the two physical holomorphy domains in the independent complex couplings. On each domain the complete susceptibility is single-valued and jointly holomorphic, with no continuation through a finite boundary point. Every fixed finite positive coupling ratio, including irrational ratios, gives a natural boundary and differential transcendence for both physical and reduced susceptibilities in both phases. The paper gives sharp radial asymptotics at selected isotropic resonances, with a Hölder-`1/2` last continuous derivative in the low-temperature phase and a log-Lipschitz one in the high-temperature phase. The regular boundary estimates start at two particles in the low-temperature phase and at three after the one-particle term in the high-temperature phase. It gives an exact Taylor-coefficient growth indicator at selected negative noncollinear high-temperature edges.

The mixed differential-algebraic independence paper proves algebraic independence of all mixed coupling derivatives over the rational function field of the two couplings, separately for the full high-temperature susceptibility and the full low-temperature connected susceptibility. Its general formal-series criterion constrains the accumulation points of coefficient poles under any algebraic partial differential equation. For Ising, the first particle sector that can contribute a pole at a given odd-prime-order root of unity contributes a nonzero residue to a coefficient of the full sum. Local convergence and a finite-jet transcendence-degree bound connect this obstruction to the physical couplings.

## Formalization and reproduction

Each Lean project contains its own local import closure, Lake build targets and dependency lock. The formal entry points take applicable classical real-variable theorems as explicit premises and prove the bridges to the physical susceptibilities. The anisotropic theorem supplies all eight assertions of its main theorem, with the physical field derivative proved separately. [Formal coverage](docs/formalization/README.md) · [External theorem register](docs/formalization/EXTERNAL_INPUTS.md)

Both projects use Lean 4.34.1. The WSL2 verification recorded for the December 1, 2026 release includes the 11-step joint cold run, three official `leanchecker --fresh --verbose` replays, and separate cold builds and official replays of the two manuscript roots. [Reproduction commands](REPRODUCE.md) · [Technical verification](TECHNICAL_VERIFICATION.md)

## Authorship and citation

**Dehao Lin**, School of Physics, Sun Yat-sen University. [ORCID 0009-0001-4551-8490](https://orcid.org/0009-0001-4551-8490)

Dehao Lin directed the research and set the scope of the papers. OpenAI Codex contributed to developing and simplifying the arguments, drafting and revising the manuscripts, checking formulas and references, and preparing the sources and PDFs.

Cite the individual manuscripts for their mathematical results and the tagged version for the Lean artifacts. [Citation metadata](CITATION.cff) · [Paper citations and archive metadata](docs/CITATION.md) · [Source attribution](docs/formalization/README.md#source-attribution)

## Earlier and related work

- [Release v1.1.0](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/tag/v1.1.0) provides the tagged manuscript and Lean artifacts.
- Earlier PDFs and TeX from before the November 24, 2026 revision are in the [manuscript archive](archive/before-2026-11-24/). The preceding 42-page boundary-jets paper and its formalization are in [release v1.0.0](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/tag/v1.0.0).
- The 34-page reconstructed proof is available in [PDF](alternative-proof/ising-susceptibility-reconstructed.pdf) and [TeX](alternative-proof/ising-susceptibility-reconstructed.tex). Section 8 is the source of the coefficient-pole argument developed in the [standalone paper](mixed-ising-susceptibility/).
- An earlier eight-paper collection gives two proofs in each of four settings covering the two isotropic phases, fixed anisotropy and independent complex couplings. [Earlier collection](https://github.com/LeoLam233/ising-bulk-natural-boundary)
