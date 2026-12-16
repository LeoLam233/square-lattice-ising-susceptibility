# Lean verification

The two physical theorems use `propext`, `Classical.choice` and `Quot.sound`. Neither theorem has an external mathematical input as a parameter. The [manuscript index](docs/formalization/PASSAGES.md) links the two papers to their Lean statements.

## Proof dependencies

| Check | [Isotropic](lean/isotropic/IsingCommon/ExactShortComplete.lean#L51) | [Anisotropic](lean/anisotropic/IsingCommon/StateCurrent.lean#L75) |
| --- | ---: | ---: |
| Modules under `IsingCommon` | [530](docs/verification/isotropic-import-closure.json) | [835](docs/verification/anisotropic-import-closure.json) |
| Declarations checked by type and transitive axioms | [2,408](docs/verification/isotropic-declarations.tsv) | [3,196](docs/verification/anisotropic-declarations.tsv) |
| Declarations reachable from the main theorem | 76,641 | 84,164 |
| Of these, declarations in `IsingCommon` | 5,634 | 8,870 |
| Selected paths through proof terms | [20](docs/verification/isotropic-paths.txt) | [18](docs/verification/anisotropic-paths.txt) |

The two inventories share 1,557 names, giving 4,047 distinct declarations. Each dependency graph follows references in types, proof terms, definitions and inductive families. The [graph check](docs/verification/audit_graph.py) propagates axioms along these references and compares each result with Lean’s `#print axioms`. The selected paths trace the actual proof terms back to the finite spin system, the limiting arguments and the analytic estimates.

[PhysicalPorts.lean](docs/verification/readback/PhysicalPorts.lean) checks the terms supplied for twelve [real-temperature statements](docs/formalization/external-inputs.tsv). [AppliedPassages.lean](docs/verification/readback/AppliedPassages.lean) checks 26 applications in an empty local context. Both physical theorems retain the phase, coupling, resonance and other conditions in their statements.

## Build and kernel replay

The [Lean sources](https://github.com/LeoLam233/square-lattice-ising-susceptibility/tree/ebd35115162b43b4cb0a25badaca5ba8c06cec31/lean) were verified on December 16, 2026 with the official Linux x86_64 Lean 4.34.1 toolchain (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Only pinned dependency builds were reused. The proof modules were compiled separately in the standalone and joint projects.

The [current manuscripts](https://github.com/LeoLam233/square-lattice-ising-susceptibility/commit/7d777a5fbf9203fcf14dda9ba90de6dacf179120) retain the mathematical text checked in that run. The revised formalization paragraphs link to the verified declarations and the passage index.

| Project | Roots replayed with `lake env leanchecker --fresh --verbose` | Exit for each root |
| --- | --- | ---: |
| [Isotropic](lean/isotropic/) | `IsoManuscript` | 0 |
| [Anisotropic](lean/anisotropic/) | `BoundaryJetsManuscript` | 0 |
| [Joint](docs/verification/joint/) | `IsoManuscript`, `BoundaryJetsManuscript`, `PaperAudit` | 0 |
| [Examples](docs/verification/examples/) | `PaperThree`, `PaperEdges` | 0 |
| [Appendix B](docs/verification/semantics/TableMeaning.lean) | `AppB`, `TableMeaning` | 0 |

For each manuscript, the standalone and joint runs returned identical declaration readbacks and [dependency graph hashes](docs/verification/graphs.sha256). The [import-order check](docs/verification/compare_imports.py) compares the types, axioms and proof terms of twelve automatically generated declarations whose module labels vary with the import order.

The Appendix B table check verifies the arithmetic on the specified [OEIS A002906 data](https://oeis.org/A002906/b002906.txt). The [physical amplitude](lean/isotropic/IsingCommon/ExactRadial.lean#L83) and its [rounding bounds](lean/isotropic/IsingCommon/ExactRounding.lean#L55) are proved directly.

[Reproduction guide](REPRODUCE.md) · [Commands, exit codes and hashes](docs/verification/record.json) · [Toolchain hashes](docs/verification/TOOLCHAIN.sha256) · [Isotropic manifest](lean/isotropic/SHA256SUMS) · [Anisotropic manifest](lean/anisotropic/SHA256SUMS) · [Joint manifest](docs/verification/joint/SHA256SUMS)
