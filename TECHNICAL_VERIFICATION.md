# Technical verification

The Lean projects in [v1.1.0](https://github.com/LeoLam233/square-lattice-ising-susceptibility/tree/v1.1.0) were checked on December 1, 2026, on Linux x86_64 under WSL2. The checks included a clean joint build and separate builds and kernel replays of both Lean projects. [Recorded commands, exit codes and log SHA-256 values](docs/verification/record.json)

## Toolchain and source identity

| Item | Revision or SHA-256 |
| --- | --- |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Official Linux x86_64 `bin/leanchecker` | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| Manifest for the 719 joint project files | `0dbf52e23426d0352b363f00be4cce434c187cfe1f38f4cb12f7ced26df5907e` |

[Isotropic manifest](lean/isotropic/SHA256SUMS) · [Anisotropic manifest](lean/anisotropic/SHA256SUMS) · [Joint manifest](docs/verification/joint/SHA256SUMS) · [Toolchain binary hashes](docs/verification/TOOLCHAIN.sha256)

## Joint verification

| Step | Recorded check | Exit |
| --- | --- | --- |
| 1 | `lean --version` | 0 |
| 2 | `lake --version` | 0 |
| 3 | Cold `lake build` | 0 |
| 4 | `lake build IsoManuscript BoundaryJetsManuscript PaperAudit` | 0 |
| 5 | Isotropic declarations and dependency readback with warnings treated as errors | 0 |
| 6 | Anisotropic declarations and dependency readback with warnings treated as errors | 0 |
| 7 | `lake env leanchecker --fresh --verbose IsoManuscript` | 0 |
| 8 | `lake env leanchecker --fresh --verbose BoundaryJetsManuscript` | 0 |
| 9 | `lake env leanchecker --fresh --verbose PaperAudit` | 0 |
| 10 | Proof-root imports | 0 |
| 11 | Source provenance and reused modules | 0 |

## Independent builds

| Manuscript root | Local import modules | Graph nodes | Declaration roots | Checked named proof paths | Official replay exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| `IsoManuscript` | 279 | 69,069 | 572 | 536 | 0 |
| `BoundaryJetsManuscript` | 698 | 82,215 | 1,493 | 1,194 | 0 |

The standalone and joint builds produced identical dependency graphs, declaration readbacks and proof paths for each manuscript. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The [external mathematical results](docs/formalization/EXTERNAL_INPUTS.md) appear as theorem hypotheses.

| Dependency graph | SHA-256 |
| --- | --- |
| `ISO.graph.jsonl` | `f27e17a24782d0dc5cfb16d749a516da0dddde0e64ca5628b29ae5f15468a992` |
| `UISDC.graph.jsonl` | `8312c34241e18a865b72a3ebb058df79d32b66fb200eb3a4e57dea2cb3de5a32` |

[Isotropic import closure](docs/verification/isotropic-import-closure.json) · [Anisotropic import closure](docs/verification/anisotropic-import-closure.json) · [Reproduction guide](REPRODUCE.md)

The release evidence includes the official replay logs, transitive axioms, both dependency graphs, named proof paths and literal type and value expressions. [Download verification evidence](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/download/v1.1.0/verification-evidence.zip)
