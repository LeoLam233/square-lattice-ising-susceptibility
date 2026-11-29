# Technical verification

The released manuscripts and Lean sources were verified locally on Linux x86_64 under WSL2 on November 29, 2026. The joint run started in a new project directory. Each standalone project built its own local modules and independently replayed its manuscript root. [Recorded commands, exit codes and log SHA-256 values](docs/verification/record.json)

## Toolchain and source identity

| Item | Revision or SHA-256 |
| --- | --- |
| Lean 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` |
| mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Official Linux x86_64 `bin/leanchecker` | `ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe` |
| Manifest for the 719 joint project files | `819572ae79169733893e2d330d1a42619be499d4e2a8c82f94363319607d3f0d` |

The standalone project files match their verified distributions byte for byte. Their Lake configurations select the corresponding standalone targets. Each shared source matches the joint project byte for byte. Independent clean pdfLaTeX rebuilds matched the distributed PDFs. [Isotropic manifest](lean/isotropic/SHA256SUMS) · [Anisotropic manifest](lean/anisotropic/SHA256SUMS) · [Joint manifest](docs/verification/joint/SHA256SUMS) · [Toolchain binary hashes](docs/verification/TOOLCHAIN.sha256)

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
| 10 | Actual proof-root imports | 0 |
| 11 | Actual source and reuse provenance | 0 |

## Independent builds

| Manuscript root | Local import modules | Graph nodes | Declaration roots | Checked named proof paths | Official replay exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| `IsoManuscript` | 279 | 69,069 | 572 | 536 | 0 |
| `BoundaryJetsManuscript` | 698 | 82,210 | 1,490 | 1,183 | 0 |

The standalone graphs and per-declaration and proof-path readbacks matched the joint results byte for byte. The graph SHA-256 values are `f27e17a24782d0dc5cfb16d749a516da0dddde0e64ca5628b29ae5f15468a992` for `IsoManuscript` and `dabe326a0d21f14cde1f17dfc4745cfef8a800847339d46a266fc2303f4a955c` for `BoundaryJetsManuscript`. Each graph's transitive foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The literature results appear as typed theorem premises. [Isotropic import closure](docs/verification/isotropic-import-closure.json) · [Anisotropic import closure](docs/verification/anisotropic-import-closure.json) · [Reproduction guide](REPRODUCE.md)
