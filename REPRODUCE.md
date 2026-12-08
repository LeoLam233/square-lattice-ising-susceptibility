# Reproduction guide

The two projects are independent and use the same pinned dependencies. Start with a fresh checkout or ZIP extraction on a Linux filesystem, with Git, standard build tools and the official Lean 4.34.1 toolchain. Elan can select that toolchain from each project's `lean-toolchain` file. To use the official Linux x86_64 distribution directly, put its `bin` directory first on `PATH`. [Official Lean release](https://github.com/leanprover/lean4/releases/tag/v4.34.1)

## Verify and build from the repository

Run these commands from the repository root. `lake exe cache get` retrieves the dependency build products for the pinned mathlib checkout. Omit that command for a build from source. Lake uses the Git revisions in `lake-manifest.json`.

```sh
(
  set -eu
  cd lean/isotropic
  sha256sum -c SHA256SUMS
  lean --version
  lake --version
  lake exe cache get
  lake build
  lake env leanchecker --fresh --verbose IsoManuscript
)
```

```sh
(
  set -eu
  cd lean/anisotropic
  sha256sum -c SHA256SUMS
  lean --version
  lake --version
  lake exe cache get
  lake build
  lake env leanchecker --fresh --verbose BoundaryJetsManuscript
)
```

The recorded run on WSL2 used three Lean threads and replayed one root at a time. The run used an ext4 working directory. See the [verification record](TECHNICAL_VERIFICATION.md) for the toolchain, build results and replay hashes.

## Use either standalone ZIP

Download either Lean ZIP and the release's `SHA256SUMS` into the same directory. Check the selected archive with `grep '  isotropic-lean.zip$' SHA256SUMS | sha256sum -c -` for the isotropic ZIP, or use `anisotropic-boundary-jets-lean.zip` in the pattern for the anisotropic ZIP. Extract into its own directory and run `sha256sum -c SHA256SUMS` inside that directory. The same build and replay commands apply from its `project/` directory. [Release downloads](https://github.com/LeoLam233/square-lattice-ising-susceptibility/releases/tag/v1.1.0)

Each ZIP includes source packs for all nine locked dependencies. With the pinned compiler already installed, use the following to restore the source checkouts and build from those copies. Use `BoundaryJetsManuscript` as the root for the anisotropic ZIP.

```sh
set -eu
sha256sum -c SHA256SUMS
python3 tools/restore-dependencies.py
cd project
lake build
lake env leanchecker --fresh --verbose IsoManuscript
```

## Reproduce the joint kernel replay and declaration readbacks

From the repository root, assemble the shared sources, two manuscript roots and joint verification inputs in a fresh directory. The joint manifest checks every assembled project file. The two portable readback programs write their dependency graphs to the current directory.

```sh
(
  set -eu
  repo="$PWD"
  joint="$(mktemp -d)"
  cp -R "$repo"/lean/isotropic/IsingCommon "$joint/"
  cp -R "$repo"/lean/anisotropic/IsingCommon/. "$joint/IsingCommon/"
  cp -R "$repo"/lean/isotropic/LICENSES "$joint/"
  cp "$repo"/lean/isotropic/{IsoManuscript.lean,PaperAuditSupport.lean,lake-manifest.json,lean-toolchain} "$joint/"
  cp "$repo"/lean/anisotropic/BoundaryJetsManuscript.lean "$joint/"
  cp "$repo"/docs/verification/joint/* "$joint/"
  cd "$joint"
  sha256sum -c SHA256SUMS
  lake exe cache get
  lake build
  lake build IsoManuscript BoundaryJetsManuscript PaperAudit
  lake env lean -DwarningAsError=true "$repo/docs/verification/readback/IsoManuscriptReadback.lean"
  lake env lean -DwarningAsError=true "$repo/docs/verification/readback/BoundaryJetsManuscriptReadback.lean"
  lake env leanchecker --fresh --verbose IsoManuscript
  lake env leanchecker --fresh --verbose BoundaryJetsManuscript
  lake env leanchecker --fresh --verbose PaperAudit
  sha256sum ISO.graph.jsonl UISDC.graph.jsonl
)
```

Use Bash for the joint block. The two recorded graph digests, the import closures and the source-attribution table are linked from the [technical verification record](TECHNICAL_VERIFICATION.md).

## Rebuild the PDFs

From the repository root, use pdfLaTeX from TeX Live 2026. Run the isotropic command twice and the anisotropic command three times to stabilize cross-references and the table of contents.

```sh
export SOURCE_DATE_EPOCH=1795910400 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -recorder isotropic-susceptibility.tex
done
export SOURCE_DATE_EPOCH=1796083200
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -recorder anisotropic-susceptibility-boundary-jets.tex
done
```

Build the [mixed differential-algebraic independence paper](mixed-ising-susceptibility/) from its own directory. Its references are included in the TeX source.

```sh
(
  set -eu
  cd mixed-ising-susceptibility
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -file-line-error mixed_ising_susceptibility.tex
  done
)
```
