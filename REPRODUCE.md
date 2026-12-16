# Reproducing the Lean proofs

Use Linux, Bash, Git, Python 3 and the official [Lean 4.34.1 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.34.1). Both projects pin mathlib and its dependencies in `lake-manifest.json`. Run the following blocks from the repository root. The optional `lake exe cache get` step downloads compiled dependencies.

## Standalone projects

```bash
(
  set -e
  cd lean/isotropic
  sha256sum -c SHA256SUMS --quiet
  lake exe cache get
  lake build
  lake env leanchecker --fresh --verbose IsoManuscript
)
```

```bash
(
  set -e
  cd lean/anisotropic
  sha256sum -c SHA256SUMS --quiet
  lake exe cache get
  lake build
  lake env leanchecker --fresh --verbose BoundaryJetsManuscript
)
```

## Joint check

For a single build of the shared modules, use the [assembly script](docs/verification/assemble.sh). It verifies both source manifests and the manifest of the combined project. The [verification script](docs/verification/verify_joint.sh) builds the two manuscript roots and `PaperAudit`, reads the declarations and their axioms, checks the applications of the real-temperature results and replays all three roots with `lake env leanchecker --fresh --verbose`.

```bash
(
  set -e
  v="$PWD/docs/verification"
  work=$(mktemp -d)
  echo "Project and logs in $work"
  bash "$v/assemble.sh" "$work/joint"
  (cd "$work/joint" && lake exe cache get)
  bash "$v/verify_joint.sh" "$work/joint" "$work/logs" all
  (cd "$work/joint" && sha256sum -c "$v/graphs.sha256")
)
```

The graphs are written to `joint/`. The logs include the printed statements, proof paths and transitive axiom sets. [PhysicalPorts.lean](docs/verification/readback/PhysicalPorts.lean) checks the twelve statements in the [theorem table](docs/formalization/external-inputs.tsv). [AppliedPassages.lean](docs/verification/readback/AppliedPassages.lean) checks 26 applications of earlier theorems.

## Examples and numerical comparison

After both standalone builds, compare the generated Lean declarations under the two import orders and check the three-particle example and the regular-edge calculations.

```bash
python3 docs/verification/compare_imports.py
bash docs/verification/supplements.sh
```

To include the numerical table in Appendix B, pass the original [OEIS A002906 b-file](https://oeis.org/A002906/b002906.txt) to the same script. The input SHA-256 is `0817490117b9241730e1bb2ff33583c41a3d6402980d5dad3428759c2ff3fc0b`. The [generator](docs/verification/table/generate.py) checks the input bytes and writes the integer calculations in a temporary project. The script verifies the generated source hashes, runs an exact Python cross-check and replays the `AppB` and `TableMeaning` proofs.

```bash
bash docs/verification/supplements.sh /path/to/b002906.txt
```

[Verification record](TECHNICAL_VERIFICATION.md) · [Manuscript passages](docs/formalization/PASSAGES.md)
