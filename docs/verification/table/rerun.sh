#!/bin/bash
# Run from a clean extraction with the unmodified OEIS input file as argument.
set -euo pipefail
src=$(realpath "$1")
cd "$(dirname "$0")"
test ! -e .lake
python3 generate.py "$src"
sha256sum -c SHA256SUMS --quiet
export LEAN_NUM_THREADS=1
ulimit -s 131072
lean --version
lake --version
lake build
lake env lean -j1 -s65536 -DwarningAsError=true TableReadback.lean
lake env leanchecker --fresh --verbose AppB
sha256sum -c SHA256SUMS --quiet

