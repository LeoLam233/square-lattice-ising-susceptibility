#!/bin/bash
set -euo pipefail
dest=$(realpath -m "$1")
cd "$(dirname "$0")/../.."
test ! -e "$dest"
mkdir -p "$dest"
for pr in lean/isotropic lean/anisotropic;do
  (cd "$pr";sha256sum -c SHA256SUMS --quiet)
done
cp -R lean/isotropic/IsingCommon "$dest/"
cp -R lean/anisotropic/IsingCommon/. "$dest/IsingCommon/"
cp -R lean/isotropic/LICENSES "$dest/"
cp lean/isotropic/{IsoManuscript.lean,PaperAuditSupport.lean,lake-manifest.json,lean-toolchain} "$dest/"
cp lean/anisotropic/BoundaryJetsManuscript.lean "$dest/"
cp docs/verification/joint/* "$dest/"
(cd "$dest";sha256sum -c SHA256SUMS --quiet;sha256sum SHA256SUMS)
