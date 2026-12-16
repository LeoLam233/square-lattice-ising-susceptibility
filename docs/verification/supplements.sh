#!/bin/bash
# Run after the two standalone builds. The optional argument is the OEIS b-file.
set -euo pipefail
v=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$v/../.." && pwd)
check_example() (
    project="$1"
    root="$2"
    reader="$3"
    cd "$repo/lean/$project"
    sha256sum -c SHA256SUMS --quiet
    lake env lean -j1 -DwarningAsError=true -R "$v/examples" -o ".lake/build/lib/lean/$root.olean" "$v/examples/$root.lean"
    lake env lean -j1 -DwarningAsError=true "$v/examples/$reader.lean"
    lake env leanchecker --fresh --verbose "$root"
)
check_example isotropic PaperThree ThreeReadback
check_example anisotropic PaperEdges EdgesReadback
if [ "$#" -eq 0 ]; then exit 0; fi
t=$(mktemp -d)
echo "Table project in $t"
cp -R "$v/table/." "$t/"
bash "$t/rerun.sh" "$1"
python3 "$t/recheck_five.py" "$1"

s="$v/semantics"
dst="$t/.lake/build/lib/lean"
test -e "$dst/AppB.olean"
(cd "$t";sha256sum -c SHA256SUMS --quiet)
(cd "$s";sha256sum -c SHA256SUMS --quiet)
cd "$repo/lean/isotropic"
sha256sum -c SHA256SUMS --quiet
ulimit -s 131072
export LEAN_NUM_THREADS=1
export LEAN_PATH="$dst"
for m in TableCoefficients TableRounding TableWindows TableValues TableAverages TableIntercepts TableLine TableMeaning;do
    echo "Checking $m"
    lake env lean -j1 -s65536 -DwarningAsError=true -R "$s" -o "$dst/$m.olean" "$s/$m.lean"
done
lake env lean -j1 -s65536 -DwarningAsError=true "$s/MeaningReadback.lean"
lake env leanchecker --fresh --verbose TableMeaning
(cd "$s";sha256sum -c SHA256SUMS --quiet)
(cd "$t";sha256sum -c SHA256SUMS --quiet)
sha256sum -c SHA256SUMS --quiet
