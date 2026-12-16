#!/bin/bash
# Usage: bash verify_joint.sh path/to/assembled/joint log-directory [readback|replay|all]
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
mode=${3:-all}
cd "$project"
sha256sum -c SHA256SUMS --quiet
run() {
    result=$1
    shift
    if test -e "$result";then
       mv "$result" "$result.$(date -u +%Y%m%dT%H%M%SZ)"
    fi
    printf '%s\n' "$*" >"$result"
    date -u '+BEGIN %FT%TZ' >>"$result"
    if "$@" >>"$result" 2>&1;then
        date -u '+END %FT%TZ EXIT 0' >>"$result"
    else
        ec=$?
        date -u "+END %FT%TZ EXIT $ec" >>"$result"
        grep -m4 'error:' "$result" |cut -c1-180 || :
        return "$ec"
    fi
}
case "$mode" in
readback|all)
    run "$out/joint-rebuild.log" lake build IsoManuscript BoundaryJetsManuscript PaperAudit
    rb="$base/readback"
    for root in IsoManuscript BoundaryJetsManuscript;do
        run "$out/readback-$root.log" lake env lean -j1 -DwarningAsError=true "$rb/${root}Readback.lean"
    done
    run "$out/readback-PhysicalTargets.log" lake env lean -j1 -DwarningAsError=true "$rb/PhysicalTargets.lean"
    run "$out/readback-PhysicalPorts.log" lake env lean -j1 -DwarningAsError=true "$rb/PhysicalPorts.lean"
    run "$out/readback-AppliedPassages.log" lake env lean -j1 -DwarningAsError=true "$rb/AppliedPassages.lean"
    sha256sum ISO.graph.jsonl UISDC.graph.jsonl |tee "$out/graphs.sha256"
    run "$out/audit-ISO.log" python3 "$base/audit_graph.py" ISO ISO.graph.jsonl "$out/readback-IsoManuscript.log" "$out"
    run "$out/audit-UISDC.log" python3 "$base/audit_graph.py" UISDC UISDC.graph.jsonl "$out/readback-BoundaryJetsManuscript.log" "$out"
    ;;
replay) ;;
*) echo 'Invalid mode' >&2;exit 2;;
esac
if [ "$mode" != readback ];then
    for root in IsoManuscript BoundaryJetsManuscript PaperAudit;do
        run "$out/fresh-$root.log" lake env leanchecker --fresh --verbose "$root"
    done
fi
sha256sum -c SHA256SUMS --quiet
