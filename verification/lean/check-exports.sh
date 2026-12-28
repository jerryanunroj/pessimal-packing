#!/bin/sh
# Verify all exported public theorems of the small project. The proof
# that discharges the large finite hypothesis has its own kernel replay.
set -eu
cd "$(dirname "$0")"
py="${PYTHON:-python3}"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-2}"
bin="$(lean --print-prefix)/bin"
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/proof.ndjson" "$tmp/names.txt" && rmdir "$tmp"' EXIT
if [ "$#" = 0 ]; then
    lake build Pessimal
    PESSIMAL_TARGETS="$tmp/names.txt" lake env lean -DwarningAsError=true Audit.lean
    cmp targets.txt "$tmp/names.txt"
    proof="$tmp/proof.ndjson"
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
    "$py" - "$bin/leanexport" "$proof" <<'PY'
from pathlib import Path
import subprocess,sys
targets=Path('targets.txt').read_text().splitlines()
with open(sys.argv[2],'wb') as fp:
    subprocess.run([sys.argv[1],'Pessimal','--',*targets],stdout=fp,check=True)
PY
elif [ "$#" = 1 ] && [ "$1" = --bundled ]; then
    proof="$tmp/proof.ndjson"
    xz -dc exports/pessimal.ndjson.xz > "$proof"
elif [ "$#" = 2 ] && [ "$1" = --file ]; then
    proof="$2"
else
    echo 'Usage: sh check-exports.sh [--bundled | --file FILE]' >&2
    exit 2
fi
"$py" -B inspect_export.py "$proof"
if [ -n "${SAVE_EXPORT:-}" ]; then cp "$proof" "$SAVE_EXPORT"; fi
echo 'Checking with the Lean kernel'
"$bin/leanchecker" --from-export "$proof"
echo 'Checking with leanchecker-paranoid'
"$bin/leanchecker-paranoid" --from-export "$proof"
echo 'Checking with Nanoda'
"$bin/nanoda_bin" nanoda.json <"$proof"
echo 'Checking with lean4lean'
"$bin/lean4lean" --import "$proof"
echo 'Checking with con-leche'
"$bin/con-leche" --jobs="$LEAN_NUM_THREADS" --verified "$proof"
echo 'Checking with con-ron'
"$bin/con-ron" --jobs="$LEAN_NUM_THREADS" --verified "$proof"
echo 'PASS. All six checkers accepted the source-project export.'
