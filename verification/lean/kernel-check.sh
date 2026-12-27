#!/usr/bin/env bash
# Regenerate proof terms and check them in the Lean kernel. Run from lean/.
set -euo pipefail
workers=${1:-4}
py="${PYTHON:-python3}"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$workers}"
src="$PWD"
test -f Moser.lean
if [ -n "${RAW_PROOF:-}" ]; then
    test -s "$RAW_PROOF"
    RAW_PROOF="$("$py" -c 'import os,sys;print(os.path.abspath(sys.argv[1]))' "$RAW_PROOF")"
else
    test -x ../expand || make -C .. cpp
fi
lake build Moser
path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$("$py" -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep)))' "$path")"
dest="$(mktemp -d "$src/kernel/proof.XXXXXXXX")"
echo "Working in $dest"
cd "$dest"
export LEAN_PATH="$PWD:$LEAN_PATH"
cp "$src/kernel/Emit.lean" "$src/kernel/Complete.lean" "$src/kernel/check-full.sh" "$src/kernel/nanoda.json" .
printf 'export LEAN_PATH=%q\nexport LEAN_ABORT_ON_PANIC=1\n' "$LEAN_PATH" >paths.sh
if [ -n "${RAW_PROOF:-}" ]; then
    case "$RAW_PROOF" in
        *.xz) xz -dc "$RAW_PROOF" >data.bin ;;
        *) cp "$RAW_PROOF" data.bin ;;
    esac
else
    xz -dc "$src/../layout.mos.xz" | "$src/../expand" >data.bin
fi
lean -j1 -s262144 -o Emit.olean Emit.lean
"$py" "$src/kernel/blocks.py" "$src/.." 1344 56
"$py" "$src/kernel/build.py" "$workers"
lean -s262144 -j2 -o Complete.olean Complete.lean
echo "Proof built. Checked declarations in $dest."
echo 'To run a separate replay of the generated modules, enter the path above and run bash replay.sh.'
echo 'source ./paths.sh' >replay.sh
echo 'leanchecker --verbose Blocks Forest Complete' >>replay.sh
echo 'For stand-alone checking of the complete export, run bash check-full.sh inside that same directory.'
