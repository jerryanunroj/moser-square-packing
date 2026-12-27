#!/usr/bin/env bash
# Run here, inside the generated proof directory.
set -euo pipefail
source ./paths.sh
bin="$(lean --print-prefix)/bin"
if [ ! -s full.ndjson ]; then
  "$bin/leanexport" Complete -- \
    Moser.Certified.family_constant Moser.Certified.packing_constant \
    Moser.Certified.pack_family Moser.Certified.finite_duo \
    Moser.Certified.packing_stability Moser.Certified.equality_iff \
    Moser.Certified.sharp_profile Moser.Certified.profile_maximizers \
    Moser.Certified.finite_coverage >full.ndjson.tmp
  mv full.ndjson.tmp full.ndjson
fi
jobs=${2:-4}
case "${1:-con-ron}" in
    export) ls -lh full.ndjson ;;
    con-ron|con-leche) "$bin/${1:-con-ron}" --verified --jobs="$jobs" --progress=60s full.ndjson ;;
    nanoda) "$bin/nanoda_bin" nanoda.json <full.ndjson ;;
    *) echo "Usage: bash check-full.sh [export|con-ron|con-leche|nanoda] [jobs]" >&2;exit 2 ;;
esac
