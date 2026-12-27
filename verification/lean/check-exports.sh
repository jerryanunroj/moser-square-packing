#!/bin/sh
# Run from lean/. By default, export a freshly built development.
# With --bundled, check the bundled declarations with just the pinned toolchain.
set -eu
d=$(mktemp -d)
trap 'rm -f "$d/proof.ndjson" && rmdir "$d"' EXIT
export LEAN_ABORT_ON_PANIC=1
bin="$(lean --print-prefix)/bin"
if [ "$#" -eq 0 ]; then
    echo "Exporting the built Moser development"
    lake env leanexport Moser -- \
      Moser.Verify.accepted_verified Moser.family_constant Moser.packing_constant Moser.pack_family Moser.finite_duo Moser.finite_guillotine \
      Moser.lower Moser.family_lower Moser.packing_stability Moser.unique_extremizer \
      Moser.four_bound Moser.quantitative_deficit Moser.local_exact Moser.exact_near_top \
      Moser.ray_minimum Moser.four_projection Moser.projection_equality Moser.profile_example \
      Moser.projection_bound Moser.sharp_profile Moser.profile_maximizers \
      Moser.two_widths Moser.rounded_area \
      Moser.grouped_guillotine \
      Moser.both_shapes Moser.optimal_dimensions Moser.exceeds_threshold Moser.equality_iff >"$d/proof.ndjson"
elif [ "$#" -eq 1 ] && [ "$1" = "--bundled" ]; then
    echo "Reading the bundled export"
    xz -dc exports/moser.ndjson.xz >"$d/proof.ndjson"
else
    echo "Usage: sh check-exports.sh [--bundled]" >&2
    exit 2
fi
if [ -n "${SAVE_EXPORT:-}" ]; then cp "$d/proof.ndjson" "$SAVE_EXPORT"; fi
if command -v shasum >/dev/null 2>&1; then
    printf 'Uncompressed SHA-256 '
    shasum -a 256 "$d/proof.ndjson" | cut -d ' ' -f 1
elif command -v sha256sum >/dev/null 2>&1; then
    printf 'Uncompressed SHA-256 '
    sha256sum "$d/proof.ndjson" | cut -d ' ' -f 1
fi
echo "Checking the export with Nanoda"
"$bin"/nanoda_bin nanoda.json <"$d/proof.ndjson"
echo "Checking the export with the Lean kernel"
"$bin"/leanchecker --from-export "$d/proof.ndjson"
echo "Checking the export with leanchecker-paranoid"
"$bin"/leanchecker-paranoid --from-export "$d/proof.ndjson"
echo "Checking the export with lean4lean"
"$bin"/lean4lean --import "$d/proof.ndjson"
echo "Checking the export with con-leche"
"$bin"/con-leche "$d/proof.ndjson"
echo "Checking the export with con-ron"
"$bin"/con-ron "$d/proof.ndjson"
echo "All six checks passed."
