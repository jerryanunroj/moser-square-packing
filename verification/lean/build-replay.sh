#!/bin/sh
# Build the native checker without Lake or Mathlib. Run from the lean directory.
# Always rebuild all four modules from the supplied sources into a private tree.
set -eu
out="$PWD/replay-build"
mkdir -p "$out/Moser"
export LEAN_PATH="$out"
for mod in Moser/Kernel Moser/Stream Moser/Packets Parallel
do
    lean -DautoImplicit=false -j4 -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
    leanc -O3 -DNDEBUG -c "$out/$mod.c" -o "$out/$mod.o"
done
leanc -O3 -DNDEBUG "$out/Moser/Kernel.o" "$out/Moser/Stream.o" \
    "$out/Moser/Packets.o" "$out/Parallel.o" -o "$out/Parallel"
