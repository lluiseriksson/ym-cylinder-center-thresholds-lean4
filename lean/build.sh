#!/usr/bin/env bash
# Clean build of the Block 3D-2 Lean development against a PREBUILT Mathlib v4.36.0.
# Nothing is downloaded: lean/.lake/packages must be (a symlink to) a built packages directory;
# if it is missing it is created from $MATHLIB_PACKAGES.
# Prints LEAN_OK on success and writes lean/AXIOMS.txt.
set -euo pipefail
cd "$(dirname "$0")"
MATHLIB_PACKAGES=${MATHLIB_PACKAGES:-/srv/work/pc-main/eriksson-prog-spine/spine-m3a-r10-cluster/SpineR9/.lake/packages}
mkdir -p .lake
if [ ! -e .lake/packages ]; then ln -s "$MATHLIB_PACKAGES" .lake/packages; fi
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean || { echo "prebuilt Mathlib not found"; exit 1; }
grep -q "v4.36.0" lean-toolchain
rm -rf .lake/build
OUT=$(mktemp)
lake build Wall3D2Spec AuditAxioms 2>&1 | tee "$OUT"
grep -q "Build completed successfully" "$OUT"
if grep -Ei "warning|error|sorry" "$OUT" | grep -v "0 sorry"; then echo "LEAN build log not clean"; exit 1; fi
grep -q "AUDIT OK" "$OUT"
grep "depends on axioms" "$OUT" | sed 's/^info: AuditAxioms.lean:[0-9]*:[0-9]*: //' > AXIOMS.txt
grep "AUDIT OK" "$OUT" | sed 's/^info: AuditAxioms.lean:[0-9]*:[0-9]*: //' >> AXIOMS.txt
if grep "depends on axioms" AXIOMS.txt | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]$"; then
  echo "non-standard axiom closure"; exit 1; fi
echo "LEAN_OK $(grep -c 'depends on axioms' AXIOMS.txt) headline theorems; $(lean --version | head -1)"
