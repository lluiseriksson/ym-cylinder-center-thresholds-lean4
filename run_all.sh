#!/usr/bin/env bash
# Block 3D-2 (global center-stabilization thresholds): run all five verification layers.
# Prints RUN_ALL_PASS.  Layer (d) needs Lean 4.36.0 and a PREBUILT Mathlib v4.36.0
# (lean/.lake/packages or $MATHLIB_PACKAGES); nothing is downloaded.  Set SKIP_LEAN=1 to skip
# the Lean build (the committed lean/AXIOMS.txt is then only checked for consistency by pytest).
set -euo pipefail
cd "$(dirname "$0")"
PY=${PY:-python3}
LOG=$(mktemp -d)
echo "== (a) zero-float exact verification"
( cd verify && $PY -u verify_zero_float.py ) | tee "$LOG/a.log"
grep -Eq "^([0-9]+) / \1 checks PASS" "$LOG/a.log"
if grep -q "^FAIL" "$LOG/a.log"; then exit 1; fi
test "$(grep -c '^PASS' "$LOG/a.log")" -ge 111
grep -q "^PASS AST audit" "$LOG/a.log"
echo "== (b) 50-digit mpmath numerics"
( cd verify && $PY -u numerics_mp50.py ) | tee "$LOG/b.log"
grep -q "^N7 analytic route" "$LOG/b.log"
echo "== (d) Lean 4.36.0 + Mathlib (run before pytest: the tests read lean/AXIOMS.txt)"
if [ "${SKIP_LEAN:-0}" = "1" ]; then
  echo "SKIPPED (SKIP_LEAN=1)"
else
  lean/build.sh | tee "$LOG/d.log"
  grep -q "^LEAN_OK" "$LOG/d.log"
fi
echo "== (e) paper"
( cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex > /dev/null )
if grep -E "Warning|Overfull|Underfull" paper/main.log; then echo "LaTeX warnings"; exit 1; fi
if grep -nP "\x{2014}|\x{2013}" paper/main.tex; then echo "unicode dash in prose"; exit 1; fi
if grep -n -- "--" paper/main.tex; then echo "TeX dash in prose"; exit 1; fi
echo "paper OK: $(pdfinfo paper/main.pdf | awk '/Pages/{print $2}') pages, 0 warnings, 0 dashes"
echo "== (c) pytest -W error"
( cd verify && $PY -m pytest -W error -q -p no:cacheprovider test_verify.py ) | tee "$LOG/c.log"
grep -Eq "^[0-9]+ passed" "$LOG/c.log"
if grep -Eq "failed|error" "$LOG/c.log"; then exit 1; fi
echo "RUN_ALL_PASS"
