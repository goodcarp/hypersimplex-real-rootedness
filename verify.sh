#!/bin/sh
# Usage: ./verify.sh [quick | signs [COUNT [SEED]] | certificates | arb | lean | all]
# REPRODUCE.md says what each level checks and what it does not.
set -eu
cd "$(dirname "$0")"
PY=${PYTHON:-python3}

sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

quick() {
  echo "== File hashes"
  sha -c SHA256SUMS.txt | awk '!/: OK$/ {print; bad=1} END {if (bad || NR == 0) exit 1; print NR " files match"}'
  echo "== Sample cases from integer lattice counts"
  for pair in "2 4" "2 9" "3 6" "3 7" "5 13" "12 40" "40 80"; do "$PY" -B check_grid.py $pair --quiet; done
  echo "== Constants of the complete proof"
  "$PY" -B paper/check_reading.py --archive .
  echo "== Stored sign tables (read, not recomputed)"
  "$PY" -B computation/check_rows.py
  echo "PASS quick"
}

need_rust() {
  command -v cargo >/dev/null 2>&1 || { echo "Rust is missing. See REPRODUCE.md." >&2; exit 2; }
}

signs() {
  need_rust
  echo "== Recomputing random pairs with the Rust program"
  "$PY" -B computation/sample_signs.py "${1:-100}" ${2:+--seed "$2"}
  echo "PASS signs"
}

certificates() {
  need_rust
  mkdir -p out
  cd computation
  for unit in join sparse density endpoint count-a count-b lowrank zones contour; do
    echo "== $unit"
    if [ "$unit" = join ]; then set -- --archive .; else set --; fi
    cargo run --quiet --offline --release --manifest-path "verifier/certs/$unit/Cargo.toml" -- all "$@" > "../out/$unit.txt"
    "$PY" -B compare_results.py "$unit" "../out/$unit.txt"
  done
  cd ..
  echo "PASS certificates"
}

arb() {
  "$PY" -c 'import flint' 2>/dev/null || { echo "python-flint is missing. See REPRODUCE.md." >&2; exit 2; }
  echo "== Replaying the 29 Arb records, byte for byte"
  "$PY" -E -B -O computation/arb/work/replay_driver6.py
  echo "PASS arb"
}

lean() {
  command -v lake >/dev/null 2>&1 || { echo "Lean is missing. See REPRODUCE.md." >&2; exit 2; }
  (cd lean && { [ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get; } && sh check-counting.sh)
  echo "PASS lean"
}

level=${1:-quick}
[ $# -eq 0 ] || shift
case "$level" in
  quick) quick ;;
  signs) signs "$@" ;;
  certificates) certificates ;;
  arb) arb ;;
  lean) lean ;;
  all) quick; signs 100; certificates; arb; lean ;;
  *) sed -n '2,3p' verify.sh; exit 2 ;;
esac
