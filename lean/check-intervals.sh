#!/bin/sh
# Run from a checkout of this Lean project. The core keeps its original Lake target.
set -eu
cd "$(dirname "$0")"

lake build Hypersimplex
lake env lean -j 3 -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.unicode.fun=true \
  -o .lake/build/lib/lean/HypersimplexIntervals.olean HypersimplexIntervals.lean

if ! report=$(lake env lean -j 3 -DrelaxedAutoImplicit=false -DwarningAsError=true IntervalChecks.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
printf '%s\n' "$report"
for decl in capstone_intervals one_zero_per_interval rankOne_unimodular; do
  expected="'Hypersimplex.Capstone.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! printf '%s\n' "$report" | grep -Fxq "$expected"; then
    printf 'Unexpected or missing axiom report for %s\n' "$decl" >&2
    exit 1
  fi
done

LEAN_NUM_THREADS=1 lake env leanchecker -v HypersimplexIntervals
printf '%s\n' 'Interval theorem, examples, axiom checks and kernel replay passed.'
