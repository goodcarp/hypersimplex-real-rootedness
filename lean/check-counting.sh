#!/bin/sh
# Build and replay both extensions in dependency order.
set -eu
cd "$(dirname "$0")"
sh check-intervals.sh

printf '%s\n' 'Compiling the elementary counting proof...'
lake env lean -j1 -M 6000 -DrelaxedAutoImplicit=false -DwarningAsError=true -Dpp.unicode.fun=true \
  -o .lake/build/lib/lean/HypersimplexCounting.olean HypersimplexCounting.lean

if ! report=$(lake env lean -j1 -DrelaxedAutoImplicit=false -DwarningAsError=true CountingChecks.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
printf '%s\n' "$report"
for decl in lowCounting count65 lowCounting_signG count65_signG remaining_iff_supplied capstone_intervals_after_counting; do
  expected="'Hypersimplex.Capstone.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! printf '%s\n' "$report" | grep -Fxq "$expected"; then
    printf 'Unexpected or missing axiom report for %s\n' "$decl" >&2
    exit 1
  fi
done

LEAN_NUM_THREADS=1 lake env leanchecker -v HypersimplexCounting
printf '%s\n' 'Counting proofs, field types, examples, axiom checks and kernel replay passed.'
