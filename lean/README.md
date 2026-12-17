# Lean 4 formalization

Lean and Mathlib 4.33.1, pinned by `lean-toolchain` and `lake-manifest.json`. No `sorry`, no added axiom, no `native_decide`. The main theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

```sh
lake exe cache get        # compiled Mathlib
sh check-counting.sh      # build, examples, axiom reports, kernel replay
```

| File | What it adds |
|---|---|
| `Hypersimplex/` (27 files) | From the lattice points of the polytope to the sign condition, the cover, rank two, and `Capstone.capstone`: 22 facts imply that all zeros are simple and negative |
| `HypersimplexIntervals.lean` | `capstone_intervals`: the same facts give one zero in each interval of the grid, as in the paper's Theorem 1 |
| `HypersimplexCounting.lean` | Proofs of two of the 22 facts, `lowCounting` and `count65`, and the theorem from the remaining 20 |
| `IntervalChecks.lean`, `CountingChecks.lean` | Worked examples and axiom reports |

**Not formalized:** the other 20 facts, listed in the [proof map](../PROOF_MAP.md), and the two limit laws. Comments in the files cite [`PROOF-6.md`](PROOF-6.md) by chapter and line, and call the statements a file was written to prove "the unit". Those in `Main.lean` and `Capstone.lean` are older than `HypersimplexCounting.lean` and still count `lowCounting` and `count65` as unproved. `PROOF-6.md` is an earlier, condensed write-up of the proof, kept so that those references work. It lists 9,801 pairs as pending. Both sign tables have since covered them. Its replay command is now `./verify.sh arb`.
