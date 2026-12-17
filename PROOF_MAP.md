# Proof map

The theorem reduces to one condition. Write $S(x)=H(-x)/(1+x)^n$ and let $x_j$ be the grid points of the [README](README.md). For every $k\ge3$, $n\ge2k$ and $1\le j\lt D$ we need

```math
(-1)^jS(x_j)>0. \tag{G}
```

**Lean proves the rest:** that (G) at every node gives the theorem, that rank one and rank two need no further input, and that the 21 regions below cover every node. Each region has one fact, and one region has two, which makes 22. Two of them are now proved in Lean as well. **The other 20 are hypotheses of the Lean theorem**, and this page says where each is proved.

**What kind of facts they are.** Seventeen of the 22 are equivalent to (G) on their region. The other five are bounds that imply it, and the two proved in Lean are among those five. So Lean settles how the signs give the zeros, and that no case is missed. It does not reduce the signs to anything smaller. That work is in the written proof and the computations.

Throughout, $c=n/k$. "Proof" gives the lemma in the [complete proof](paper/complete-proof.pdf). "Program" is the folder under `computation/verifier/certs/` that redoes the calculation.

| Fact (Lean name) | Where it applies | Proof | Program | Status |
|---|---|---|---|---|
| `lowSections` | 3 ≤ k ≤ 64, n ≥ 22k, all nodes not in the next row | Lemma 5 | lowrank | written proof + computation |
| `lowCounting` | 5 ≤ k ≤ 64, n ≥ 22k, node j = 1, and j = 2 if k ≥ 10 | Lemma 2 | none needed | **proved in Lean** |
| `machineLow` | 3 ≤ k ≤ 64, 2k ≤ n < 22k | Lemma 11 | sign tables, 41,540 pairs | computation |
| `machineMid` | 65 ≤ k ≤ 128, 2k ≤ n < 22k | Lemma 11 | sign tables, 123,520 pairs | computation |
| `count65` | 65 ≤ k ≤ 128, n ≥ 22k, near the ends | Lemma 2 | none needed | **proved in Lean** |
| `sparse` | k ≥ 65, n ≥ 22k, n·e^(−n/k) ≤ 1/1000, curvature ≤ 12 | Lemma 6 | sparse | written proof + computation |
| `count129` | k ≥ 129, near the ends | Lemma 3 | count-a, count-b, endpoint | written proof + computation |
| `prismLow` | c in [2, 4], k ≥ 129 | Lemma 10 | contour | written proof + computation |
| `prismMid` | c in [4, 5.5], k ≥ 129 | Lemma 10 | contour | written proof + computation |
| `prismSix` | c in [5.5, 6], k ≥ 129 | Lemma 10 | contour | written proof + computation |
| `prismForward` | c in [6, 7], k ≥ 129, forward half | Lemma 10 | contour | written proof + computation |
| `prismSixHalf` | c in [6, 6.5], k ≥ 142 | Lemma 10 | contour | written proof + computation |
| `prismSeven` | c in [6.5, 7], k ≥ 197 | Lemma 10 | contour | written proof + computation |
| `prismSevenHalf` | c in [7, 7.5], k ≥ 276 | Lemma 10 | contour | written proof + computation |
| `prismEight` | c in [7.5, 8], k ≥ 389 | Lemma 10 | contour | written proof + computation |
| `prismNine` | c in [8, 9], k ≥ 788 | Lemma 10 | contour | written proof + computation |
| `prismTen` | c in [9, 10], k ≥ 1636 | Lemma 10 | contour | written proof + computation |
| `zoneSix` | c in [6, 7], 129 ≤ k ≤ 215, reversed half | Lemma 7 | zones | written proof + computation |
| `zoneSeven` | c in [7, 8], 129 ≤ k ≤ 500 | Lemma 7 | zones | written proof + computation |
| `zoneNine` | c in [8, 10], 129 ≤ k ≤ 2800 | Lemma 7 | zones | written proof + computation |
| `zoneHigh` | c in [10, 22], 129 ≤ k ≤ 19800 | Lemma 7 | zones | written proof + computation |
| `density` | c ≥ 8, n ≥ 900c² | Lemma 9 and the remark after it | none needed | written proof + a check of its constants |

Regions overlap. The exact domains, with the bounds on the node, are in [`Ownership.lean`](lean/Hypersimplex/Ownership.lean), and the exact facts in the structure `SuppliedWith` of [`Capstone.lean`](lean/Hypersimplex/Capstone.lean).

## What the statuses mean

- **Proved in Lean.** Kernel-checked, with no hypothesis beyond the region. See [`HypersimplexCounting.lean`](lean/HypersimplexCounting.lean).
- **Written proof + computation.** The complete proof reduces the fact, for infinitely many $k$ and $n$, to finitely many inequalities. Two programs in different languages and interval libraries check those inequalities. The reduction itself is checked by no program. A reader has to check it.
- **Written proof + a check of its constants.** Section 7 is proved by hand. [`paper/check_reading.py`](paper/check_reading.py) checks its constants in exact arithmetic. The program `density` belongs to an earlier, wider version of the estimate.
- **Computation.** Both sign programs enclose $S(x_j)$ at every node of every pair in the region.

## The sections of the complete proof

| Section | Page | Content | Labels in the code |
|---|---|---|---|
| 1 | 2 | Counting formula, sine grid, degree, from signs to zeros, rank two | A |
| 2 | 4 | How the estimates fit together | L |
| 3 | 5 | One capped count at ranks up to 128 | C, D, E, K |
| 4 | 6 | One dominant count near either end of the grid | C, D, E |
| 5 | 13 | The root sums: small ranks, the sparse range, signed binomial sums | F, G, K |
| 6 | 19 | A single integral for the whole sum | B |
| 7 | 21 | The density estimate for large $n$ | H |
| 8 | 24 | The contour estimate for bounded ratio | I, J |
| 9 | 30 | The finite signs, and how to read an interval calculation | L, Z |

The programs were written before the proof took its present form. In their comments "the reading copy", "the copy", its Parts A to L and labels such as G.11 refer to an earlier, longer draft. The last column says where each letter went.

## The Lean statements

```lean
import HypersimplexCounting
#check Hypersimplex.Capstone.capstone                          -- 22 facts ⇒ simple negative zeros
#check Hypersimplex.Capstone.capstone_intervals                -- 22 facts ⇒ one zero per interval
#check Hypersimplex.Capstone.lowCounting                       -- proved
#check Hypersimplex.Capstone.count65                           -- proved
#check Hypersimplex.Capstone.capstone_intervals_after_counting -- 20 facts ⇒ one zero per interval
```

The short paper states the version with 22 facts, the complete proof the version with 20. Both have the same conclusion.
