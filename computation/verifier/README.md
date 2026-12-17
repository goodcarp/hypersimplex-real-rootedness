# The Rust programs

Nine programs redo the interval calculations of the proof, and a tenth redoes the sign tables. They were written from the text of an earlier, longer draft of the proof, without looking at the Python programs in [`../arb/`](../arb/), and they use a different interval library (MPFR instead of Arb).

| Folder | What it certifies | In the proof |
|---|---|---|
| `certs/count-a`, `certs/count-b` | Near the ends of the grid one lattice count outweighs the counts of the other parity, for $k\ge129$ | Lemma 3 |
| `certs/endpoint` | The bounds on slope and variance for $22\le n/k\le64$ that the same argument uses | Lemma 3 |
| `certs/sparse` | At $n\ge22k$ with $n e^{-n/k}\le 1/1000$, all other roots together are smaller than the principal pair | Lemma 6 |
| `certs/zones` | The signed binomial sums for $6\le n/k\le22$, up to a rank bound | Lemma 7 |
| `certs/density` | The constants of the density estimate for $n\ge900(n/k)^2$ | none, see below |
| `certs/contour` | The contour integral for $2\le n/k\le10$, for every rank above a floor | Lemma 10 |
| `certs/lowrank` | Ranks 3 to 64 with $n\ge22k$ | Lemma 5 |
| `certs/join` | The 28 records and the sign tables fit together and cover every case | Section 2 |
| `engine2` | The sign at every node of one pair $(k,n)$. Specification in [`SPEC.md`](engine2/SPEC.md), proof that no skipped term matters in [`SOUNDNESS.md`](engine2/SOUNDNESS.md) | Lemma 11 |
| `ivl` | The interval arithmetic they all share, on MPFR. Its contract is in [`SOUNDNESS.md`](ivl/SOUNDNESS.md) | |

The constants of `density` belong to an earlier, wider version of that estimate. Section 7 of the proof no longer needs them. In the source comments "the reading copy", "the copy", its Parts A to L and labels such as G.11 refer to that draft, not to the complete proof here. There "the author's" programs, runs and transcripts are the Python ones in [`../arb/`](../arb/). The [proof map](../../PROOF_MAP.md) says which section each letter became. Some comments name test files (`tests/...`) and files of the draft (`part-H.md`, `part-I.md`) that are not included.

## Why a result line can be believed

- **Enclosures.** Every certified number is an interval built from exact integers and rationals, with the lower end rounded down and the upper end rounded up. No certified number passes through ordinary floating point.
- **Decisions.** A test passes only if the whole interval is on the right side. An interval that cannot be computed, or that touches the threshold, never passes.
- **Coverage.** Where a calculation covers a region, the program divides it into closed boxes. Before it reports success it checks, in exact rational arithmetic, that the accepted boxes cover the region it names.
- **Special functions.** Where the interval layer lacks a function, the comment on its replacement says why the result is an enclosure.

A run ends with lines like this one. `least` is the smallest margin found, rounded down.

```
RESULT unit=zones certificate=seven status=CLOSED cells=524 depth=3 least=0.01095… prec=96 domain="ratio c=n/k in [7,8]; ranks 129<=k<=500; …"
```

`out/` holds the stored lines. `./verify.sh certificates` runs everything again and compares.

## What the programs do not establish

- **The step from the calculation to the theorem.** Each program evaluates inequalities as the proof states them. That those inequalities are enough, for infinitely many $k$ and $n$, is proved on paper.
- **MPFR, GMP and the Rust compiler** are trusted.
- **The programs' own tests have gaps.** They were tested by planting errors on purpose, and a few planted errors were not caught by the program they were planted in. None of those errors was found in the programs themselves. The main safeguard against one is that two independent implementations agree.
