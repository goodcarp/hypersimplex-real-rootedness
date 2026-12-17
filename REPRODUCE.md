# Reproducing the checks

| Command | Time | Needs | What it checks |
|---|---|---|---|
| `python3 check_grid.py K N` | under a second for small cases | Python 3.8 | One hypersimplex, from integer lattice counts. Reads no stored data |
| `python3 check_corollaries.py` | 30 s | Python 3.8 | Finite exact checks for the companion paper on the two limit laws |
| `./verify.sh` | 25 s | Python 3.9 | Every file hash; sample cases; the constants of Sections 3 and 7 of the proof; both sign tables agree on all 252,418 pairs and cover the 165,060 that the proof needs |
| `./verify.sh signs 100` | about 10 min | Rust 1.89, MPFR, GMP | Recomputes 100 random pairs among the 165,060 and compares with the table. `signs 100 SEED` repeats a draw |
| `./verify.sh certificates` | 20 to 45 min, most of it in `contour` | Rust, MPFR, GMP | Reruns the nine Rust programs: the 28 calculations, their alternates, and the check that the regions cover every case |
| `./verify.sh arb` | 6 min | Python 3.9, [python-flint](https://pypi.org/project/python-flint/) 0.6.0 | Replays the first set of calculations, in Python with Arb, and compares all 29 records byte for byte |
| `./verify.sh lean` | 20 to 40 min the first time | [elan](https://github.com/leanprover/elan) | Builds the Lean project, reports axioms, replays the interval and counting theorems in the kernel |
| `./verify.sh all` | about 1 h 30 min | all of the above | Every level in turn |

Times are from a 12-thread Mac. `./verify.sh` rests on the stored sign tables: it reads them and does not recompute them. To replay the 27 core Lean files in the kernel too, run `lake env leanchecker Hypersimplex` in `lean/` after the build, about 30 minutes.

Rust 1.89 or later is needed. On macOS: `brew install rust mpfr gmp`. On Debian or Ubuntu: `apt install libmpfr-dev libgmp-dev`, and Rust from https://rustup.rs if the packaged cargo is older. No Rust package is downloaded.

## Regenerating every sign

About 190 processor-hours. The program resumes if interrupted and run again with the same command.

```sh
cd computation
cargo run --offline --release --manifest-path verifier/engine2/Cargo.toml -- strip 3 128 2 22 --out fresh.csv --threads 8
python3 check_rows.py --fresh fresh.csv
```

The first program, in Python with [python-flint](https://pypi.org/project/python-flint/) 0.6.0, is `computation/gates/ball.py`. It takes `n,k` in that order.

## How the numbers fit together

| Number | What it counts |
|---|---|
| 252,418 | pairs in each sign table: ranks 2 to 64 with $2k\le n\lt 64k$, and ranks 65 to 128 with $2k\le n\lt 22k$ |
| 252,417 | of those, the pairs certified. The other is $(2,4)$, where the sign condition is false |
| 165,060 | the pairs the proof uses: $3\le k\le128$, $2k\le n\lt 22k$ |
| 167,433,840 | signs at those 165,060 pairs |
| 28 | interval calculations. The proof uses 26 of them. The other two, `density` and `density-tail`, belong to an earlier version of the density estimate. A 29th record checks that the regions cover every case |
| 37 | result lines of the nine Rust programs: the 28, that check, seven sharper versions and one repeat at higher precision |
| 22, 21, 20 | facts assumed by the first Lean theorem, regions they cover, and facts still assumed now |
