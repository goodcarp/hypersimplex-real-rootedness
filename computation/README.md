# Computation

Every calculation was done twice, by programs in different languages on different interval libraries.

| Path | Content |
|---|---|
| `arb/work/` | The first set of interval programs, in Python with Arb |
| `arb/out/` | Their 29 records: 28 calculations and the check that the regions cover every case |
| `verifier/` | The second set, in Rust with MPFR. [What each one certifies](verifier/README.md) |
| `gates/ball.py` | First sign program, Python with Arb. Takes `n,k` |
| `verifier/engine2/` | Second sign program, Rust with MPFR. Takes `k n` |
| `data/machine/`, `data/engine2/` | The two sign tables, 252,418 pairs each |
| `check_rows.py` | Compares the two tables and checks that they cover what the proof needs |
| `sample_signs.py`, `compare_results.py` | Used by `../verify.sh` to recompute and compare |
| `examples/central.py` | The middle test of $\Delta_{128,256}$ from integer counts |
| `examples/octahedron.py`, `octahedron.mal` | The exception $\Delta_{2,4}$, counted in Python and stated in Malbolge |

`ball.py` is kept byte for byte, because the first sign table records its hash. Its comments mention a review and two scripts, `signs.py` and `fast.py`, that are not included. In `data/machine/` the column `source` names the run log a row came from. The logs are not included.

`../verify.sh arb` replays the first set, `../verify.sh certificates` the second.
