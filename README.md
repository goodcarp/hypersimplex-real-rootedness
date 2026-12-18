# The Zeros of Hypersimplex $h^*$-Polynomials

For integers $2\le k\le n/2$ let

```math
\Delta_{k,n}=\{u\in[0,1]^n:\textstyle\sum_i u_i=k\},\qquad
\sum_{d\ge0}|d\Delta_{k,n}\cap\mathbb Z^n|\,z^d=\frac{H_{k,n}(z)}{(1-z)^n},\qquad D=n-\lceil n/k\rceil .
```

**Theorem.** Except at $(k,n)=(2,4)$, the polynomial $H_{k,n}$ has $D$ simple negative zeros $-\rho_1,\dots,-\rho_D$, one in each interval of the sine grid:

```math
x_{j-1}\lt \rho_j\lt x_j,\qquad x_0=0,\quad
x_j=\left(\frac{\sin(\pi j/n)}{\sin(\pi j/n+\pi/k)}\right)^{k}\ (1\le j\lt D),\quad x_D=\infty .
```

The octahedron has $H_{2,4}(z)=(1+z)^2$. Complementing coordinates exchanges $k$ and $n-k$, and rank one gives $H=1$. So **the Ehrhart $h^*$-polynomial of every hypersimplex is real-rooted**, and its coefficients are unimodal and ultra log-concave.

> **Status.** Unrefereed. Computer-assisted. The argument is written out in full and its computations were done twice by separate programs. In Lean, the theorem follows from 20 stated facts that are proved on paper and by computation, not in Lean. No mathematician outside the project has reviewed it yet.

![The zeros of three hypersimplex numerators, one in each interval](docs/zeros.svg)

[**Short paper** (14 pages)](paper/hypersimplex-zeros.pdf) · [**Proof map**](PROOF_MAP.md) · [**Complete proof** (31 pages)](paper/complete-proof.pdf) · [Companion: two limit laws](paper/two-limit-laws.pdf) · [Prior work](PRIOR_WORK.md)

The short paper explains the argument and quotes the long estimates. The complete proof proves them.

## Try one

Python 3.8 or later, nothing to install. Give the rank, then the number of coordinates.

```console
$ python3 check_grid.py 3 6
Delta(3,6)    reduced rank 3    degree 4
Coefficients in ascending order [1, 14, 36, 14, 1]
    j   sign of H(-x)
    0   +    x = 0
    1   -    x = 1/8, H(-x) = -879/4096
    2   +    x = 1, H(-x) = 10
    3   -    x = 8, H(-x) = -879
    4   +    as x tends to infinity
PASS Delta(3,6)    3 interior signs at 64 bits, 4 simple negative roots
```

The script counts lattice points with exact integers and reads no stored results.

## How our proof works

It is enough to show that $H(-x)$ alternates in sign along the grid: $D$ sign changes use up the degree. The grid comes from the two roots of unity nearest the pole, whose contribution at $x_j$ has sign exactly $(-1)^j$.

The difficulty is everything else. At the middle test of $\Delta_{3,6}$, inclusion–exclusion gives $43-48+15=10$. The first correction already reverses the sign, and at $n=2k$ its ratio to the leading term grows linearly in $k$. Bounding terms one at a time cannot work, so the proof changes what is added up before any absolute value is taken:

1. **Near the ends of the grid**, all corrections to one lattice count are summed first, and that count dominates.
2. **Elsewhere, when $k$ is large compared with $n/k$**, the whole sum moves under one contour integral, controlled by the value of a log-concave density at its mean.
3. **In between**, a binomial sum is evaluated with its signs kept. For $n/k\ge22$ the corrections can also be small enough to bound directly.

All of these use the same grid, so they can be joined. The finitely many small pairs, $k\le128$ with $n\lt 22k$, are checked by computation.

## How it's checked

| Part | How it's established | What it doesn't cover |
|---|---|---|
| Grid signs ⇒ one zero per interval; ranks one and two; every case is covered | Proved in Lean 4 from the definition of the polytope, standard axioms only | The signs themselves |
| Two of the 22 analytic facts (counting near the ends, ranks up to 128, $n\ge22k$) | Proved in Lean 4 | The other 20 |
| The other 20 facts. Most are the sign condition itself on one region | Written proof plus the computations below. See the [proof map](PROOF_MAP.md) | Not formalized |
| 26 interval calculations behind those facts | Two implementations: Python with Arb, Rust with MPFR | The written step from each calculation to its fact |
| 167,433,840 signs at the 165,060 pairs with $3\le k\le128$, $2k\le n\lt 22k$, degree up to 2,793 | Two programs. The second took about 190 processor-hours | Both use the same formula, which is proved in Lean |

The archive holds 252,418 pairs, more than the proof needs. Every one is certified except $(2,4)$, the true exception.

## Reproduce

```sh
./verify.sh                  # 25 seconds: hashes, sample cases, constants, both sign tables
./verify.sh signs 100        # recompute 100 random pairs from scratch
./verify.sh certificates     # rerun the nine Rust programs, compare every result
./verify.sh arb              # replay the original Arb calculations byte for byte
./verify.sh lean             # build the Lean project, replay the interval and counting theorems
```

Each command says what it checked. [REPRODUCE.md](REPRODUCE.md) lists requirements, run times, and how to regenerate every sign.

## Where to press

Three steps carry the most weight for their length. If you have time for one, take the first. Pages refer to the [complete proof](paper/complete-proof.pdf).

- **The tail of the contour integral**, equation (8.4), page 29, uniformly in $k$. It works only because the numerator polynomial has degree two below the denominator.
- **The local error at the saddle**, equation (7.3), page 22. The estimate around it is done by hand, and covers every rank above a bound.
- **The rotation of the principal pair**, equation (5.7), page 18, which is valid at grid nodes only.

Corrections and doubts are welcome as [issues](../../issues).

## Prior work

Rank two is due to Petrov for hypersimplices, and to Ferroni, Jochemko and Schröter for sparse paving matroids. W. Jiang proved ranks up to five for slices of arbitrary boxes. Adiprasito and Zhang proved rank three and each fixed rank for large $n$, Eriksson ranks three to five for sparse paving matroids, and Alexandersson ranks three to six for slices of arbitrary boxes. The grid appears in several of these.

What is claimed here is strict alternation on the whole grid for all $k$ and $n$ together, including bounded $n/k$ at large $k$. [PRIOR_WORK.md](PRIOR_WORK.md) has dates and references.

## Citation and license

A. Carpenter, *The zeros of hypersimplex h\*-polynomials*, 2026, [doi:10.5281/zenodo.25316816](https://doi.org/10.5281/zenodo.25316816). Companion: *Two limit laws for the hypersimplex*, [doi:10.5281/zenodo.25317628](https://doi.org/10.5281/zenodo.25317628). See also [CITATION.cff](CITATION.cff). Code is under the [MIT license](LICENSE). The papers and data are under [CC BY 4.0](LICENSE-CC-BY-4.0.md).

AI USE: The authors disclose extensive use of unreleased agentic software, TORMENT NEXUS (courtesy "Hell Labs"), with special thanks to OpenAI, Anthropic, and DeepMind for the use of their latest public models in the production of this research.
