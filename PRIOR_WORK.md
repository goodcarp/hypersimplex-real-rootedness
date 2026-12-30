# Prior work

Selected results, as of 29 December 2026. Corrections are welcome.

| Date | Who | What |
|---|---|---|
| 1997 | Bruns, Vasconcelos, Villarreal, [doi:10.1215/ijm/1255985732](https://doi.org/10.1215/ijm/1255985732) | Corollary 2.12, on the squarefree Veronese subring, gives its $a$-invariant $-\lceil n/k\rceil$, hence the degree $n-\lceil n/k\rceil$ of $H_{k,n}$, for $n\ge2k\ge4$ |
| 2005 | M. Katzman, [arXiv:math/0408038](https://arxiv.org/abs/math/0408038), [doi:10.1081/agb-200053828](https://doi.org/10.1081/agb-200053828) | Corollaries 2.2 and 2.9: the inclusion–exclusion count of the lattice points of $d\Delta_{k,n}$ and the formula for $H_{k,n}$ that follows from it |
| 2007–2009 | De Loera, Haws, Köppe, [arXiv:0710.4346](https://arxiv.org/abs/0710.4346) | Conjecture 2(A): the $h^*$-vector of every matroid base polytope is unimodal. Hypersimplices are the uniform case |
| June 2021 | F. Petrov, [MathOverflow 395218](https://mathoverflow.net/a/395218) | Real-rootedness of $H_{2,n}$, answering a question of Ferroni. The signs alternate at the points $\tan^2(\pi j/n)$ |
| 2021–2022 | Ferroni, Jochemko, Schröter, [arXiv:2106.08183](https://arxiv.org/abs/2106.08183) | Real-rootedness in **rank two** for all sparse paving matroids |
| 2022 | Ferroni, [doi:10.1007/s00454-021-00313-4](https://doi.org/10.1007/s00454-021-00313-4) | Conjectures real-rootedness for matroids; reports a computation for every hypersimplex with $n\le200$ |
| 2022–2025 | Ferroni, McGinnis, [doi:10.4153/S0008414X24000233](https://doi.org/10.4153/S0008414X24000233) | Conjecture 5.12 for slices of every box: real-rootedness, and interlacing when a side is split |
| Aug 2026 | W. Jiang, [Zenodo 22035472](https://doi.org/10.5281/zenodo.22035472) | **Ranks up to five** for slices of arbitrary boxes, with interlacing when a side is split; and a counterexample to that interlacing at rank six, where both polynomials are real-rooted |
| Sep 2026 | Adiprasito, Zhang, [HAL 05747878](https://hal.science/hal-05747878v1) | **Rank three** for all $n$, and each fixed rank for sufficiently large $n$ |
| Sep 2026 | H. Fu, [arXiv:2609.37439](https://arxiv.org/abs/2609.37439) | Real-rootedness **fails** for general matroids, already in rank two |
| Nov 2026 | L. Eriksson, [Zenodo 24647839](https://doi.org/10.5281/zenodo.24647839) | **Ranks three to five** for sparse paving matroids |
| Dec 2026 | P. Alexandersson, [RealRooted #2744](https://github.com/PerAlexandersson/RealRooted/issues/2744) | **Ranks three to six** for slices of arbitrary boxes, and eventual real-rootedness at each rank with one threshold for all boxes |
| Dec 2026 | kter1, [real-rooted-cube-slices](https://doi.org/10.5281/zenodo.25136525) | Equal sides in **2 to 18 coordinates**, fully formalized in Lean |
| 23 Dec 2026 | Adiprasito, Zhang, [arXiv:2612.39016](https://arxiv.org/abs/2612.39016) | The $h^*$-vector is **unimodal at every rank**, by averaging real-rooted cyclic descent polynomials, with a computation for $n\le400$. The zeros are simple and negative in rank three for all $n\ge6$, and in each fixed rank $k\ge3$ for sufficiently large $n$ |

Most of the entries from 2026 are preprints or online reports, and we have not refereed them.

## What is claimed here

Strict alternation on the entire grid for every $2\le k\le n/2$ except $(2,4)$, with $k$ and $n$ growing together in any way. The range that none of the real-rootedness results above reaches is bounded $n/k$ at large $k$, for example the middle slices $n=2k$. The claim covers the unit cube only. It says nothing about boxes with longer sides, or about interlacing.

None of the real-rootedness results above is an input to the proof, which is computer-assisted. At rank two its argument is Petrov's. The counting formula and the degree are derived again from the start.

Adiprasito and Zhang's paper of 23 December appeared after the first version here (17 December) and proves unimodality by a different method, which does not need every $H_{k,n}$ to be real-rooted. The coefficients of $H_{k,n}$ are nonnegative, so real-rootedness of every $H_{k,n}$ gives unimodality by Newton's inequalities. Their paper calls real-rootedness "quite conceivable" and includes their September results: rank three, and each fixed rank $k\ge3$ for large $n$.

## The sine grid

For $k=2$ the grid is Petrov's. Adiprasito and Zhang test signs at the angles $\pi j/n$: at every node in rank three (HAL, §2.6, for $n\ge32$; arXiv, §3.2, for $n\ge9$), and away from both ends in every fixed rank $k\ge3$ for large $n$ (HAL, §3.4; arXiv, §6.3). Eriksson (Theorem 2.3) and Alexandersson use the same points. W. Jiang uses the same sine ratio at ranks three to five, with test points between the nodes. No priority is claimed for the grid.
