# Prior work

Selected results, as of 17 December 2026. Corrections are welcome.

| Date | Who | What |
|---|---|---|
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

Most of the entries from 2026 are preprints or online reports, and we have not refereed them.

## What is claimed here

Strict alternation on the entire grid for every $2\le k\le n/2$ except $(2,4)$, with $k$ and $n$ growing together in any way. The range that none of the results above reaches is bounded $n/k$ at large $k$, for example the middle slices $n=2k$. The claim covers the unit cube only. It says nothing about boxes with longer sides, or about interlacing.

None of the results above is an input to the proof. At rank two its argument is Petrov's.

## The sine grid

For $k=2$ the grid is Petrov's. Adiprasito and Zhang (§3.4) test signs at the angles $\pi j/n$ for every fixed rank, and Eriksson (Theorem 2.3) and Alexandersson use the same points. W. Jiang uses the same sine ratio at ranks three to five, with test points between the nodes. No priority is claimed for the grid.
