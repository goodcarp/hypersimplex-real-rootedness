import Hypersimplex.Reductions
import Hypersimplex.Assembly
import Hypersimplex.Degree
import Hypersimplex.RankTwoMain

/-!
# Main results: the real roots of the h*-polynomials of the hypersimplices

This is the file to read first. It joins the other files of the project into the statements of
`PROOF-6.md`, chapter 1 (the grid criterion) and chapter 10 (the
complete theorem), and it states them so that they can be read without opening the other files.

## The objects

* The hypersimplex `Δ(k,n) = {x ∈ [0,1]^n : x_1 + ... + x_n = k}` (`LatticeCount.hypersimplex`,
  restated in `hypersimplex_eq`).
* Its h*-polynomial `hStar k n` (`Reductions.hStar`), an integer polynomial. (5) below,
  `hStar_spec`, says what it is: for `k ≤ n`, as power series,
  `hStar k n = (1 - X)^(d + 1) · Σ_t #(ℤ^n ∩ t Δ(k,n)) X^t`, where `d` is the dimension of the
  affine span of `Δ(k,n)`; this identity determines `hStar k n` (`hStar_unique_spec`), and
  `hStar k n ≠ 0`.
* "Real-rooted" (`Reductions.realRooted p`) means: `p`, read over `ℝ`, splits, i.e. it has
  `natDegree p` real roots counted with multiplicity (`Reductions.realRooted_iff_card_roots`).
  Since `hStar k n ≠ 0`, it implies that every complex root of `hStar k n` is real
  (`complex_roots_real`).
* For `2 ≤ k` and `2k ≤ n`: `D = n - ⌈n/k⌉`, `H` is the numerator `Numerator.numerator k n` read
  over `ℝ` (for these `k`, `H = hStar k n`), the sine grid radius is
  `r_j = gridR k n j = sin(jπ/n) / sin((j + n/k)π/n)`, and the grid nodes are `x_j = r_j^k`,
  for `1 ≤ j < D`.

## What is proved, unconditionally

* (1) `roots_of_eval_signs`, `roots_of_S_signs`, `roots_of_rootSum_signs` (chapter 1). For
  `2 ≤ k`, `2k ≤ n`: if `0 < (-1)^j H(-x_j)` at every node `1 ≤ j < D`, then `H` has degree `D`
  and exactly `D` real roots, which are distinct, negative and simple; `H` splits over `ℝ`; every
  complex root of `H` is a negative real (`SimpleNegativeRoots`). The degree and the sign of the
  leading coefficient are proved (`Degree.numerator_real`), not assumed. The hypothesis is
  stated in three forms, `H(-x_j)`, `S(x_j) = H(-x_j)/(1 + x_j)^n` and `Re rootSum(x_j)` (the
  root-of-unity expression of formula (F)), and `node_sign_iff` proves the three forms equivalent
  at every node.
* (2) `roots_of_mass`, `roots_of_dominated`: the same conclusion when, at each node, the terms
  of formula (F) at `x_j` (or of formula (R) at `1/x_j`) other than the principal pair of roots
  have total modulus below the modulus of the principal pair. This is the entry point for a proof
  of (G) that bounds the other terms absolutely; a proof that gives a signed margin, a count or a
  contour value would enter through one of the three forms of (1) instead.
* Rank two needs no hypothesis: `condG_two` proves condition (G) at `k = 2` for every `n ≥ 5`
  (`RankTwoMain`). At `(k, n) = (2, 4)` the condition is false (`not_condG_two_four`) and
  `hStar 2 4 = (1 + X)^2` has a double root, but it is still real-rooted (`Reductions`).
* (5) `hStar_spec`, `hStar_unique_spec`: `hStar` characterized from the lattice-point count, as
  above.
* (6) `hStar_two_five`: a worked instance with no hypothesis, `hStar 2 5 = 1 + 5X + 5X^2`, which
  has degree 2 and 2 distinct negative simple roots, obtained through the machinery of (3).
* A check at rank three, `condG_three_six`, `hStar_three_six`: at `(k, n) = (3, 6)` the radii are
  `1/2, 1, 2`, the nodes `1/8, 1, 8`, and (G) is proved exactly, so the hypothesis of (3) is
  satisfiable at rank three with the sign convention used here; through (4),
  `hStar 3 6 = 1 + 14X + 36X^2 + 14X^3 + X^4` has 4 distinct negative simple roots.

## What is assumed, and where the assumption comes from

The one hypothesis of the top-level theorem is condition (G) at every rank `k ≥ 3`
(`CondG k n`, for all `n ≥ 2k`):

  `0 < (-1)^j · hStar_{k,n}(-(r_j^k))`  for every grid index `1 ≤ j < D = n - ⌈n/k⌉`.

* (3) `main_theorem`: if (G) holds for every pair `(k, n)` with `3 ≤ k` and `2k ≤ n`, then
  `hStar k n` is real-rooted for every `k ≤ n`, every complex root of it is real, and for every
  pair `2 ≤ k`, `2k ≤ n`, `(k, n) ≠ (2, 4)` it has exactly `D` distinct negative simple roots.
* (4) `hStar_realRooted_of_pair`, `hStar_realRooted_of_n`, `reduced_pair`, `pair_roots`: the
  same pair by pair. For `k ≤ n`, `hStar k n` is real-rooted as soon as (G) holds for the single
  pair `(min k (n - k), n)`, and no hypothesis at all is needed when `min k (n - k) ≤ 2`;
  `reduced_pair` and `pair_roots` give the `D` distinct negative simple roots pair by pair.

(G) is not proved in Lean for `k ≥ 3`, except at the single pair `(3, 6)` above, which is a check
and not part of the argument. In PROOF-6 it is chapter 10's claim "for integers
`2 ≤ k ≤ n/2` except `(n,k) = (4,2)`, (G) holds at every grid node", which that chapter marks
"PROVED GIVEN" its machine inputs. Its proof there splits the pairs `(k, n)` among owners:
the low-rank lemma of chapter 8 (ranks 3 to 64 with `n ≥ 22k`), the counting, section and
contour estimates of chapters 2 to 7, the density estimate, four files of supplied machine sign
certificates, 9801 further certificates at ranks 65 to 128 that are prospective (listed in
`assumed-6.csv`, not supplied), and the theorem transcripts of chapter 9, including the integer
join `join-6.txt` showing every pair is owned. None of that is formalized; it enters here only
through the hypothesis (G). The three equivalent forms of (G) (`condG_iff_S`,
`condG_iff_rootSum`) and the certificate forms of (2) are the interface through which a
formalized proof of (G) would be supplied.

Nothing else is assumed. In particular the h*-polynomial is not taken on trust: `hStar` is
defined with the exponent `dimH k n + 1` (`dimH k n = n - 1` for `0 < k < n`, `0` otherwise),
`Reductions.dimH_eq_finrank` proves that `dimH k n` is the affine dimension of `Δ(k,n)`, and (5)
states the defining identity with the affine dimension itself and shows that it determines
`hStar k n`.
-/

open Polynomial
open scoped Pointwise

namespace Hypersimplex.Main

open Hypersimplex

/-! ## The objects, restated -/

/-- The hypersimplex `Δ(k,n)`: the points of `[0,1]^n` whose coordinates add up to `k`. -/
theorem hypersimplex_eq (k n : ℕ) :
    LatticeCount.hypersimplex k n =
      {x : Fin n → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k} := rfl

/-- `hStar k n` is `1` when the polytope is a point (`k = 0` or `k = n`) and the Ehrhart numerator
of `Numerator.lean` otherwise; (5) below characterizes it from the lattice-point count alone. -/
theorem hStar_def (k n : ℕ) :
    Reductions.hStar k n = if k = 0 ∨ k = n then 1 else Numerator.numerator k n := rfl

/-- The sine grid radius `r_j = sin(jπ/n) / sin((j + n/k)π/n)`. -/
theorem gridR_def (k n j : ℕ) :
    gridR k n j = Real.sin (j * Real.pi / n) / Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) :=
  rfl

/-- `S(x) = H(-x)/(1 + x)^n`. -/
theorem S_def (H : ℝ[X]) (n : ℕ) (x : ℝ) : Criterion.S H n x = H.eval (-x) / (1 + x) ^ n := rfl

/-- The root-of-unity expression of formula (F):
`Σ_{q < k} (-1)^q C(n,q)/(k-q) Σ_{v^(k-q) = -x} v^q/(1-v)^n`. -/
theorem rootSum_def (k n : ℕ) (x : ℝ) :
    FormulaFAll.rootSum k n x =
      ∑ q ∈ Finset.range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
        ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n := rfl

/-- `realRooted p`: the integer polynomial `p`, read over `ℝ`, splits. -/
theorem realRooted_iff (p : ℤ[X]) :
    Reductions.realRooted p ↔ (p.map (Int.castRingHom ℝ)).Splits := Iff.rfl

/-- The conclusion of the root theorems: the real polynomial `p` has degree `D` and exactly `D`
real roots; they are distinct, negative and simple (root multiplicity `1`); `p` splits over `ℝ`;
its complex roots are its real roots (with multiplicity); every complex root of `p` is a negative
real number. -/
def SimpleNegativeRoots (p : ℝ[X]) (D : ℕ) : Prop :=
  p.natDegree = D ∧
    Multiset.card p.roots = D ∧
    p.roots.Nodup ∧
    (∀ r ∈ p.roots, r < 0) ∧
    (∀ r ∈ p.roots, p.rootMultiplicity r = 1) ∧
    p.Splits ∧
    (p.map (algebraMap ℝ ℂ)).roots = p.roots.map (algebraMap ℝ ℂ) ∧
    (∀ w : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot w → ∃ r : ℝ, r < 0 ∧ p.IsRoot r ∧ w = r)

theorem SimpleNegativeRoots.splits {p : ℝ[X]} {D : ℕ} (h : SimpleNegativeRoots p D) :
    p.Splits := by
  obtain ⟨-, -, -, -, -, hs, -, -⟩ := h
  exact hs

/-! ## (1) Grid signs give roots -/

/-- The factor `(1 + x)^n` is positive for `x > -1`, so `H(-x)` and `S(x) = H(-x)/(1 + x)^n` have
the same sign. -/
theorem eval_sign_iff_S_sign (H : ℝ[X]) (n j : ℕ) {x : ℝ} (hx : 0 < 1 + x) :
    0 < (-1 : ℝ) ^ j * H.eval (-x) ↔ 0 < (-1 : ℝ) ^ j * Criterion.S H n x := by
  rw [Criterion.S, ← mul_div_assoc, div_pos_iff_of_pos_right (pow_pos hx n)]

/-- Every grid node `x_j = r_j^k`, `1 ≤ j < D`, is positive. -/
theorem node_pos {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    0 < gridR k n j ^ k :=
  Assembly.node_pos (by omega) hj hjD

/-- **The three forms of the hypothesis are equivalent at every node.** For `2 ≤ k`, `2k ≤ n`
and `1 ≤ j < D`, with `H` the numerator over `ℝ` and `x_j = r_j^k`:
`0 < (-1)^j H(-x_j)` ⟺ `0 < (-1)^j S(x_j)` ⟺ `0 < (-1)^j Re rootSum(x_j)`. The first equivalence
is the positivity of `(1 + x_j)^n`; the second is formula (F) at `x_j > 0`. -/
theorem node_sign_iff {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    (0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k)) ↔
      0 < (-1 : ℝ) ^ j *
        Criterion.S ((Numerator.numerator k n).map (Int.castRingHom ℝ)) n (gridR k n j ^ k)) ∧
    (0 < (-1 : ℝ) ^ j *
        Criterion.S ((Numerator.numerator k n).map (Int.castRingHom ℝ)) n (gridR k n j ^ k) ↔
      0 < (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (gridR k n j ^ k)).re) := by
  have hx := node_pos hk hj hjD
  exact ⟨eval_sign_iff_S_sign _ n j (by linarith),
    Assembly.sign_link (by omega) (by omega) hx j⟩

/-- **(1), with the hypothesis on the root expression of (F).** For `2 ≤ k`, `2k ≤ n`: if
`0 < (-1)^j Re rootSum(x_j)` at every node `1 ≤ j < D`, then the numerator `H` over `ℝ` has
degree `D` and exactly `D` roots, distinct, negative and simple, splits over `ℝ`, and every complex
root of `H` is a negative real. -/
theorem roots_of_rootSum_signs {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hG : ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (gridR k n j ^ k)).re) :
    SimpleNegativeRoots ((Numerator.numerator k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) := by
  have hd := Degree.numerator_real hk hkn
  unfold SimpleNegativeRoots
  exact ⟨hd.1, Assembly.real_rooted hk hkn hd.1 hd.2.1 hG⟩

/-- **(1), with the hypothesis on `S(x_j) = H(-x_j)/(1 + x_j)^n`.** -/
theorem roots_of_S_signs {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hS : ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j *
        Criterion.S ((Numerator.numerator k n).map (Int.castRingHom ℝ)) n (gridR k n j ^ k)) :
    SimpleNegativeRoots ((Numerator.numerator k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) :=
  roots_of_rootSum_signs hk hkn fun j hj hjD =>
    (node_sign_iff hk hkn hj hjD).2.mp (hS j hj hjD)

/-- **(1) Grid signs give roots.** For naturals `2 ≤ k` and `2k ≤ n`, with `D = n - ⌈n/k⌉`, `H`
the numerator over `ℝ` and `x_j = (gridR k n j)^k`: if `0 < (-1)^j H(-x_j)` for every
`1 ≤ j < D`, then `H` has degree `D` and exactly `D` roots, distinct, negative and simple, `H`
splits over `ℝ`, and every complex root of `H` is a negative real. No hypothesis on the degree:
it is proved (`Degree.numerator_real`). -/
theorem roots_of_eval_signs {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hG : ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))) :
    SimpleNegativeRoots ((Numerator.numerator k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) :=
  roots_of_S_signs hk hkn fun j hj hjD =>
    (node_sign_iff hk hkn hj hjD).1.mp (hG j hj hjD)

/-! ## (2) Certificate forms: opposing mass below the principal pair -/

/-- **(2) Absolute opposing mass below the principal pair.** For `2 ≤ k`, `2k ≤ n`: suppose that
at every node `1 ≤ j < D` either
* forward form: the terms `(-1)^q C(n,q)/(k-q) · v^q/(1-v)^n` of formula (F) at `x_j`, over all
  indices `⟨q, v⟩` (`q < k`, `v^(k-q) = -x_j`) other than the principal pair
  `⟨0, r_j e^{±iπ/k}⟩`, have total modulus below the modulus of the principal pair; or
* reversed form: the same for the terms of formula (R) at `y_j = r_j^(-k) = 1/x_j`, with its
  prefactor `(-1)^(D+n) y_j^(-⌈n/k⌉)`, and its principal pair `⟨0, r_j^(-1) e^{∓iπ/k}⟩`.

Then the numerator `H` over `ℝ` has degree `D` and exactly `D` distinct negative simple roots,
splits over `ℝ`, and every complex root is a negative real. This is
`Assembly.real_rooted_of_mass` with the degree facts discharged by `Degree.numerator_real`. -/
theorem roots_of_mass {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hcert : ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      ∑ p ∈ Assembly.idxF k (gridR k n j ^ k) \ Assembly.principalF k n j,
          ‖Assembly.termF k n p‖ < ‖Assembly.pairF k n j‖ ∨
      ∑ p ∈ Assembly.idxF k ((gridR k n j)⁻¹ ^ k) \ Assembly.principalR k n j,
          ‖Assembly.termR k n (n - ⌈(n : ℝ) / k⌉₊) ⌈(n : ℝ) / k⌉₊ ((gridR k n j)⁻¹ ^ k) p‖ <
        ‖Assembly.pairR k n (n - ⌈(n : ℝ) / k⌉₊) ⌈(n : ℝ) / k⌉₊ j‖) :
    SimpleNegativeRoots ((Numerator.numerator k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) := by
  have hd := Degree.numerator_real hk hkn
  unfold SimpleNegativeRoots
  exact ⟨hd.1, Assembly.real_rooted_of_mass hk hkn hd.1 hd.2.1 hcert⟩

/-- **(2), dominated form.** The same conclusion when at every node `1 ≤ j < D` either the root
expression of (F) at `x_j` is within `‖P‖` of its principal pair `P`, or the right side of (R)
at `y_j = 1/x_j` is within `‖P_R‖` of its principal pair `P_R` (`Assembly.real_rooted_of_dominated`
with the degree facts discharged). -/
theorem roots_of_dominated {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hcert : ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      ‖FormulaFAll.rootSum k n (gridR k n j ^ k) - Assembly.pairF k n j‖ <
          ‖Assembly.pairF k n j‖ ∨
      ‖Assembly.sideR k n (n - ⌈(n : ℝ) / k⌉₊) ⌈(n : ℝ) / k⌉₊ ((gridR k n j)⁻¹ ^ k) -
          Assembly.pairR k n (n - ⌈(n : ℝ) / k⌉₊) ⌈(n : ℝ) / k⌉₊ j‖ <
        ‖Assembly.pairR k n (n - ⌈(n : ℝ) / k⌉₊) ⌈(n : ℝ) / k⌉₊ j‖) :
    SimpleNegativeRoots ((Numerator.numerator k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) := by
  have hd := Degree.numerator_real hk hkn
  unfold SimpleNegativeRoots
  exact ⟨hd.1, Assembly.real_rooted_of_dominated hk hkn hd.1 hd.2.1 hcert⟩

/-! ## Condition (G) -/

/-- **Condition (G) for the pair `(k, n)`**: at every grid index `1 ≤ j < D = n - ⌈n/k⌉`,
`0 < (-1)^j · hStar_{k,n}(-(r_j^k))`, with `hStar k n` read over `ℝ` and
`r_j = gridR k n j`. -/
def CondG (k n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
    0 < (-1 : ℝ) ^ j * ((Reductions.hStar k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))

/-- For `1 ≤ k < n` the h*-polynomial is the numerator of `Numerator.lean`. -/
theorem hStar_eq_numerator {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Reductions.hStar k n = Numerator.numerator k n := by
  rw [Reductions.hStar, if_neg (by omega)]

/-- (G) in the form with `S(x_j) = H(-x_j)/(1 + x_j)^n`. -/
theorem condG_iff_S {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    CondG k n ↔ ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j *
        Criterion.S ((Numerator.numerator k n).map (Int.castRingHom ℝ)) n (gridR k n j ^ k) := by
  rw [CondG, hStar_eq_numerator (by omega) (by omega)]
  exact forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun hjD =>
    (node_sign_iff hk hkn hj hjD).1

/-- (G) in the form with the root expression of formula (F). -/
theorem condG_iff_rootSum {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    CondG k n ↔ ∀ j, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (gridR k n j ^ k)).re := by
  rw [condG_iff_S hk hkn]
  exact forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun hjD =>
    (node_sign_iff hk hkn hj hjD).2

/-- **Rank two needs no hypothesis**: (G) holds at `k = 2` for every `n ≥ 5`
(`RankTwoMain.rank_two_sign`, proved exactly). -/
theorem condG_two {n : ℕ} (hn : 5 ≤ n) : CondG 2 n := by
  intro j hj hjD
  rw [hStar_eq_numerator (by norm_num) (by omega)]
  have hD : j < n - ⌈(n : ℝ) / 2⌉₊ := by simpa using hjD
  exact (eval_sign_iff_S_sign _ n j (by positivity : (0 : ℝ) < 1 + gridR 2 n j ^ 2)).mpr
    (RankTwoMain.rank_two_sign n hn j hj hD)

/-- **The exception.** (G) fails at `(k, n) = (2, 4)`: the only node is `x_1 = 1`, and
`hStar 2 4 = (1 + X)^2` vanishes at `-1`. -/
theorem not_condG_two_four : ¬ CondG 2 4 := by
  intro h
  have hc : ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have h1 := h 1 le_rfl (by rw [hc]; norm_num)
  rw [RankTwoMain.gridR_two_four_one, Reductions.hStar_two_four] at h1
  simp at h1

/-! ## (3) and (4): the top-level theorem, globally and pair by pair -/

/-- For `k ≤ n`, `hStar k n = hStar (min k (n - k)) n` (the reflection `x_i ↦ 1 - x_i`). -/
theorem hStar_eq_hStar_min {k n : ℕ} (hkn : k ≤ n) :
    Reductions.hStar k n = Reductions.hStar (min k (n - k)) n := by
  rcases le_total k (n - k) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact Reductions.hStar_symm hkn

/-- **(4), one reduced pair, with the roots.** For `2 ≤ k`, `2k ≤ n`, `(k, n) ≠ (2, 4)`: if (G)
holds for `(k, n)` (needed only when `k ≥ 3`; at `k = 2` it is proved by `condG_two`), then
`hStar k n`, read over `ℝ`, has degree `D = n - ⌈n/k⌉` and exactly `D` roots, distinct, negative
and simple; it splits over `ℝ`; every complex root is a negative real. -/
theorem reduced_pair {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hne : (k, n) ≠ (2, 4))
    (hG : 3 ≤ k → CondG k n) :
    SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / k⌉₊) := by
  have hG' : CondG k n := by
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      have h4 : n ≠ 4 := fun h4 => hne (by rw [h4])
      exact condG_two (by omega)
    · exact hG h
  rw [hStar_eq_numerator (by omega) (by omega)]
  refine roots_of_eval_signs hk hkn fun j hj hjD => ?_
  have h := hG' j hj hjD
  rwa [hStar_eq_numerator (by omega) (by omega)] at h

/-- Real-rootedness for `2k ≤ n`, from (G) at `(k, n)` when `k ≥ 3`. Ranks `0` and `1` give
`hStar = 1`; `(2, 4)` gives `(1 + X)^2`; the rest is `reduced_pair`. -/
theorem realRooted_of_le_half {k n : ℕ} (hkn : 2 * k ≤ n) (hG : 3 ≤ k → CondG k n) :
    Reductions.realRooted (Reductions.hStar k n) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact Reductions.realRooted_hStar_of_min_le_one (by omega) (by omega)
  · by_cases hne : (k, n) = (2, 4)
    · rw [Prod.mk.injEq] at hne
      obtain ⟨rfl, rfl⟩ := hne
      exact Reductions.realRooted_hStar_two_four
    · exact (reduced_pair hk hkn hne hG).splits

/-- **(4) One pair.** For `k ≤ n`: if (G) holds for the reduced pair `(min k (n - k), n)` (needed
only when `min k (n - k) ≥ 3`), then `hStar k n` is real-rooted. No hypothesis is needed when the
reduced rank is at most `2`: ranks `0`, `1`, `n - 1`, `n` give `1`, rank two is proved for
`n ≥ 5`, and `(2, 4)` gives `(1 + X)^2`. -/
theorem hStar_realRooted_of_pair {k n : ℕ} (hkn : k ≤ n)
    (hG : 3 ≤ min k (n - k) → CondG (min k (n - k)) n) :
    Reductions.realRooted (Reductions.hStar k n) := by
  rw [hStar_eq_hStar_min hkn]
  exact realRooted_of_le_half (by omega) hG

/-- **(4) One `n`.** If (G) holds for every `(k, n)` with `3 ≤ k` and `2k ≤ n` (this `n` only),
then `hStar k n` is real-rooted for every `k ≤ n`. -/
theorem hStar_realRooted_of_n {n : ℕ} (hG : ∀ k, 3 ≤ k → 2 * k ≤ n → CondG k n) {k : ℕ}
    (hkn : k ≤ n) : Reductions.realRooted (Reductions.hStar k n) :=
  hStar_realRooted_of_pair hkn fun h => hG _ h (by omega)

/-- **(4) One pair, with the roots, for any `k`.** Let `k' = min k (n - k)` be the reduced rank,
with `2 ≤ k'` and `(k', n) ≠ (2, 4)`. If (G) holds for `(k', n)` (needed only when `k' ≥ 3`), then
`hStar k n`, read over `ℝ`, has degree `n - ⌈n/k'⌉` and exactly that many roots, distinct,
negative and simple, and every complex root is a negative real. -/
theorem pair_roots {k n : ℕ} (hk : 2 ≤ min k (n - k)) (hne : (min k (n - k), n) ≠ (2, 4))
    (hG : 3 ≤ min k (n - k) → CondG (min k (n - k)) n) :
    SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
      (n - ⌈(n : ℝ) / (min k (n - k) : ℕ)⌉₊) := by
  rw [hStar_eq_hStar_min (by omega)]
  exact reduced_pair hk (by omega) hne hG

/-- A real-rooted nonzero integer polynomial has only real complex roots. -/
theorem complex_roots_real {p : ℤ[X]} (hp : Reductions.realRooted p) (hp0 : p ≠ 0) (w : ℂ)
    (hw : (p.map (Int.castRingHom ℂ)).IsRoot w) :
    ∃ r : ℝ, (p.map (Int.castRingHom ℝ)).IsRoot r ∧ w = r := by
  have hs : (p.map (Int.castRingHom ℝ)).Splits := hp
  have hq0 : p.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp0
  have hpc : p.map (Int.castRingHom ℂ) = (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℝ ℂ).comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
  have hmap : ((p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots =
      (p.map (Int.castRingHom ℝ)).roots.map (algebraMap ℝ ℂ) :=
    hs.roots_map_of_injective (RingHom.injective _)
  have hm0 : (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hq0
  rw [hpc] at hw
  have hw' : w ∈ ((p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots :=
    (mem_roots hm0).mpr hw
  rw [hmap, Multiset.mem_map] at hw'
  obtain ⟨r, hr, rfl⟩ := hw'
  exact ⟨r, (mem_roots hq0).mp hr, rfl⟩

/-- `hStar k n` is not the zero polynomial, for `k ≤ n` (its constant term is `1`). -/
theorem hStar_ne_zero {k n : ℕ} (hkn : k ≤ n) : Reductions.hStar k n ≠ 0 := by
  rw [Reductions.hStar]
  split_ifs with h
  · exact one_ne_zero
  · intro h0
    have h1 := Numerator.numerator_coeff_zero (k := k) (n := n) (by omega) hkn
    rw [h0, Polynomial.coeff_zero] at h1
    exact zero_ne_one h1

/-- **(3) The top-level theorem.** Assume condition (G) for every pair `(k, n)` with `3 ≤ k` and
`2k ≤ n`: at every grid index `1 ≤ j < D = n - ⌈n/k⌉`,
`0 < (-1)^j · hStar_{k,n}(-(gridR k n j)^k)`. Then
* for all naturals `k ≤ n`, the h*-polynomial `hStar k n` of the hypersimplex `Δ(k,n)` is
  real-rooted, and every complex root of it is real;
* for every pair `2 ≤ k`, `2k ≤ n`, `(k, n) ≠ (2, 4)`, `hStar k n` has degree `D` and exactly `D`
  roots, distinct, negative and simple, and every complex root is a negative real.

Rank two needs no hypothesis (`condG_two`), `(2, 4)` is the stated exception (`hStar 2 4 =
(1 + X)^2`), ranks `0`, `1`, `n - 1`, `n` give `hStar = 1`, and `k > n/2` reduces to `n - k` by the
reflection `x_i ↦ 1 - x_i` (`Reductions`). -/
theorem main_theorem
    (hG : ∀ k n : ℕ, 3 ≤ k → 2 * k ≤ n → ∀ j : ℕ, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j *
        ((Reductions.hStar k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))) :
    (∀ k n : ℕ, k ≤ n → Reductions.realRooted (Reductions.hStar k n)) ∧
    (∀ k n : ℕ, k ≤ n → ∀ w : ℂ, ((Reductions.hStar k n).map (Int.castRingHom ℂ)).IsRoot w →
      ∃ r : ℝ, ((Reductions.hStar k n).map (Int.castRingHom ℝ)).IsRoot r ∧ w = r) ∧
    (∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
        (n - ⌈(n : ℝ) / k⌉₊)) := by
  have hR : ∀ k n : ℕ, k ≤ n → Reductions.realRooted (Reductions.hStar k n) :=
    fun k n hkn => hStar_realRooted_of_n (fun k' hk' hkn' => hG k' n hk' hkn') hkn
  exact ⟨hR, fun k n hkn => complex_roots_real (hR k n hkn) (hStar_ne_zero hkn),
    fun k n hk hkn hne => reduced_pair hk hkn hne fun h => hG k n h hkn⟩

/-! ## (5) What `hStar` is -/

/-- **(5) The h*-polynomial from the polytope.** For `k ≤ n`, as power series over `ℤ`,
`hStar k n = (1 - X)^(d + 1) · Σ_t #(ℤ^n ∩ t Δ(k,n)) X^t`, where `d` is the dimension of the
affine span of `Δ(k,n)` (`n - 1` for `0 < k < n`, `0` for `k = 0` or `k = n`); and `hStar k n` is
not the zero polynomial. -/
theorem hStar_spec {k n : ℕ} (hkn : k ≤ n) :
    (Reductions.hStar k n : PowerSeries ℤ) =
        (1 - PowerSeries.X) ^
            (Module.finrank ℝ (vectorSpan ℝ (LatticeCount.hypersimplex k n)) + 1) *
          PowerSeries.mk (fun t : ℕ =>
            ({b : Fin n → ℤ |
              (fun i => (b i : ℝ)) ∈ (t : ℝ) • LatticeCount.hypersimplex k n}.ncard : ℤ)) ∧
      Reductions.hStar k n ≠ 0 := by
  have h := Reductions.hStar_eq_latticePoints hkn
  rw [Reductions.dimH_eq_finrank hkn] at h
  exact ⟨h, hStar_ne_zero hkn⟩

/-- **(5) The identity determines `hStar`.** Any integer polynomial `p` with
`p = (1 - X)^(d + 1) · Σ_t #(ℤ^n ∩ t Δ(k,n)) X^t` as power series is `hStar k n`. -/
theorem hStar_unique_spec {k n : ℕ} (hkn : k ≤ n) (p : ℤ[X])
    (hp : (p : PowerSeries ℤ) =
      (1 - PowerSeries.X) ^ (Module.finrank ℝ (vectorSpan ℝ (LatticeCount.hypersimplex k n)) + 1) *
        PowerSeries.mk (fun t : ℕ =>
          ({b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • LatticeCount.hypersimplex k n}.ncard :
            ℤ))) :
    p = Reductions.hStar k n :=
  Polynomial.coe_inj.mp (hp.trans (hStar_spec hkn).1.symm)

/-! ## (6) A worked instance with no hypothesis -/

/-- **(6)** `hStar 2 5 = 1 + 5X + 5X^2`; it is real-rooted, and over `ℝ` it has degree `2` and
exactly `2` roots, distinct, negative and simple, through `reduced_pair` (the machinery of (3) at
rank two, where (G) is proved by `condG_two`). -/
theorem hStar_two_five :
    Reductions.hStar 2 5 = 1 + 5 * X + 5 * X ^ 2 ∧
      Reductions.realRooted (Reductions.hStar 2 5) ∧
      SimpleNegativeRoots ((Reductions.hStar 2 5).map (Int.castRingHom ℝ)) 2 := by
  have h := reduced_pair (k := 2) (n := 5) (by norm_num) (by norm_num) (by decide)
    (fun h => absurd h (by norm_num))
  have hD : (5 : ℕ) - ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 2 := Assembly.degD_two_five
  rw [hD] at h
  refine ⟨?_, h.splits, h⟩
  rw [hStar_eq_numerator (by norm_num) (by norm_num), Reductions.numerator_two_five]

/-! ## A check at rank three: (G) proved exactly at `(k, n) = (3, 6)`

This is not part of the argument. It shows that the hypothesis of (3) can be met at rank three
with the sign convention used here, and runs the pair-by-pair theorems of (4) on it. At `(3, 6)`:
`c = 2`, `D = 4`, the radii are `r_1 = sin(π/6)/sin(π/2) = 1/2`, `r_2 = sin(π/3)/sin(2π/3) = 1`,
`r_3 = sin(π/2)/sin(5π/6) = 2`, the nodes are `1/8, 1, 8`, and
`(-1)^j H(-x_j) = 879/4096, 10, 879`. -/

/-- The numerator at `(3, 6)`: `1 + 14X + 36X^2 + 14X^3 + X^4`. -/
theorem numerator_three_six :
    Numerator.numerator 3 6 = 1 + 14 * X + 36 * X ^ 2 + 14 * X ^ 3 + X ^ 4 := by
  have hE0 : E 3 6 0 = 1 := by decide
  have hE1 : E 3 6 1 = 20 := by decide
  have hE2 : E 3 6 2 = 141 := by decide
  have hE3 : E 3 6 3 = 580 := by decide
  have hE4 : E 3 6 4 = 1751 := by decide
  have hE5 : E 3 6 5 = 4332 := by decide
  have hpow : ((1 - PowerSeries.X) ^ 6 * PowerSeries.mk (fun t => E 3 6 t) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) *
        ((1 - PowerSeries.X) * ((1 - PowerSeries.X) * PowerSeries.mk (fun t => E 3 6 t)))))) := by
    ring
  ext i
  rw [Numerator.numerator, PowerSeries.coeff_trunc, hpow]
  rcases i with _ | _ | _ | _ | _ | _ | i
  · simp [Numerator.coeff_one_sub_X_mul, hE0]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, Polynomial.coeff_one, coeff_X_pow, coeff_X]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, coeff_X_pow, coeff_X, Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, hE4, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, hE4, hE5, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · rw [if_neg (by omega)]
    simp [coeff_X_pow, coeff_X, Polynomial.coeff_one]

theorem ceil_six_three : ⌈((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem gridR_three_six_one : gridR 3 6 1 = 1 / 2 := by
  rw [gridR]
  have e1 : ((1 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 := by push_cast; ring
  have e2 : (((1 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * Real.pi / ((6 : ℕ) : ℝ) =
      Real.pi / 2 := by push_cast; ring
  rw [e1, e2, Real.sin_pi_div_six, Real.sin_pi_div_two, div_one]

theorem gridR_three_six_two : gridR 3 6 2 = 1 := by
  rw [gridR]
  have e1 : ((2 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 := by push_cast; ring
  have e2 : (((2 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * Real.pi / ((6 : ℕ) : ℝ) =
      Real.pi - Real.pi / 3 := by push_cast; ring
  rw [e1, e2, Real.sin_pi_sub, div_self]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

theorem gridR_three_six_three : gridR 3 6 3 = 2 := by
  rw [gridR]
  have e1 : ((3 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  have e2 : (((3 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * Real.pi / ((6 : ℕ) : ℝ) =
      Real.pi - Real.pi / 6 := by push_cast; ring
  rw [e1, e2, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_two]
  norm_num

/-- **(G) at `(3, 6)`, proved.** -/
theorem condG_three_six : CondG 3 6 := by
  intro j hj hjD
  rw [ceil_six_three] at hjD
  have hH : Reductions.hStar 3 6 = 1 + 14 * X + 36 * X ^ 2 + 14 * X ^ 3 + X ^ 4 := by
    rw [Reductions.hStar, if_neg (by decide), numerator_three_six]
  rw [hH]
  interval_cases j
  · rw [gridR_three_six_one]; simp; norm_num
  · rw [gridR_three_six_two]; simp; norm_num
  · rw [gridR_three_six_three]; simp; norm_num

/-- **The check at `(3, 6)`, through (4).** `hStar 3 6 = 1 + 14X + 36X^2 + 14X^3 + X^4`; it is
real-rooted (`hStar_realRooted_of_pair`), and over `ℝ` it has degree `4` and exactly `4` roots,
distinct, negative and simple (`reduced_pair`), with (G) supplied by `condG_three_six`. -/
theorem hStar_three_six :
    Reductions.hStar 3 6 = 1 + 14 * X + 36 * X ^ 2 + 14 * X ^ 3 + X ^ 4 ∧
      Reductions.realRooted (Reductions.hStar 3 6) ∧
      SimpleNegativeRoots ((Reductions.hStar 3 6).map (Int.castRingHom ℝ)) 4 := by
  have h := reduced_pair (k := 3) (n := 6) (by norm_num) (by norm_num) (by decide)
    (fun _ => condG_three_six)
  rw [ceil_six_three] at h
  refine ⟨?_, hStar_realRooted_of_pair (by norm_num) fun _ => condG_three_six, h⟩
  rw [Reductions.hStar, if_neg (by decide), numerator_three_six]

/-- (4) with no hypothesis at a reflected pair: `hStar 5 7 = hStar 2 7` (reduced rank `2`). -/
example : Reductions.realRooted (Reductions.hStar 5 7) :=
  hStar_realRooted_of_pair (by norm_num) fun h => absurd h (by decide)

/-- (3), second part, at a reflected pair through `pair_roots`: `hStar 4 6 = hStar 2 6`. -/
example : SimpleNegativeRoots ((Reductions.hStar 4 6).map (Int.castRingHom ℝ))
    (6 - ⌈((6 : ℕ) : ℝ) / (min 4 (6 - 4) : ℕ)⌉₊) :=
  pair_roots (by decide) (by decide) fun h => absurd h (by decide)

end Hypersimplex.Main

#print axioms Hypersimplex.Main.hypersimplex_eq
#print axioms Hypersimplex.Main.hStar_def
#print axioms Hypersimplex.Main.gridR_def
#print axioms Hypersimplex.Main.S_def
#print axioms Hypersimplex.Main.rootSum_def
#print axioms Hypersimplex.Main.realRooted_iff
#print axioms Hypersimplex.Main.SimpleNegativeRoots.splits
#print axioms Hypersimplex.Main.eval_sign_iff_S_sign
#print axioms Hypersimplex.Main.node_pos
#print axioms Hypersimplex.Main.node_sign_iff
#print axioms Hypersimplex.Main.roots_of_eval_signs
#print axioms Hypersimplex.Main.roots_of_S_signs
#print axioms Hypersimplex.Main.roots_of_rootSum_signs
#print axioms Hypersimplex.Main.roots_of_mass
#print axioms Hypersimplex.Main.roots_of_dominated
#print axioms Hypersimplex.Main.hStar_eq_numerator
#print axioms Hypersimplex.Main.condG_iff_S
#print axioms Hypersimplex.Main.condG_iff_rootSum
#print axioms Hypersimplex.Main.condG_two
#print axioms Hypersimplex.Main.not_condG_two_four
#print axioms Hypersimplex.Main.hStar_eq_hStar_min
#print axioms Hypersimplex.Main.reduced_pair
#print axioms Hypersimplex.Main.realRooted_of_le_half
#print axioms Hypersimplex.Main.hStar_realRooted_of_pair
#print axioms Hypersimplex.Main.hStar_realRooted_of_n
#print axioms Hypersimplex.Main.pair_roots
#print axioms Hypersimplex.Main.complex_roots_real
#print axioms Hypersimplex.Main.hStar_ne_zero
#print axioms Hypersimplex.Main.main_theorem
#print axioms Hypersimplex.Main.hStar_spec
#print axioms Hypersimplex.Main.hStar_unique_spec
#print axioms Hypersimplex.Main.hStar_two_five
#print axioms Hypersimplex.Main.numerator_three_six
#print axioms Hypersimplex.Main.ceil_six_three
#print axioms Hypersimplex.Main.gridR_three_six_one
#print axioms Hypersimplex.Main.gridR_three_six_two
#print axioms Hypersimplex.Main.gridR_three_six_three
#print axioms Hypersimplex.Main.condG_three_six
#print axioms Hypersimplex.Main.hStar_three_six
