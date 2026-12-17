import Mathlib
import Hypersimplex.RankTwo
import Hypersimplex.FormulaFAll
import Hypersimplex.Numerator
import Hypersimplex.GridSign
import Hypersimplex.Criterion

/-!
# Rank two, end to end

This file proves that for `k = 2` and every `n ≥ 5` the numerator of the hypersimplex `Δ(2,n)` has
exactly `D = n / 2` roots, all real, negative, distinct and simple, and that it splits over the
reals. It also treats the exception `n = 4`, where the numerator is `(1 + x)^2`.

It corresponds to `PROOF-6.md`, chapter 8, lines 1453 to 1466 (the
paragraph "For k=2 write theta=j*pi/n ..."), with the notation and the criterion of chapter 1
(lines 33 to 113: formula (F) at lines 50 to 60, the sine grid at lines 69 to 73, condition (G) at
lines 93 to 95, the root count at lines 110 to 113), and chapter 10, lines 1739 to 1760 (the
exceptional pair `(n, k) = (4, 2)`, line 1753).

What is proved, in plain words.

* (a) `rootSum_two`: at `k = 2` the root expression of (F) is the three-term expression `F2` of
  `RankTwo.lean`, for every `n` and every real `x > 0`: section `q = 0` has the two roots
  `± i √x` of `v^2 = -x`, section `q = 1` the single root `v = -x`.
* (b) `gridRadius_eq_gridR`, `gridPoint_eq`, `gridD_eq`: the grid of `RankTwo.lean`
  (`gridRadius n k j`, `gridPoint n k j`, `gridD n k`) is the grid of `GridSign.lean`
  (`gridR k n j`, `gridR k n j ^ k`, `n - ⌈n/2⌉`). `D_two`: `n - ⌈n/2⌉ = n / 2`.
* (c) `rank_two_sign`: condition (G) at rank two for the actual numerator: with
  `H2 = (Numerator.numerator 2 n)` read over `ℝ`, for `n ≥ 5` and `1 ≤ j < D`,
  `0 < (-1)^j S(H2, n, (gridR 2 n j)^2)`, a statement about real numbers.
  `grid_strictMonoOn`: the nodes `x_j = (gridR 2 n j)^2` strictly increase on `1 ≤ j < D`.
* (d) `numerator_two_eq`: for `n ≥ 2`, `numerator 2 n = Σ_{d ≤ n/2} C(n,2d) X^d - n X` as integer
  polynomials (`numTwo n`). The proof compares values: by (a) and formula (F) for every `x > 0`
  (`FormulaFAll.rootSum_eq_S`), `H2(-x)/(1+x)^n = F2(n, x)`, and
  `(1+x)^n F2(n, x) = ½((1+i√x)^n + (1-i√x)^n) + n x = Σ_d C(n,2d) (-x)^d + n x`; two polynomials
  that agree on all negative reals are equal. `numerator_two_natDegree`: for `n ≥ 4` the degree
  is `n / 2 = n - ⌈n/2⌉`; `numerator_two_leadingCoeff`: the leading coefficient is `1` for even
  `n` and `n` for odd `n`, positive in both cases.
* (e) `rank_two_real_rooted` (main theorem, unconditional): for every `n ≥ 5`, `H2` has degree
  `n / 2` and exactly `n / 2` roots, distinct, negative and simple; it splits over `ℝ`; its complex
  roots are its real roots, so every complex root is a negative real. This is
  `Criterion.real_rooted_of_grid_signs` with (c), (d) and the node ordering.
* (f) `rank_two_exception`: `numerator 2 4 = (1 + X)^2`; over `ℝ` it splits, its roots are `-1`
  twice (multiset `{-1, -1}`, root multiplicity `2`, not distinct), the only grid node is
  `x_1 = (gridR 2 4 1)^2 = 1`, and there `S(1) = 0`, so condition (G) fails.
-/

namespace Hypersimplex.RankTwoMain

open Hypersimplex Polynomial Finset

/-! ## (a) The root expression of (F) at `k = 2` -/

/-- (a) For every `n` and real `x > 0`, the root expression of (F) at `k = 2` is `F2 n x`:
section `q = 0` has the roots `± i √x` of `v^2 = -x` (weight `C(n,0)/2`), section `q = 1` the
single root `v = -x` of `v^1 = -x` (weight `-C(n,1)/1`). The unit allowed `n ≥ 1`; no hypothesis
on `n` is needed. -/
theorem rootSum_two (n : ℕ) {x : ℝ} (hx : 0 < x) : FormulaFAll.rootSum 2 n x = F2 n x := by
  unfold F2
  set w : ℝ := Real.sqrt x with hwdef
  have hw : 0 < w := Real.sqrt_pos.2 hx
  have hwx : w ^ 2 = x := Real.sq_sqrt hx.le
  set a : ℂ := (w : ℂ) * Complex.I with hadef
  have hroots : nthRootsFinset 2 (-(x : ℂ)) = {a, -a} := by
    rw [show (-(x : ℂ)) = (w : ℂ) ^ 2 * (-1) by rw [← hwx]; push_cast; ring,
      FormulaFAll.nthRootsFinset_pow_mul (by norm_num) (by exact_mod_cast hw.ne'),
      FormulaFAll.nthRootsFinset_two_neg_one]
    simp [hadef]
  have hane : a ≠ -a := by
    intro h
    have : a = 0 := by linear_combination h / 2
    rw [hadef] at this
    simp [hw.ne'] at this
  rw [FormulaFAll.rootSum, sum_range_succ, sum_range_succ, sum_range_zero, hroots,
    FormulaFAll.nthRootsFinset_one_eq, sum_pair hane, sum_singleton]
  simp only [zpow_neg, zpow_natCast, hadef]
  norm_num
  ring

/-! ## (b) The two definitions of the grid agree -/

/-- (b) `RankTwo.gridRadius n k j` and `GridSign.gridR k n j` are the same number (for every `k`,
in particular `k = 2`). -/
theorem gridRadius_eq_gridR (n k j : ℕ) : gridRadius n k j = gridR k n j := rfl

/-- (b) `RankTwo.gridPoint n k j = (gridR k n j)^k`; at `k = 2`, `gridPoint n 2 j = (gridR 2 n j)^2`. -/
theorem gridPoint_eq (n k j : ℕ) : gridPoint n k j = gridR k n j ^ k := rfl

/-- (b) `RankTwo.gridD n 2 = n - ⌈n/2⌉`. -/
theorem gridD_eq (n : ℕ) : gridD n 2 = n - ⌈(n : ℝ) / 2⌉₊ := by
  unfold gridD; norm_num

/-- `D = n - ⌈n/2⌉ = n / 2` (natural division). -/
theorem D_two (n : ℕ) : n - ⌈(n : ℝ) / 2⌉₊ = n / 2 := by
  rw [← gridD_eq]; exact gridD_two n

/-! ## (c) Condition (G) at rank two for the actual numerator -/

/-- The numerator of `Δ(2,n)`, read over `ℝ`: `H2 n = (Numerator.numerator 2 n).map (Int.castRingHom ℝ)`
(a reducible abbreviation, so statements below are literally about this polynomial). -/
noncomputable abbrev H2 (n : ℕ) : ℝ[X] := (Numerator.numerator 2 n).map (Int.castRingHom ℝ)

/-- The series hypothesis of `FormulaFAll.rootSum_eq` for `H2`, from `Numerator.series_eq_S`. -/
theorem series_two {n : ℕ} (hn : 2 ≤ n) : ∀ x : ℝ, 0 < x → x < 1 →
    ∑' t : ℕ, (E 2 n t : ℝ) * (-x) ^ t = (H2 n).eval (-x) / (1 + x) ^ n :=
  fun _ h0 h1 => Numerator.series_eq_S (by norm_num) hn h0 h1

/-- (a) with formula (F) for every `x > 0`: `F2 n x = S(H2, n, x)` for `n ≥ 2` and `x > 0`. -/
theorem F2_eq_S {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    F2 n x = ((Criterion.S (H2 n) n x : ℝ) : ℂ) := by
  rw [← rootSum_two n hx]
  exact FormulaFAll.rootSum_eq_S (by norm_num) hn _ (series_two hn) hx

open ComplexOrder in
/-- (c) **Condition (G) at rank two.** For `n ≥ 5` and every grid index `1 ≤ j < D`,
`D = n - ⌈n/2⌉`: `0 < (-1)^j S(H2, n, (gridR 2 n j)^2)` (real numbers), where `H2` is the actual
numerator `Numerator.numerator 2 n` read over `ℝ`. From (a), `RankTwo.rank_two_grid_sign`,
`FormulaFAll.rootSum_eq_S` and `Numerator.series_eq_S`. -/
theorem rank_two_sign (n : ℕ) (hn : 5 ≤ n) (j : ℕ) (hj1 : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / 2⌉₊) :
    0 < (-1 : ℝ) ^ j * Criterion.S ((Numerator.numerator 2 n).map (Int.castRingHom ℝ)) n
      ((gridR 2 n j) ^ 2) := by
  rw [D_two] at hjD
  have hjk : j * 2 + n < n * 2 := by omega
  have hpos : 0 < gridR 2 n j ^ 2 := pow_pos (gridR_pos hj1 hjk) 2
  have hsign := rank_two_grid_sign n j hn hj1 (by rw [gridD_two]; omega)
  rw [gridPoint_eq, F2_eq_S (by omega) hpos] at hsign
  have e : (-1 : ℂ) ^ j * ((Criterion.S (H2 n) n (gridR 2 n j ^ 2) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ j * Criterion.S (H2 n) n (gridR 2 n j ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e] at hsign
  exact Complex.zero_lt_real.1 hsign

/-- The node ordering: `x_j = (gridR 2 n j)^2` strictly increases on `1 ≤ j < D`,
`D = n - ⌈n/2⌉` (from `GridSign.gridR_lt_of_lt` and `GridSign.gridR_pos`). -/
theorem grid_strictMonoOn (n : ℕ) :
    StrictMonoOn (fun j => gridR 2 n j ^ 2) (Set.Ico 1 (n - ⌈(n : ℝ) / 2⌉₊)) := by
  rw [D_two]
  intro a ha b hb hab
  simp only [Set.mem_Ico] at ha hb
  have hbk : b * 2 + n < n * 2 := by omega
  have hak : a * 2 + n < n * 2 := by omega
  exact pow_lt_pow_left₀ (gridR_lt_of_lt ha.1 hab hbk) (gridR_pos ha.1 hak).le (by norm_num)

/-! ## (d) The explicit numerator at rank two -/

/-- Summing the even terms of a range: `Σ_{m ≤ N, m even} f m = Σ_{d ≤ N/2} f (2d)`. -/
theorem sum_range_even {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ m ∈ range (N + 1), (if Even m then f m else 0) = ∑ d ∈ range (N / 2 + 1), f (2 * d) := by
  rw [← Finset.sum_filter]
  have : (range (N + 1)).filter Even = (range (N / 2 + 1)).image (fun d => 2 * d) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, Nat.even_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨m / 2, by omega, by omega⟩
    · rintro ⟨d, hd, rfl⟩; omega
  rw [this, sum_image (fun a _ b _ h => by omega)]

/-- The even part of the binomial expansion:
`(1 + w)^n + (1 - w)^n = 2 Σ_{d ≤ n/2} C(n,2d) (w^2)^d`. -/
theorem add_pow_add_sub_pow {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    (1 + w) ^ n + (1 - w) ^ n =
      2 * ∑ d ∈ range (n / 2 + 1), (n.choose (2 * d) : R) * (w ^ 2) ^ d := by
  rw [add_comm (1 : R) w, sub_eq_neg_add, add_pow, add_pow, ← sum_add_distrib, mul_sum]
  have h : ∀ m, w ^ m * 1 ^ (n - m) * (n.choose m : R) + (-w) ^ m * 1 ^ (n - m) * (n.choose m : R)
      = if Even m then 2 * ((n.choose m : R) * w ^ m) else 0 := by
    intro m
    split_ifs with hm
    · rw [hm.neg_pow]; ring
    · rw [(Nat.not_even_iff_odd.1 hm).neg_pow]; ring
  rw [sum_congr rfl (fun m _ => h m), sum_range_even]
  apply sum_congr rfl
  intro d _
  rw [pow_mul]

/-- The explicit rank-two numerator `Σ_{d ≤ n/2} C(n,2d) X^d - n X` over `ℤ`. -/
noncomputable def numTwo (n : ℕ) : ℤ[X] :=
  ∑ d ∈ range (n / 2 + 1), C ((n.choose (2 * d) : ℤ)) * X ^ d - C (n : ℤ) * X

theorem numTwo_eval_real (n : ℕ) (y : ℝ) :
    ((numTwo n).map (Int.castRingHom ℝ)).eval y =
      ∑ d ∈ range (n / 2 + 1), (n.choose (2 * d) : ℝ) * y ^ d - n * y := by
  simp [numTwo, Polynomial.map_sum, eval_finsetSum]

/-- `(1+x)^n F2(n, x) = Σ_d C(n,2d) (-x)^d + n x` for `x ≥ 0`, i.e.
`F2 n x = numTwo(-x)/(1+x)^n`: the pair `±i√x` gives `½((1+i√x)^n + (1-i√x)^n)/(1+x)^n`, since
`(1 - i√x)(1 + i√x) = 1 + x`. -/
theorem F2_eq_numTwo (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    F2 n x = ((((numTwo n).map (Int.castRingHom ℝ)).eval (-x) / (1 + x) ^ n : ℝ) : ℂ) := by
  rw [numTwo_eval_real]
  unfold F2
  set w : ℂ := Complex.I * (Real.sqrt x : ℂ) with hwdef
  have hw2 : w ^ 2 = -(x : ℂ) := by
    rw [hwdef, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx]; ring
  have hprod : (1 + (x : ℂ)) = (1 - w) * (1 + w) := by
    linear_combination hw2
  have h1x : (1 + (x : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + x := by linarith
    exact_mod_cast this.ne'
  have hu : (1 - w) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; exact h1x hprod
  have hv : (1 + w) ≠ 0 := by
    intro h; rw [h, mul_zero] at hprod; exact h1x hprod
  have heven := add_pow_add_sub_pow w n
  rw [hw2] at heven
  push_cast
  have hsum : ∑ d ∈ range (n / 2 + 1), (n.choose (2 * d) : ℂ) * (-(x : ℂ)) ^ d =
      ((1 + w) ^ n + (1 - w) ^ n) / 2 := by rw [heven]; ring
  rw [hsum, hprod, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have e1 : ((1 - w) ^ n)⁻¹ = (1 + w) ^ n / ((1 - w) * (1 + w)) ^ n := by
    rw [mul_pow]; field_simp
  have e2 : ((1 + w) ^ n)⁻¹ = (1 - w) ^ n / ((1 - w) * (1 + w)) ^ n := by
    rw [mul_pow]; field_simp
  rw [e1, e2]
  ring

/-- (d) **The explicit numerator at rank two.** For `n ≥ 2`,
`numerator 2 n = Σ_{d ∈ range (n/2 + 1)} C(n,2d) X^d - n X` as integer polynomials. -/
theorem numerator_two_eq (n : ℕ) (hn : 2 ≤ n) :
    Numerator.numerator 2 n =
      ∑ d ∈ range (n / 2 + 1), C ((n.choose (2 * d) : ℤ)) * X ^ d - C (n : ℤ) * X := by
  show Numerator.numerator 2 n = numTwo n
  apply Polynomial.map_injective (Int.castRingHom ℝ) (RingHom.injective_int _)
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.Iio_infinite (0 : ℝ))
  intro y hy
  simp only [Set.mem_Iio] at hy
  simp only [Set.mem_ofPred_eq]
  have hx : 0 < -y := by linarith
  have h1 := F2_eq_S hn hx
  rw [F2_eq_numTwo n hx.le] at h1
  have h2 : ((numTwo n).map (Int.castRingHom ℝ)).eval (-(-y)) / (1 + -y) ^ n =
      Criterion.S (H2 n) n (-y) := by exact_mod_cast h1
  unfold Criterion.S at h2
  rw [neg_neg] at h2
  have hpos : (0 : ℝ) < (1 + -y) ^ n := pow_pos (by linarith) n
  exact ((div_left_inj' hpos.ne').1 h2).symm

/-- The coefficients of `numTwo n`. -/
theorem numTwo_coeff (n i : ℕ) : (numTwo n).coeff i =
    (if i < n / 2 + 1 then (n.choose (2 * i) : ℤ) else 0) - (if i = 1 then (n : ℤ) else 0) := by
  simp only [numTwo, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C_mul_X]
  rw [sum_ite_eq]
  simp [mem_range]

theorem numTwo_natDegree (n : ℕ) (hn : 4 ≤ n) : (numTwo n).natDegree = n / 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [numTwo_coeff, if_neg (by omega), if_neg (by omega)]
    simp
  · rw [numTwo_coeff, if_pos (by omega), if_neg (by omega), sub_zero]
    exact_mod_cast (Nat.choose_pos (by omega : 2 * (n / 2) ≤ n)).ne'

theorem numTwo_leadingCoeff (n : ℕ) (hn : 4 ≤ n) :
    (numTwo n).leadingCoeff = (n.choose (2 * (n / 2)) : ℤ) := by
  rw [leadingCoeff, numTwo_natDegree n hn, numTwo_coeff, if_pos (by omega), if_neg (by omega),
    sub_zero]

/-- `C(n, 2⌊n/2⌋)` is `1` for even `n` and `n` for odd `n`. -/
theorem choose_two_mul_half (n : ℕ) : n.choose (2 * (n / 2)) = if Even n then 1 else n := by
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
  · rw [if_pos (even_two_mul a), show 2 * (2 * a / 2) = 2 * a by omega, Nat.choose_self]
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one a)),
      show 2 * ((2 * a + 1) / 2) = 2 * a by omega, Nat.choose_succ_self_right]

/-- (d) For `n ≥ 4` the numerator has degree `n / 2 = n - ⌈n/2⌉` (exactly `D`). -/
theorem numerator_two_natDegree (n : ℕ) (hn : 4 ≤ n) :
    (Numerator.numerator 2 n).natDegree = n / 2 ∧ n / 2 = n - ⌈(n : ℝ) / 2⌉₊ := by
  refine ⟨?_, (D_two n).symm⟩
  rw [numerator_two_eq n (by omega)]
  exact numTwo_natDegree n hn

/-- (d) For `n ≥ 4` the leading coefficient of the numerator is `1` if `n` is even and `n` if `n`
is odd; it is positive in both cases. -/
theorem numerator_two_leadingCoeff (n : ℕ) (hn : 4 ≤ n) :
    (Numerator.numerator 2 n).leadingCoeff = (if Even n then 1 else (n : ℤ)) ∧
      0 < (Numerator.numerator 2 n).leadingCoeff := by
  rw [numerator_two_eq n (by omega)]
  show (numTwo n).leadingCoeff = _ ∧ 0 < (numTwo n).leadingCoeff
  rw [numTwo_leadingCoeff n hn, choose_two_mul_half]
  split_ifs <;> constructor <;> push_cast <;> first | rfl | omega

/-! ## (e) The rank-two theorem -/

/-- (e) **Rank two, unconditional.** For every `n ≥ 5`, the numerator `H2` of `Δ(2,n)` (read over
`ℝ`) has degree `D = n / 2`, exactly `D` roots, which are distinct (`Nodup`), negative and simple
(root multiplicity `1`); it splits over `ℝ`; its complex roots are exactly its real roots, so
every complex root of `H2` is a negative real number. -/
theorem rank_two_real_rooted (n : ℕ) (hn : 5 ≤ n) :
    (H2 n).natDegree = n / 2 ∧
      Multiset.card (H2 n).roots = n / 2 ∧
      (H2 n).roots.Nodup ∧
      (∀ r ∈ (H2 n).roots, r < 0) ∧
      (∀ r ∈ (H2 n).roots, (H2 n).rootMultiplicity r = 1) ∧
      (H2 n).Splits ∧
      ((H2 n).map (algebraMap ℝ ℂ)).roots = (H2 n).roots.map (algebraMap ℝ ℂ) ∧
      (∀ w : ℂ, ((H2 n).map (algebraMap ℝ ℂ)).IsRoot w →
        ∃ r : ℝ, r < 0 ∧ (H2 n).IsRoot r ∧ w = r) := by
  have hdeg : (H2 n).natDegree = n / 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
    exact (numerator_two_natDegree n (by omega)).1
  have hlc : 0 < (H2 n).leadingCoeff := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast]
    exact_mod_cast (numerator_two_leadingCoeff n (by omega)).2
  have hH0 : 0 < (H2 n).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map,
      Numerator.numerator_coeff_zero (by norm_num) (by omega)]
    simp
  have hx : StrictMonoOn (fun j => gridR 2 n j ^ 2) (Set.Ico 1 (n / 2)) := by
    have := grid_strictMonoOn n
    rwa [D_two] at this
  have hx1 : 1 < n / 2 → 0 < (fun j => gridR 2 n j ^ 2) 1 := fun _ =>
    pow_pos (gridR_pos le_rfl (by omega)) 2
  have hS : ∀ j, 1 ≤ j → j < n / 2 →
      0 < (-1) ^ j * Criterion.S (H2 n) n ((fun j => gridR 2 n j ^ 2) j) := by
    intro j hj1 hjD
    exact rank_two_sign n hn j hj1 (by rw [D_two]; exact hjD)
  exact ⟨hdeg, real_rooted_of_grid_signs (H2 n) (n / 2) hdeg (by omega) hH0 hlc n
    (fun j => gridR 2 n j ^ 2) hx hx1 hS⟩

/-! ## (f) The exception `n = 4` -/

/-- (f) `numerator 2 4 = (1 + X)^2` (from `Numerator.numerator_two_four`). -/
theorem numerator_two_four_sq : Numerator.numerator 2 4 = (1 + X) ^ 2 := by
  rw [Numerator.numerator_two_four]; ring

theorem H2_four : H2 4 = (X - C (-1)) ^ 2 := by
  simp only [H2, numerator_two_four_sq, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, C_neg, C_1]
  ring

theorem gridR_two_four_one : gridR 2 4 1 = 1 := by
  rw [← gridRadius_eq_gridR, gridRadius_two 4 1 (by norm_num)]
  norm_num [Real.tan_pi_div_four]

/-- (f) **The exception `(n, k) = (4, 2)`.** The numerator is `(1 + X)^2`. Over `ℝ` it splits, its
roots are `-1` with multiplicity `2` (the multiset `{-1, -1}`, which has a repeated element). The
grid has `D = 4 - ⌈4/2⌉ = 2`, its only node is `x_1 = (gridR 2 4 1)^2 = 1`, and there
`S(1) = 0`, so condition (G) `(-1)^1 S(x_1) > 0` fails. -/
theorem rank_two_exception :
    Numerator.numerator 2 4 = (1 + X) ^ 2 ∧
      (H2 4).Splits ∧
      (H2 4).roots = {-1, -1} ∧
      (H2 4).rootMultiplicity (-1) = 2 ∧
      ¬ (H2 4).roots.Nodup ∧
      (4 : ℕ) - ⌈((4 : ℕ) : ℝ) / 2⌉₊ = 2 ∧
      gridR 2 4 1 ^ 2 = 1 ∧
      Criterion.S (H2 4) 4 (gridR 2 4 1 ^ 2) = 0 ∧
      ¬ (0 < (-1 : ℝ) ^ 1 * Criterion.S (H2 4) 4 (gridR 2 4 1 ^ 2)) := by
  have hroots : (H2 4).roots = {-1, -1} := by
    rw [H2_four, roots_pow, roots_X_sub_C, two_nsmul, Multiset.singleton_add]
    rfl
  have hS : Criterion.S (H2 4) 4 (gridR 2 4 1 ^ 2) = 0 := by
    rw [gridR_two_four_one, H2_four]
    simp [Criterion.S]
  refine ⟨numerator_two_four_sq, ?_, hroots, ?_, ?_, ?_, ?_, hS, ?_⟩
  · rw [splits_iff_card_roots, hroots, H2_four, natDegree_pow, natDegree_X_sub_C]
    rfl
  · rw [H2_four, rootMultiplicity_X_sub_C_pow]
  · rw [hroots]
    simp
  · rw [D_two]
  · rw [gridR_two_four_one]; norm_num
  · rw [hS]; norm_num

/-! ## Each main theorem at concrete numbers -/

/-- (a) at `n = 6`, `x = 3`. -/
example : FormulaFAll.rootSum 2 6 3 = F2 6 3 := rootSum_two 6 (by norm_num)

/-- (b) at `(n, j) = (7, 3)` and `n = 9`. -/
example : gridRadius 7 2 3 = gridR 2 7 3 := gridRadius_eq_gridR 7 2 3

example : gridPoint 7 2 3 = gridR 2 7 3 ^ 2 := gridPoint_eq 7 2 3

example : gridD 9 2 = 9 - ⌈((9 : ℕ) : ℝ) / 2⌉₊ := gridD_eq 9

example : (9 : ℕ) - ⌈((9 : ℕ) : ℝ) / 2⌉₊ = 4 := D_two 9

/-- (c) at `(n, j) = (8, 3)` (here `x_3 = tan(3π/8)^2 > 1`, beyond the disk of the series). -/
example : 0 < (-1 : ℝ) ^ 3 * Criterion.S ((Numerator.numerator 2 8).map (Int.castRingHom ℝ)) 8
    ((gridR 2 8 3) ^ 2) :=
  rank_two_sign 8 (by norm_num) 3 (by norm_num) (by rw [D_two]; norm_num)

/-- The node ordering at `n = 9`, nodes `1 < 3`. -/
example : gridR 2 9 1 ^ 2 < gridR 2 9 3 ^ 2 :=
  grid_strictMonoOn 9 (by rw [D_two]; norm_num) (by rw [D_two]; norm_num) (by norm_num)

/-- (d) at `n = 5`: `numerator 2 5 = 1 + 5X + 5X^2` (compare the example in `Criterion.lean`). -/
example : Numerator.numerator 2 5 = 1 + 5 * X + 5 * X ^ 2 := by
  rw [numerator_two_eq 5 (by norm_num)]
  simp [sum_range_succ, Nat.choose]
  ring

/-- (d) at `n = 3`: the numerator of the triangle `Δ(2,3)` is `1`. -/
example : Numerator.numerator 2 3 = 1 := by
  rw [numerator_two_eq 3 (by norm_num)]
  simp [sum_range_succ, Nat.choose]

example : (Numerator.numerator 2 9).natDegree = 4 := (numerator_two_natDegree 9 (by norm_num)).1

example : (Numerator.numerator 2 9).leadingCoeff = 9 := by
  rw [(numerator_two_leadingCoeff 9 (by norm_num)).1, if_neg (by decide)]
  rfl

example : (Numerator.numerator 2 10).leadingCoeff = 1 := by
  rw [(numerator_two_leadingCoeff 10 (by norm_num)).1, if_pos (by decide)]

/-- (e) at `n = 7`: three distinct negative roots. -/
example : Multiset.card (H2 7).roots = 3 ∧ (H2 7).roots.Nodup ∧ ∀ r ∈ (H2 7).roots, r < 0 :=
  let h := rank_two_real_rooted 7 (by norm_num)
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- (f) -/
example : (H2 4).roots = {-1, -1} := rank_two_exception.2.2.1

end Hypersimplex.RankTwoMain

#print axioms Hypersimplex.RankTwoMain.rootSum_two
#print axioms Hypersimplex.RankTwoMain.gridRadius_eq_gridR
#print axioms Hypersimplex.RankTwoMain.gridPoint_eq
#print axioms Hypersimplex.RankTwoMain.gridD_eq
#print axioms Hypersimplex.RankTwoMain.D_two
#print axioms Hypersimplex.RankTwoMain.F2_eq_S
#print axioms Hypersimplex.RankTwoMain.rank_two_sign
#print axioms Hypersimplex.RankTwoMain.grid_strictMonoOn
#print axioms Hypersimplex.RankTwoMain.add_pow_add_sub_pow
#print axioms Hypersimplex.RankTwoMain.F2_eq_numTwo
#print axioms Hypersimplex.RankTwoMain.numerator_two_eq
#print axioms Hypersimplex.RankTwoMain.numerator_two_natDegree
#print axioms Hypersimplex.RankTwoMain.numerator_two_leadingCoeff
#print axioms Hypersimplex.RankTwoMain.rank_two_real_rooted
#print axioms Hypersimplex.RankTwoMain.rank_two_exception
