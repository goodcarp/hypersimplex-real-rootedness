import Hypersimplex.RootFilter

/-!
# The lattice count of the hypersimplex, its symmetry, the trivial ranks, the interior count

This file proves the counting facts of `PROOF-6.md`, chapter 1
("Exact grid identities"), lines 37 to 44 and lines 75 to 83, and the reductions of chapter 10,
lines 1745 to 1753.

`capped n t s` is the finite set of vectors `a : Fin n → ℕ` with `a i ≤ t` for every `i` and
`∑ i, a i = s`.

* (1) `card_capped_eq_coeff`: the number of capped vectors is the coefficient of `X ^ s` in
  `(1 + X + ... + X ^ t) ^ n`, over any commutative semiring (in particular over `ℤ` and `ℕ`).
  PROOF-6 lines 43 to 44 ("by recording each coordinate").
* (2) `card_capped_eq_E`: for `1 ≤ k ≤ n`, the number of capped vectors with sum `k t` equals
  the inclusion-exclusion number `E k n t` of `RootFilter.lean`. `ncard_latticePoints` shows that
  these vectors are exactly the integer points of the `t`-th dilate `t • Δ(k,n)` of the
  hypersimplex `Δ(k,n) = {x ∈ [0,1]^n : ∑ x_i = k}` (PROOF-6 lines 37 to 38 and 42 to 44).
* (3) `card_capped_symm`, `card_capped_symm_rank`, `E_symm`: the reflection `a_i ↦ t - a_i`
  identifies sum `k t` with sum `(n - k) t`, so `E k n t = E (n - k) n t` for `1 ≤ k ≤ n - 1`
  (PROOF-6 lines 1751 to 1753: it suffices to take `k ≤ n / 2`).
* (4) The trivial ranks (PROOF-6 lines 1748 to 1752).
  `k = 0`: `card_capped_zero` (one point at every dilation), `one_sub_X_mul_mk_one` and
  `one_sub_X_mul_mk_card_capped_zero` (numerator `1` for the point, which has dimension `0`).
  `k = n`: `card_capped_full`, `E_self`.
  `k = 1`: `card_capped_one` (the count is `C(n + t - 1, n - 1)`), `E_one`,
  `one_sub_X_pow_mul_mk_choose` and `one_sub_X_pow_mul_mk_card_capped_one`
  (`(1 - X)^n` times the count series is `1`: a unimodular simplex has numerator `1`).
  `k = n - 1`: `card_capped_pred`, `E_pred`, by (3).
* (5) The interior count (PROOF-6 lines 75 to 77 and 82 to 83). `interior n t s` is the set of
  `a : Fin n → ℕ` with `1 ≤ a i ≤ t - 1` and `∑ a = s`.
  `card_interior_eq_coeff`: for `t ≥ 2` and `s ≥ n` its size is the coefficient of `X ^ (s - n)`
  in `(1 + X + ... + X ^ (t - 2)) ^ n`; `card_interior_of_lt`: it is `0` when `s < n`.
  For the hypersimplex (`s = k t`): `card_interior_hypersimplex_of_lt` (zero when `k t < n`),
  `card_interior_of_lt_ceil` (zero for `t < m = ⌈n/k⌉`), and `card_interior_pos`
  (positive at `t = m` when `2 ≤ k` and `2 k ≤ n`), with the explicit witness `witness`:
  `k m - n` coordinates equal to `2`, the others `1`; when `m = 2` this forces `n = 2 k`
  (`ceil_eq_two_iff`) and the witness is all ones (`witness_zero`).

Not done here (and not asked of this unit): the reflection `interior count = (-1)^(n-1) E(-dil)`
of PROOF-6 line 78, and the statements about the numerator `H` on lines 84 to 88.
-/

namespace Hypersimplex.LatticeCount

open Hypersimplex Polynomial Finset
open scoped Pointwise

/-! ### (1) Capped vectors and their generating polynomial -/

/-- The capped vectors: `a : Fin n → ℕ` with `a i ≤ t` for every `i` and `∑ i, a i = s`. -/
def capped (n t s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => range (t + 1)).filter (fun a => ∑ i, a i = s)

theorem mem_capped {n t s : ℕ} {a : Fin n → ℕ} :
    a ∈ capped n t s ↔ (∀ i, a i ≤ t) ∧ ∑ i, a i = s := by
  simp [capped, Fintype.mem_piFinset]

/-- (1) Counting by a generating polynomial: the number of `a : Fin n → ℕ` with `a i ≤ t` and
`∑ a i = s` is the coefficient of `X ^ s` in `(1 + X + ... + X ^ t) ^ n`, over any commutative
semiring. -/
theorem card_capped_eq_coeff {R : Type*} [CommSemiring R] (n t s : ℕ) :
    ((capped n t s).card : R) = ((∑ a ∈ range (t + 1), (X : R[X]) ^ a) ^ n).coeff s := by
  have h : (∑ a ∈ range (t + 1), (X : R[X]) ^ a) ^ n
      = ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (t + 1)), (X : R[X]) ^ (∑ i, a i) := by
    rw [← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_pow_eq_pow_sum]
  rw [h, finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [sum_boole, capped]
  congr 2
  ext a
  simp [eq_comm]

/-! ### (2) The lattice count of the hypersimplex -/

/-- (2) For `1 ≤ k ≤ n`, the number of capped vectors with sum `k t` is `E k n t`. -/
theorem card_capped_eq_E {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) :
    ((capped n t (k * t)).card : ℤ) = E k n t := by
  rw [E_eq_coeff hk hkn t, card_capped_eq_coeff]

/-- The hypersimplex `Δ(k,n) = {x ∈ [0,1]^n : ∑ x_i = k}`. -/
def hypersimplex (k n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k}

theorem sum_indicator_lt {n r : ℕ} (hr : r ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < r then (1 : ℝ) else 0) = r := by
  rw [show ∑ i : Fin n, (if (i : ℕ) < r then (1 : ℝ) else 0)
      = ∑ i ∈ range n, (if i < r then (1 : ℝ) else 0) from
    Fin.sum_univ_eq_sum_range (fun i => if i < r then (1 : ℝ) else 0) n]
  obtain ⟨q, rfl⟩ : ∃ q, n = r + q := ⟨n - r, by omega⟩
  rw [sum_range_add, sum_congr rfl (fun i hi => if_pos (mem_range.mp hi)),
    sum_congr rfl (fun i _ => if_neg (by omega : ¬ r + i < r))]
  simp

theorem hypersimplex_nonempty {k n : ℕ} (hkn : k ≤ n) : (hypersimplex k n).Nonempty := by
  refine ⟨fun i => if (i : ℕ) < k then 1 else 0, fun i => ?_, sum_indicator_lt hkn⟩
  dsimp only
  split_ifs <;> norm_num

/-- For `k ≤ n`, the `t`-th dilate `t • Δ(k,n)` is `{y : 0 ≤ y i ≤ t, ∑ y i = k t}`. -/
theorem mem_dilate {k n : ℕ} (hkn : k ≤ n) (t : ℕ) (y : Fin n → ℝ) :
    y ∈ (t : ℝ) • hypersimplex k n ↔ (∀ i, 0 ≤ y i ∧ y i ≤ t) ∧ ∑ i, y i = k * t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.cast_zero, Set.zero_smul_set (hypersimplex_nonempty hkn), Set.mem_zero]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, -⟩
      funext i
      exact le_antisymm (h i).2 (h i).1
  · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht'.ne', hypersimplex, Set.mem_ofPred_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum]
    have hinv : (0 : ℝ) < (t : ℝ)⁻¹ := inv_pos.mpr ht'
    constructor
    · rintro ⟨h, hs⟩
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · exact (mul_nonneg_iff_of_pos_left hinv).mp (h i).1
      · have := (h i).2
        rw [inv_mul_le_iff₀ ht', mul_one] at this
        exact this
      · rw [inv_mul_eq_iff_eq_mul₀ ht'.ne'] at hs
        rw [hs, mul_comm]
    · rintro ⟨h, hs⟩
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · exact mul_nonneg hinv.le (h i).1
      · rw [inv_mul_le_iff₀ ht', mul_one]
        exact (h i).2
      · rw [hs, mul_comm, mul_assoc, mul_inv_cancel₀ ht'.ne', mul_one]

/-- For `k ≤ n`, the integer points of the `t`-th dilate `t • Δ(k,n)` are exactly the capped
vectors with sum `k t` (seen in `ℤ^n`). -/
theorem latticePoints_eq_image {k n : ℕ} (hkn : k ≤ n) (t : ℕ) :
    {b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex k n}
      = (fun a : Fin n → ℕ => fun i => (a i : ℤ)) '' (capped n t (k * t) : Set (Fin n → ℕ)) := by
  ext b
  rw [Set.mem_ofPred_eq, mem_dilate hkn, Set.mem_image]
  constructor
  · rintro ⟨h, hs⟩
    have hb : ∀ i, 0 ≤ b i := fun i => by exact_mod_cast (h i).1
    refine ⟨fun i => (b i).toNat, ?_, ?_⟩
    · rw [mem_coe, mem_capped]
      refine ⟨fun i => ?_, ?_⟩
      · have : b i ≤ t := by exact_mod_cast (h i).2
        omega
      · have hs' : ∑ i, b i = (k * t : ℤ) := by exact_mod_cast hs
        have : ((∑ i, (b i).toNat : ℕ) : ℤ) = ((k * t : ℕ) : ℤ) := by
          push_cast
          rw [← hs']
          exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hb i)
        exact_mod_cast this
    · funext i
      exact Int.toNat_of_nonneg (hb i)
  · rintro ⟨a, ha, rfl⟩
    rw [mem_coe, mem_capped] at ha
    refine ⟨fun i => ⟨by positivity, ?_⟩, ?_⟩
    · have := ha.1 i
      push_cast
      exact_mod_cast this
    · push_cast
      exact_mod_cast ha.2

/-- (2), geometric form: for `k ≤ n` the number of integer points of `t • Δ(k,n)` is the number
of capped vectors with sum `k t`; with `card_capped_eq_E` it is `E k n t` when `1 ≤ k`. -/
theorem ncard_latticePoints {k n : ℕ} (hkn : k ≤ n) (t : ℕ) :
    {b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex k n}.ncard
      = (capped n t (k * t)).card := by
  rw [latticePoints_eq_image hkn, Set.ncard_image_of_injective, Set.ncard_coe_finset]
  intro a a' h
  funext i
  have := congrFun h i
  dsimp only at this
  exact_mod_cast this

/-- (2), geometric form with `E`: for `1 ≤ k ≤ n` the number of integer points of `t • Δ(k,n)`
is `E k n t`. -/
theorem ncard_latticePoints_eq_E {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) :
    ({b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex k n}.ncard : ℤ)
      = E k n t := by
  rw [ncard_latticePoints hkn, card_capped_eq_E hk hkn]

/-! ### (3) Symmetry `a_i ↦ t - a_i` -/

theorem sum_sub_of_le {n t : ℕ} {a : Fin n → ℕ} (ha : ∀ i, a i ≤ t) :
    ∑ i, (t - a i) + ∑ i, a i = n * t := by
  rw [← sum_add_distrib]
  simp [Nat.sub_add_cancel (ha _)]

/-- (3) The reflection `a_i ↦ t - a_i` is a bijection between sum `s` and sum `n t - s`. -/
theorem card_capped_symm {n t s : ℕ} (hs : s ≤ n * t) :
    (capped n t s).card = (capped n t (n * t - s)).card := by
  refine card_nbij' (fun a i => t - a i) (fun a i => t - a i) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_capped] at ha ⊢
    have := sum_sub_of_le ha.1
    refine ⟨fun i => Nat.sub_le _ _, ?_⟩
    dsimp only
    omega
  · intro a ha
    rw [mem_coe, mem_capped] at ha ⊢
    have := sum_sub_of_le ha.1
    refine ⟨fun i => Nat.sub_le _ _, ?_⟩
    dsimp only
    omega
  · intro a ha
    rw [mem_coe, mem_capped] at ha
    funext i
    exact Nat.sub_sub_self (ha.1 i)
  · intro a ha
    rw [mem_coe, mem_capped] at ha
    funext i
    exact Nat.sub_sub_self (ha.1 i)

/-- (3) For `k ≤ n`: the counts at levels `k` and `n - k` agree at every dilation. -/
theorem card_capped_symm_rank {n t k : ℕ} (hkn : k ≤ n) :
    (capped n t (k * t)).card = (capped n t ((n - k) * t)).card := by
  rw [card_capped_symm (Nat.mul_le_mul_right t hkn), Nat.sub_mul]

/-- (3) `E k n t = E (n - k) n t` for `1 ≤ k ≤ n - 1`: the reduction to `k ≤ n / 2`. -/
theorem E_symm {n t k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : E k n t = E (n - k) n t := by
  rw [← card_capped_eq_E hk (by omega), ← card_capped_eq_E (by omega) (by omega),
    card_capped_symm_rank (by omega)]

/-! ### (4) The trivial ranks `k = 0, n, 1, n - 1` -/

/-- (4) `k = 0`: one point at every dilation. -/
theorem card_capped_zero (n t : ℕ) : (capped n t 0).card = 1 := by
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext a
  rw [mem_capped, mem_singleton, sum_eq_zero_iff]
  constructor
  · rintro ⟨-, h⟩
    funext i
    exact h i (mem_univ i)
  · rintro rfl
    simp

/-- (4) `k = 0`: `(1 - X) * (1 + X + X^2 + ...) = 1` over `ℤ`; the point has dimension `0` and
numerator `1`. -/
theorem one_sub_X_mul_mk_one :
    (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (fun _ => 1) = 1 := by
  rw [mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ

/-- (4) `k = 0`, with the count series itself. -/
theorem one_sub_X_mul_mk_card_capped_zero (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (fun t => ((capped n t 0).card : ℤ))
      = 1 := by
  simp_rw [card_capped_zero, Nat.cast_one]
  exact one_sub_X_mul_mk_one

/-- (4) `k = n`: one point at every dilation. -/
theorem card_capped_full (n t : ℕ) : (capped n t (n * t)).card = 1 := by
  rw [card_capped_symm le_rfl, Nat.sub_self, card_capped_zero]

/-- (4) `k = n`: `E n n t = 1`. -/
theorem E_self {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : E n n t = 1 := by
  rw [← card_capped_eq_E hn le_rfl, card_capped_full, Nat.cast_one]

theorem trunc_mk_one (t : ℕ) {R : Type*} [CommRing R] :
    PowerSeries.trunc (t + 1) (PowerSeries.mk 1 : PowerSeries R)
      = ∑ a ∈ range (t + 1), (X : R[X]) ^ a := by
  ext i
  rw [PowerSeries.coeff_trunc, finsetSum_coeff]
  simp_rw [coeff_X_pow]
  simp [mem_range]

/-- (4) `k = 1`, `n ≥ 1`: the count at dilation `t` is `C(n + t - 1, n - 1)`. -/
theorem card_capped_one {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (capped n t t).card = (n + t - 1).choose (n - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have h := card_capped_eq_coeff (R := ℤ) (d + 1) t t
  rw [← trunc_mk_one, ← Polynomial.coeff_coe, Polynomial.coe_pow] at h
  have h2 : PowerSeries.coeff t ((PowerSeries.trunc (t + 1) (PowerSeries.mk 1 : PowerSeries ℤ) :
      PowerSeries ℤ) ^ (d + 1))
        = PowerSeries.coeff t ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1)) := by
    have e := PowerSeries.trunc_trunc_pow (PowerSeries.mk 1 : PowerSeries ℤ) (t + 1) (d + 1)
    have c1 := PowerSeries.coeff_trunc t (t + 1) ((PowerSeries.trunc (t + 1)
      (PowerSeries.mk 1 : PowerSeries ℤ) : PowerSeries ℤ) ^ (d + 1))
    have c2 := PowerSeries.coeff_trunc t (t + 1) ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1))
    rw [if_pos (Nat.lt_succ_self t)] at c1 c2
    rw [← c1, ← c2, e]
  rw [h2, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk] at h
  rw [show d + 1 + t - 1 = d + t by omega, show d + 1 - 1 = d by omega]
  exact_mod_cast h

/-- (4) `k = 1`, `n ≥ 1`: `E 1 n t = C(n + t - 1, n - 1)`. -/
theorem E_one {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : E 1 n t = (n + t - 1).choose (n - 1) := by
  rw [← card_capped_eq_E le_rfl hn, one_mul, card_capped_one hn]

/-- (4) `k = 1`, `n ≥ 1`: `(1 - X)^n * Σ_t C(n + t - 1, n - 1) X^t = 1` over `ℤ`. -/
theorem one_sub_X_pow_mul_mk_choose {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ n *
      PowerSeries.mk (fun t => (((n + t - 1).choose (n - 1) : ℕ) : ℤ)) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have e : PowerSeries.mk (fun t => (((d + 1 + t - 1).choose (d + 1 - 1) : ℕ) : ℤ))
      = (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d + 1) := by
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
    congr 1
    funext t
    rw [show d + 1 + t - 1 = d + t by omega, show d + 1 - 1 = d by omega]
  rw [e, ← mul_pow, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]

/-- (4) `k = 1`, `n ≥ 1`, with the count series itself: the numerator is `1`. -/
theorem one_sub_X_pow_mul_mk_card_capped_one {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ n *
      PowerSeries.mk (fun t => ((capped n t t).card : ℤ)) = 1 := by
  simp_rw [card_capped_one hn]
  exact one_sub_X_pow_mul_mk_choose hn

/-- (4) `k = n - 1`, `n ≥ 1`, by (3): the count is `C(n + t - 1, n - 1)`. -/
theorem card_capped_pred {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (capped n t ((n - 1) * t)).card = (n + t - 1).choose (n - 1) := by
  rw [card_capped_symm_rank (k := n - 1) (Nat.sub_le n 1), Nat.sub_sub_self hn, one_mul,
    card_capped_one hn]

/-- (4) `k = n - 1`, `n ≥ 2`: `E (n - 1) n t = C(n + t - 1, n - 1)`. -/
theorem E_pred {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : E (n - 1) n t = (n + t - 1).choose (n - 1) := by
  rw [← card_capped_eq_E (by omega) (Nat.sub_le n 1), card_capped_pred (by omega)]

/-- (4) `k = n - 1`, `n ≥ 1`, with the count series itself: the numerator is `1`. -/
theorem one_sub_X_pow_mul_mk_card_capped_pred {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ n *
      PowerSeries.mk (fun t => ((capped n t ((n - 1) * t)).card : ℤ)) = 1 := by
  simp_rw [card_capped_pred hn]
  exact one_sub_X_pow_mul_mk_choose hn

/-! ### (5) The interior count -/

/-- The interior vectors: `a : Fin n → ℕ` with `1 ≤ a i ≤ t - 1` and `∑ i, a i = s`
(used for `t ≥ 2`). -/
def interior (n t s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Icc 1 (t - 1)).filter (fun a => ∑ i, a i = s)

theorem mem_interior {n t s : ℕ} {a : Fin n → ℕ} :
    a ∈ interior n t s ↔ (∀ i, 1 ≤ a i ∧ a i ≤ t - 1) ∧ ∑ i, a i = s := by
  simp [interior, Fintype.mem_piFinset]

theorem sum_pred_of_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 1 ≤ a i) :
    ∑ i, (a i - 1) + n = ∑ i, a i := by
  have : ∑ i, (a i - 1) + ∑ _i : Fin n, 1 = ∑ i, a i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  simpa using this

/-- The shift `a_i ↦ a_i - 1` (PROOF-6 lines 75 to 77): interior vectors with sum `s` correspond
to capped vectors with cap `t - 2` and sum `s - n`. -/
theorem card_interior_eq_card_capped {n t s : ℕ} (ht : 2 ≤ t) (hs : n ≤ s) :
    (interior n t s).card = (capped n (t - 2) (s - n)).card := by
  refine card_nbij' (fun a i => a i - 1) (fun a i => a i + 1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_interior] at ha
    rw [mem_coe, mem_capped]
    have := sum_pred_of_pos (fun i => (ha.1 i).1)
    refine ⟨fun i => ?_, ?_⟩
    · have := ha.1 i
      dsimp only
      omega
    · dsimp only
      omega
  · intro a ha
    rw [mem_coe, mem_capped] at ha
    rw [mem_coe, mem_interior]
    refine ⟨fun i => ?_, ?_⟩
    · have := ha.1 i
      dsimp only
      omega
    · dsimp only
      rw [sum_add_distrib, ha.2]
      simp
      omega
  · intro a ha
    rw [mem_coe, mem_interior] at ha
    funext i
    have := ha.1 i
    dsimp only
    omega
  · intro a ha
    funext i
    dsimp only
    omega

/-- (5) For `t ≥ 2` and `s ≥ n`: the interior count is the coefficient of `X ^ (s - n)` in
`(1 + X + ... + X ^ (t - 2)) ^ n`, over any commutative semiring. -/
theorem card_interior_eq_coeff {R : Type*} [CommSemiring R] {n t s : ℕ} (ht : 2 ≤ t)
    (hs : n ≤ s) :
    ((interior n t s).card : R) = ((∑ a ∈ range (t - 1), (X : R[X]) ^ a) ^ n).coeff (s - n) := by
  rw [card_interior_eq_card_capped ht hs, card_capped_eq_coeff, show t - 2 + 1 = t - 1 by omega]

/-- (5) For `s < n` the interior count is `0` (every coordinate is at least `1`). -/
theorem card_interior_of_lt {n t s : ℕ} (hs : s < n) : (interior n t s).card = 0 := by
  rw [card_eq_zero, interior, filter_eq_empty_iff]
  intro a ha
  rw [Fintype.mem_piFinset] at ha
  have : ∑ _i : Fin n, 1 ≤ ∑ i, a i :=
    sum_le_sum fun i _ => (mem_Icc.mp (ha i)).1
  simp at this
  omega

/-- (5) For the hypersimplex: the interior count at dilation `t` vanishes when `k t < n`. -/
theorem card_interior_hypersimplex_of_lt {k n t : ℕ} (h : k * t < n) :
    (interior n t (k * t)).card = 0 :=
  card_interior_of_lt h

/-- `m = ⌈n/k⌉` satisfies `n ≤ k m`. -/
theorem le_mul_ceil {k n : ℕ} (hk : 1 ≤ k) : n ≤ k * ⌈(n : ℝ) / k⌉₊ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Nat.le_ceil ((n : ℝ) / k)
  rw [div_le_iff₀ hk'] at h
  exact_mod_cast (by linarith : (n : ℝ) ≤ k * ⌈(n : ℝ) / k⌉₊)

/-- `m = ⌈n/k⌉` satisfies `k m < n + k`. -/
theorem mul_ceil_lt {k n : ℕ} (hk : 1 ≤ k) : k * ⌈(n : ℝ) / k⌉₊ < n + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hk'.le)
  have h2 : (⌈(n : ℝ) / k⌉₊ : ℝ) * k < ((n : ℝ) / k + 1) * k := mul_lt_mul_of_pos_right h hk'
  rw [add_mul, div_mul_cancel₀ _ hk'.ne', one_mul] at h2
  exact_mod_cast (by linarith : (k : ℝ) * ⌈(n : ℝ) / k⌉₊ < n + k)

/-- Below `m = ⌈n/k⌉` one has `k t < n`. -/
theorem mul_lt_of_lt_ceil {k n t : ℕ} (hk : 1 ≤ k) (ht : t < ⌈(n : ℝ) / k⌉₊) : k * t < n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.lt_ceil, lt_div_iff₀ hk'] at ht
  exact_mod_cast (by linarith : (k : ℝ) * t < n)

/-- (5) Interior counts vanish for every dilation `t < m = ⌈n/k⌉` (PROOF-6 line 82). -/
theorem card_interior_of_lt_ceil {k n t : ℕ} (hk : 1 ≤ k) (ht : t < ⌈(n : ℝ) / k⌉₊) :
    (interior n t (k * t)).card = 0 :=
  card_interior_of_lt (mul_lt_of_lt_ceil hk ht)

/-- For `1 ≤ k` and `2 k ≤ n`: `m = ⌈n/k⌉ = 2` exactly when `n = 2 k`. -/
theorem ceil_eq_two_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    ⌈(n : ℝ) / k⌉₊ = 2 ↔ n = 2 * k := by
  have h1 := le_mul_ceil (n := n) hk
  have h2 := mul_ceil_lt (n := n) hk
  set m := ⌈(n : ℝ) / k⌉₊
  constructor
  · intro hm
    rw [hm] at h1
    omega
  · intro hn
    have hm2 : 2 ≤ m := by
      by_contra hcon
      have : k * m ≤ k * 1 := Nat.mul_le_mul_left k (by omega)
      omega
    have hm3 : m < 3 := by
      by_contra hcon
      have : k * 3 ≤ k * m := Nat.mul_le_mul_left k (by omega)
      omega
    omega

/-- The witness: the first `r` coordinates equal `2`, the other `n - r` equal `1`. It is used
with `r = k m - n`. -/
def witness (n r : ℕ) : Fin n → ℕ := fun i => if (i : ℕ) < r then 2 else 1

theorem witness_zero (n : ℕ) : witness n 0 = fun _ => 1 := by
  funext i
  simp [witness]

/-- Exactly `r` coordinates of `witness n r` equal `2` (for `r ≤ n`). -/
theorem card_witness_eq_two {n r : ℕ} (hr : r ≤ n) :
    (univ.filter (fun i : Fin n => witness n r i = 2)).card = r := by
  have : univ.filter (fun i : Fin n => witness n r i = 2)
      = univ.filter (fun i : Fin n => (i : ℕ) < r) := by
    ext i
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, witness]
    by_cases h : (i : ℕ) < r
    · simp [h]
    · simp [h]
  rw [this, Fin.card_filter_val_lt]
  omega

theorem sum_witness {n r : ℕ} (hr : r ≤ n) : ∑ i, witness n r i = n + r := by
  rw [show ∑ i : Fin n, witness n r i = ∑ i ∈ range n, (if i < r then 2 else 1) from
    Fin.sum_univ_eq_sum_range (fun i => if i < r then 2 else 1) n]
  obtain ⟨q, rfl⟩ : ∃ q, n = r + q := ⟨n - r, by omega⟩
  rw [sum_range_add]
  rw [sum_congr rfl (fun i hi => if_pos (mem_range.mp hi)),
    sum_congr rfl (fun i _ => if_neg (by omega : ¬ r + i < r))]
  simp
  omega

/-- (5) The witness lies in the interior at `t = m = ⌈n/k⌉`, for `2 ≤ k` and `2 k ≤ n`:
`k m - n` coordinates equal to `2` (this needs `m ≥ 3` when `k m > n`) and the rest equal to `1`. -/
theorem witness_mem_interior {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    witness n (k * ⌈(n : ℝ) / k⌉₊ - n) ∈ interior n ⌈(n : ℝ) / k⌉₊ (k * ⌈(n : ℝ) / k⌉₊) := by
  have h1 := le_mul_ceil (n := n) (by omega : 1 ≤ k)
  have h2 := mul_ceil_lt (n := n) (by omega : 1 ≤ k)
  set m := ⌈(n : ℝ) / k⌉₊ with hm
  rw [mem_interior]
  refine ⟨fun i => ?_, ?_⟩
  · unfold witness
    split_ifs with hi
    · have hm3 : 3 ≤ m := by
        by_contra hcon
        have : k * m ≤ k * 2 := Nat.mul_le_mul_left k (by omega)
        omega
      omega
    · have hm2 : 2 ≤ m := by
        by_contra hcon
        have : k * m ≤ k * 1 := Nat.mul_le_mul_left k (by omega)
        omega
      omega
  · rw [sum_witness (by omega)]
    omega

/-- (5) When `m = ⌈n/k⌉ = 2` the witness is all ones (and `n = 2 k`). -/
theorem witness_of_ceil_eq_two {k n : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hm : ⌈(n : ℝ) / k⌉₊ = 2) :
    n = 2 * k ∧ witness n (k * ⌈(n : ℝ) / k⌉₊ - n) = fun _ => 1 := by
  have hn := (ceil_eq_two_iff hk hkn).mp hm
  refine ⟨hn, ?_⟩
  rw [hm, show k * 2 - n = 0 by omega, witness_zero]

/-- (5) The interior count of the hypersimplex is positive at `t = m = ⌈n/k⌉`
for `2 ≤ k` and `2 k ≤ n` (PROOF-6 lines 82 to 83). -/
theorem card_interior_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    0 < (interior n ⌈(n : ℝ) / k⌉₊ (k * ⌈(n : ℝ) / k⌉₊)).card :=
  card_pos.mpr ⟨_, witness_mem_interior hk hkn⟩

/-! ### Instances at concrete numbers -/

-- (1) over `ℤ` and over `ℕ`; the value is `3` (three 0/1 vectors of length 3 with sum 2).
example : ((capped 3 1 2).card : ℤ) = ((∑ a ∈ range 2, (X : ℤ[X]) ^ a) ^ 3).coeff 2 :=
  card_capped_eq_coeff 3 1 2
example : ((capped 3 1 2).card : ℕ) = ((∑ a ∈ range 2, (X : ℕ[X]) ^ a) ^ 3).coeff 2 :=
  card_capped_eq_coeff 3 1 2
example : ((∑ a ∈ range 2, (X : ℤ[X]) ^ a) ^ 3).coeff 2 = 3 := by
  rw [← card_capped_eq_coeff, show (capped 3 1 2).card = 3 by decide]
  rfl

-- (2) at `(k, n, t) = (2, 4, 2)`: 19 lattice points (compare `E4_values` in `RankTwo.lean`).
example : ((capped 4 2 (2 * 2)).card : ℤ) = E 2 4 2 :=
  card_capped_eq_E (by norm_num) (by norm_num) 2
example : E 2 4 2 = 19 := by
  rw [← card_capped_eq_E (by norm_num) (by norm_num), show (capped 4 2 (2 * 2)).card = 19 by
    decide]
  rfl
example : {b : Fin 4 → ℤ | (fun i => (b i : ℝ)) ∈ ((2 : ℕ) : ℝ) • hypersimplex 2 4}.ncard = 19 := by
  rw [ncard_latticePoints (by norm_num)]
  decide
example : ({b : Fin 4 → ℤ | (fun i => (b i : ℝ)) ∈ ((2 : ℕ) : ℝ) • hypersimplex 2 4}.ncard : ℤ)
    = E 2 4 2 :=
  ncard_latticePoints_eq_E (by norm_num) (by norm_num) 2

-- (3)
example : (capped 5 2 4).card = (capped 5 2 (5 * 2 - 4)).card := card_capped_symm (by norm_num)
example : (capped 5 3 (2 * 3)).card = (capped 5 3 ((5 - 2) * 3)).card :=
  card_capped_symm_rank (by norm_num)
example : E 2 5 3 = E 3 5 3 := E_symm (by norm_num) (by norm_num)

-- (4)
example : (capped 3 4 0).card = 1 := card_capped_zero 3 4
example : (capped 3 4 (3 * 4)).card = 1 := card_capped_full 3 4
example : E 3 3 5 = 1 := E_self (by norm_num) 5
example : (capped 3 4 4).card = 15 := by
  rw [card_capped_one (by norm_num)]
  rfl
example : E 1 3 4 = 15 := by
  rw [E_one (by norm_num)]
  rfl
example : (capped 3 4 ((3 - 1) * 4)).card = 15 := by
  rw [card_capped_pred (by norm_num)]
  rfl
example : E 2 3 4 = 15 := (E_pred (n := 3) (by norm_num) 4).trans (by decide)
example : (1 - PowerSeries.X : PowerSeries ℤ) ^ 3 *
    PowerSeries.mk (fun t => (((3 + t - 1).choose (3 - 1) : ℕ) : ℤ)) = 1 :=
  one_sub_X_pow_mul_mk_choose (by norm_num)
example : (1 - PowerSeries.X : PowerSeries ℤ) ^ 3 *
    PowerSeries.mk (fun t => ((capped 3 t t).card : ℤ)) = 1 :=
  one_sub_X_pow_mul_mk_card_capped_one (by norm_num)
example : (1 - PowerSeries.X : PowerSeries ℤ) ^ 3 *
    PowerSeries.mk (fun t => ((capped 3 t ((3 - 1) * t)).card : ℤ)) = 1 :=
  one_sub_X_pow_mul_mk_card_capped_pred (by norm_num)
example : (1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk (fun t => ((capped 3 t 0).card : ℤ))
    = 1 :=
  one_sub_X_mul_mk_card_capped_zero 3

-- (5)
example : ((interior 3 3 4).card : ℤ) = ((∑ a ∈ range (3 - 1), (X : ℤ[X]) ^ a) ^ 3).coeff (4 - 3) :=
  card_interior_eq_coeff (by norm_num) (by norm_num)
example : (interior 3 3 4).card = 3 := by decide
example : (interior 5 2 (2 * 2)).card = 0 := card_interior_hypersimplex_of_lt (by norm_num)
example : (interior 5 2 (2 * 2)).card = 0 := card_interior_of_lt_ceil (k := 2) (by norm_num) (by
  rw [Nat.lt_ceil]; norm_num)
-- `(k, n) = (2, 5)`: `m = 3`, `k m - n = 1` coordinate equal to `2`.
example : ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num
example : 0 < (interior 5 ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊
    (2 * ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊)).card :=
  card_interior_pos (by norm_num) (by norm_num)
example : witness 5 1 ∈ interior 5 3 6 := by decide
-- `(k, n) = (2, 4)`: `m = 2`, the witness is all ones.
example : 4 = 2 * 2 ∧ witness 4 (2 * ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ - 4) = fun _ => 1 :=
  witness_of_ceil_eq_two (by norm_num) (by norm_num) (by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num)
example : 0 < (interior 4 ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊
    (2 * ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊)).card :=
  card_interior_pos (by norm_num) (by norm_num)

end Hypersimplex.LatticeCount

#print axioms Hypersimplex.LatticeCount.card_capped_eq_coeff
#print axioms Hypersimplex.LatticeCount.card_capped_eq_E
#print axioms Hypersimplex.LatticeCount.mem_dilate
#print axioms Hypersimplex.LatticeCount.latticePoints_eq_image
#print axioms Hypersimplex.LatticeCount.ncard_latticePoints
#print axioms Hypersimplex.LatticeCount.ncard_latticePoints_eq_E
#print axioms Hypersimplex.LatticeCount.card_capped_symm
#print axioms Hypersimplex.LatticeCount.card_capped_symm_rank
#print axioms Hypersimplex.LatticeCount.E_symm
#print axioms Hypersimplex.LatticeCount.card_capped_zero
#print axioms Hypersimplex.LatticeCount.one_sub_X_mul_mk_one
#print axioms Hypersimplex.LatticeCount.one_sub_X_mul_mk_card_capped_zero
#print axioms Hypersimplex.LatticeCount.card_capped_full
#print axioms Hypersimplex.LatticeCount.E_self
#print axioms Hypersimplex.LatticeCount.card_capped_one
#print axioms Hypersimplex.LatticeCount.E_one
#print axioms Hypersimplex.LatticeCount.one_sub_X_pow_mul_mk_choose
#print axioms Hypersimplex.LatticeCount.one_sub_X_pow_mul_mk_card_capped_one
#print axioms Hypersimplex.LatticeCount.card_capped_pred
#print axioms Hypersimplex.LatticeCount.E_pred
#print axioms Hypersimplex.LatticeCount.one_sub_X_pow_mul_mk_card_capped_pred
#print axioms Hypersimplex.LatticeCount.card_interior_eq_card_capped
#print axioms Hypersimplex.LatticeCount.card_interior_eq_coeff
#print axioms Hypersimplex.LatticeCount.card_interior_of_lt
#print axioms Hypersimplex.LatticeCount.card_interior_hypersimplex_of_lt
#print axioms Hypersimplex.LatticeCount.card_interior_of_lt_ceil
#print axioms Hypersimplex.LatticeCount.ceil_eq_two_iff
#print axioms Hypersimplex.LatticeCount.card_witness_eq_two
#print axioms Hypersimplex.LatticeCount.witness_mem_interior
#print axioms Hypersimplex.LatticeCount.witness_of_ceil_eq_two
#print axioms Hypersimplex.LatticeCount.card_interior_pos
