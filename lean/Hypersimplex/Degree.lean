import Hypersimplex.Numerator
import Hypersimplex.Reciprocity
import Hypersimplex.LatticeCount

/-!
# The numerator has degree exactly `D` and a positive leading coefficient

PROOF-6.md, chapter 1, lines 75 to 88, with the
count formula of lines 42 to 48. Notation: `k ≥ 2`, `n ≥ 2k`, `m = ⌈n/k⌉`, `D = n - m`,
`H = Numerator.numerator k n` (the integer polynomial `(1 - x)^n Σ_t E(t) x^t`).

What the file proves, in plain words.

* (L3) `numerator_map_eq_numPoly`: for `1 ≤ k ≤ n`, the numerator of `Numerator.lean`, read over
  `ℚ`, is the numerator `numPoly (n - 1) (EPoly k n)` of the general reciprocity lemma of
  `Reciprocity.lean`. The two files use `(1 - X)^n` and `(1 - X)^((n-1)+1)`; they agree because
  `n ≥ 1`.
* (L1) `card_capped_eq_sum`: inclusion-exclusion for a capped count at any sum. For `n ≥ 1`, the
  number of `a : Fin n → ℕ` with `a i ≤ c` and `Σ a i = s` is
  `Σ_{i ≤ n, i (c+1) ≤ s} (-1)^i C(n,i) C(s - i (c+1) + n - 1, n - 1)`
  (the coefficient of `X^s` in `(1 - X^(c+1))^n (1 - X)^(-n)`).
* (L2) `card_interior_eq_EPoly`: the reflection of lines 75 to 81. For `1 ≤ k ≤ n - 1` and
  `t ≥ 1`, the interior count at dilation `t` (coordinates in `1..t-1`, sum `k t`) equals
  `(-1)^(n-1) E(-t)`, where `E(-t)` is the value of the polynomial `EPoly k n` at `-t`.
  Supporting steps: `binomPoly_eval_neg` (upper negation of the polynomial binomial),
  `EPoly_eval_neg` (`(-1)^(n-1) E(-t) = Σ_{q<k} (-1)^q C(n,q) C((k-q) t + q - 1, n - 1)`) and
  `card_interior_eq_sum` (the interior count is that same sum: by (L1) with cap `t - 2` and sum
  `k t - n`; the indices `i ≥ k` do not occur, and the indices `q < k` missing from (L1) have a
  vanishing binomial; when `k t < n`, in particular at `t = 1`, both sides are `0`).
* (L4) `degree_theorem`: for `2 ≤ k` and `2 k ≤ n`, with `m = ⌈n/k⌉₊` and `D = n - m`:
  `1 ≤ m ≤ n`, `1 ≤ D`, `natDegree H = D`, the leading coefficient of `H` is the interior count
  at dilation `m`, and it is positive (lines 82 to 88). `numerator_real` states the form that
  `Criterion.real_rooted_of_grid_signs` consumes: the real polynomial `H.map (Int.castRingHom ℝ)`
  has `natDegree = D`, positive leading coefficient and value `1` at `0`.

The proof of (L4) feeds `Reciprocity.numPoly_degree_eq` with `d = n - 1` and `m = ⌈n/k⌉₊`: the
vanishing of `E(-t)` for `1 ≤ t < m` and `E(-m) ≠ 0` come from (L2) together with
`LatticeCount.card_interior_of_lt_ceil` and `LatticeCount.card_interior_pos`.

Hypotheses beyond the unit text: none for (L1), (L3), (L4). (L2) is stated with exactly the
unit's hypotheses `1 ≤ k ≤ n - 1`, `1 ≤ t`; the intermediate `card_interior_eq_sum` also needs
`1 ≤ k` (at `k = n = 0` the interior count of the empty vector is `1` and the sum is empty).
-/

namespace Hypersimplex.Degree

open Polynomial Finset Hypersimplex

/-! ## (L3) The two numerators agree -/

/-- **(L3)** For `1 ≤ k ≤ n`, the numerator `H = (1 - X)^n Σ_t E(t) X^t` of `Numerator.lean`,
mapped to `ℚ`, is the numerator `numPoly (n - 1) (EPoly k n)` of `Reciprocity.lean`. -/
theorem numerator_map_eq_numPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Numerator.numerator k n).map (Int.castRingHom ℚ) =
      Reciprocity.numPoly (n - 1) (Numerator.EPoly k n) := by
  have hn : n - 1 + 1 = n := by omega
  ext i
  rw [Polynomial.coeff_map, Numerator.numerator, PowerSeries.coeff_trunc, Reciprocity.numPoly,
    PowerSeries.coeff_trunc, hn]
  split_ifs with h
  · unfold Reciprocity.Num
    rw [hn, ← PowerSeries.coeff_map]
    congr 1
    rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
    congr 1
    ext t
    simp [Reciprocity.seqA, Numerator.EPoly_eval hkn]
  · simp

/-! ## (L1) Inclusion-exclusion for a capped count at an arbitrary sum -/

/-- **(L1)** For `n ≥ 1`: the number of `a : Fin n → ℕ` with `a i ≤ c` and `Σ a i = s` is
`Σ_{i ≤ n, i (c+1) ≤ s} (-1)^i C(n,i) C(s - i (c+1) + n - 1, n - 1)`. The proof reads the
coefficient of `X^s` in `(1 + ... + X^c)^n = (1 - X^(c+1))^n (1 - X)^(-n)`, as in
`RootFilter.E_eq_coeff`, and uses `RootFilter.coeff_term` for one binomial term. -/
theorem card_capped_eq_sum {n : ℕ} (hn : 1 ≤ n) (c s : ℕ) :
    ((LatticeCount.capped n c s).card : ℤ) =
      ∑ i ∈ (range (n + 1)).filter (fun i => i * (c + 1) ≤ s),
        (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((s - i * (c + 1) + n - 1).choose (n - 1) : ℤ) := by
  rw [LatticeCount.card_capped_eq_coeff, ← Polynomial.coeff_coe]
  have hcoe : (((∑ a ∈ range (c + 1), (Polynomial.X : Polynomial ℤ) ^ a) ^ n : Polynomial ℤ) :
      PowerSeries ℤ) = (∑ a ∈ range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sum]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcoe]
  have hG : (1 - PowerSeries.X : PowerSeries ℤ) ^ n * (PowerSeries.invOneSubPow ℤ n).val = 1 := by
    have := (PowerSeries.invOneSubPow ℤ n).inv_val
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
  have hP := geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (c + 1)
  have key : (∑ a ∈ range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n =
      (-(PowerSeries.X : PowerSeries ℤ) ^ (c + 1) + 1) ^ n *
        (PowerSeries.invOneSubPow ℤ n).val := by
    rw [neg_add_eq_sub, ← hP, mul_pow, mul_assoc, hG, mul_one]
  rw [key, add_pow, sum_mul, map_sum]
  simp only [coeff_term n c s _ hn]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (c + 1) i]
  split_ifs with h
  · rw [show n - 1 + (s - i * (c + 1)) = s - i * (c + 1) + n - 1 by omega]
  · simp

/-! ## (L2) The reflection: interior count `= (-1)^(n-1) E(-t)` -/

/-- Upper negation for the polynomial binomial `binomPoly a b m` (value `C(a t + b, m)` at a
natural `t`): at `-t` its value is `(-1)^m C(N, m)` whenever `N = a t - b + m - 1` as rationals. -/
theorem binomPoly_eval_neg (a b m t N : ℕ) (hN : (N : ℚ) = a * t - b + m - 1) :
    (Numerator.binomPoly a b m).eval (-(t : ℚ)) = (-1) ^ m * (N.choose m : ℚ) := by
  unfold Numerator.binomPoly
  rw [eval_mul, eval_C, eval_comp]
  have h1 : (C (a : ℚ) * X + C (b : ℚ)).eval (-(t : ℚ)) = -((a : ℚ) * t - b) := by
    simp; ring
  rw [h1, descPochhammer_eval_eq_ascPochhammer,
    show -((a : ℚ) * t - b) - m + 1 = -(N : ℚ) by rw [hN]; ring,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- For `k ≤ n - 1` and `t ≥ 1`: `(-1)^(n-1) E(-t) = Σ_{q<k} (-1)^q C(n,q) C((k-q) t + q - 1, n - 1)`,
where `E(-t)` is the value of `EPoly k n` at `-t` (the upper index `-(k-q) t + n - 1 - q` is
negated into `(k-q) t + q - 1 ≥ 0`). -/
theorem EPoly_eval_neg {k n t : ℕ} (hkn : k ≤ n - 1) (ht : 1 ≤ t) :
    (-1 : ℚ) ^ (n - 1) * (Numerator.EPoly k n).eval (-(t : ℚ)) =
      ∑ q ∈ range k, (-1 : ℚ) ^ q * (n.choose q : ℚ) *
        (((k - q) * t + q - 1).choose (n - 1) : ℚ) := by
  unfold Numerator.EPoly
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  have hN1 : 1 ≤ (k - q) * t + q := by
    have : 1 * 1 ≤ (k - q) * t := Nat.mul_le_mul (by omega) ht
    omega
  rw [eval_mul, eval_C, binomPoly_eval_neg (k - q) (n - 1 - q) (n - 1) t ((k - q) * t + q - 1)]
  · have hsq : ((-1 : ℚ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination ((-1 : ℚ) ^ q * (n.choose q : ℚ) *
        (((k - q) * t + q - 1).choose (n - 1) : ℚ)) * hsq
  · rw [Nat.cast_sub hN1, Nat.cast_sub (by omega : q ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast [Nat.cast_sub hq.le]
    ring

/-- The interior count at dilation `t ≥ 1` is `Σ_{q<k} (-1)^q C(n,q) C((k-q) t + q - 1, n - 1)`,
for `1 ≤ k ≤ n - 1`. -/
theorem card_interior_eq_sum {k n t : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (ht : 1 ≤ t) :
    ((LatticeCount.interior n t (k * t)).card : ℤ) =
      ∑ q ∈ range k, (-1 : ℤ) ^ q * (n.choose q : ℤ) *
        (((k - q) * t + q - 1).choose (n - 1) : ℤ) := by
  -- two facts used throughout
  have hsplit : ∀ q, q ≤ k → (k - q) * t + q * t = k * t := by
    intro q hq
    rw [← add_mul, Nat.sub_add_cancel hq]
  have hqt : ∀ q, q ≤ q * t := fun q => Nat.le_mul_of_pos_right q ht
  by_cases hlt : k * t < n
  · rw [LatticeCount.card_interior_of_lt hlt, Nat.cast_zero]
    symm
    apply sum_eq_zero
    intro q hq
    rw [mem_range] at hq
    have h1 := hsplit q hq.le
    have h2 := hqt q
    rw [Nat.choose_eq_zero_of_lt (show (k - q) * t + q - 1 < n - 1 by omega), Nat.cast_zero,
      mul_zero]
  · rw [not_lt] at hlt
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · have h' : t = 1 := by omega
        rw [h', mul_one] at hlt
        omega
      · exact h
    rw [LatticeCount.card_interior_eq_card_capped ht2 hlt, card_capped_eq_sum (n := n) (by omega),
      show t - 2 + 1 = t - 1 by omega]
    have hpred : ∀ i, i * (t - 1) + i = i * t := by
      intro i
      rw [← Nat.mul_succ, show (t - 1).succ = t by omega]
    -- every index of the filter is below `k`
    have hsub : (range (n + 1)).filter (fun i => i * (t - 1) ≤ k * t - n) ⊆ range k := by
      intro i hi
      rw [mem_filter, mem_range] at hi
      rw [mem_range]
      by_contra hik
      rw [not_lt] at hik
      obtain ⟨d, rfl⟩ : ∃ d, i = k + d := ⟨i - k, by omega⟩
      have h1 : (k + d) * t = k * t + d * t := add_mul _ _ _
      have h2 := hqt d
      have h3 := hpred (k + d)
      omega
    rw [sum_congr rfl (g := fun q => (-1 : ℤ) ^ q * (n.choose q : ℤ) *
        (((k - q) * t + q - 1).choose (n - 1) : ℤ)) ?_]
    · apply sum_subset hsub
      intro q hq hnot
      rw [mem_range] at hq
      rw [mem_filter, mem_range, not_and_or] at hnot
      have h1 := hsplit q hq.le
      have h2 := hpred q
      have hnot' : k * t - n < q * (t - 1) := by
        rcases hnot with h | h
        · omega
        · omega
      rw [Nat.choose_eq_zero_of_lt (show (k - q) * t + q - 1 < n - 1 by omega), Nat.cast_zero,
        mul_zero]
    · intro q hq
      have hq' := hsub hq
      rw [mem_filter] at hq
      rw [mem_range] at hq'
      have h1 := hsplit q hq'.le
      have h2 := hpred q
      rw [show k * t - n - q * (t - 1) + n - 1 = (k - q) * t + q - 1 by omega]

/-- **(L2)** The reflection (PROOF-6 lines 75 to 81). For `1 ≤ k ≤ n - 1` and `t ≥ 1`, the
interior count of the `t`-th dilate (coordinates in `1..t-1` summing to `k t`) is
`(-1)^(n-1) E(-t)`, with `E(-t)` the value of the count polynomial `EPoly k n` at `-t`. -/
theorem card_interior_eq_EPoly {k n t : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (ht : 1 ≤ t) :
    ((LatticeCount.interior n t (k * t)).card : ℚ) =
      (-1) ^ (n - 1) * (Numerator.EPoly k n).eval (-(t : ℚ)) := by
  rw [EPoly_eval_neg hkn ht]
  exact_mod_cast card_interior_eq_sum hk hkn ht

/-! ## (L4) Degree `D` and positive leading coefficient -/

/-- Arithmetic of `m = ⌈n/k⌉₊` and `D = n - m` for `2 ≤ k`, `2 k ≤ n`:
`1 ≤ m`, `m ≤ n` and `1 ≤ D`. -/
theorem ceil_facts {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    1 ≤ ⌈(n : ℝ) / k⌉₊ ∧ ⌈(n : ℝ) / k⌉₊ ≤ n ∧ 1 ≤ n - ⌈(n : ℝ) / k⌉₊ := by
  have h1 := LatticeCount.le_mul_ceil (n := n) (by omega : 1 ≤ k)
  have h2 := LatticeCount.mul_ceil_lt (n := n) (by omega : 1 ≤ k)
  set m := ⌈(n : ℝ) / k⌉₊
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at h1
      omega
    · exact h
  have hmn : m + 1 ≤ n := by
    by_contra h
    have hA : k * (n - 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
    have hB : k * (n - 1) + k = k * n := by
      rw [← Nat.mul_succ, show (n - 1).succ = n by omega]
    have hC : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  exact ⟨hm1, by omega, by omega⟩

/-- **(L4), degree and leading coefficient.** For `2 ≤ k` and `2 k ≤ n`, with
`m = ⌈n/k⌉₊`: the numerator has `natDegree = n - m` and its leading coefficient is the interior
count at dilation `m`. -/
theorem numerator_natDegree_leadingCoeff {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (Numerator.numerator k n).natDegree = n - ⌈(n : ℝ) / k⌉₊ ∧
      (Numerator.numerator k n).leadingCoeff =
        ((LatticeCount.interior n ⌈(n : ℝ) / k⌉₊ (k * ⌈(n : ℝ) / k⌉₊)).card : ℤ) := by
  obtain ⟨hm1, hmn, hD⟩ := ceil_facts hk hkn
  have hpos := LatticeCount.card_interior_pos hk hkn
  have hvan0 : ∀ t, t < ⌈(n : ℝ) / k⌉₊ → (LatticeCount.interior n t (k * t)).card = 0 :=
    fun t ht => LatticeCount.card_interior_of_lt_ceil (by omega) ht
  set m := ⌈(n : ℝ) / k⌉₊ with hm
  have hbridge := numerator_map_eq_numPoly (k := k) (n := n) (by omega) (by omega)
  have hne : ((-1 : ℚ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hvan : ∀ t, 1 ≤ t → t < m → Reciprocity.seqB (Numerator.EPoly k n) t = 0 := by
    intro t ht1 htm
    rw [Reciprocity.seqB, if_neg (by omega)]
    have h := card_interior_eq_EPoly (k := k) (n := n) (by omega) (by omega) ht1
    rw [hvan0 t htm, Nat.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have hbm_val : (-1 : ℚ) ^ (n - 1) * Reciprocity.seqB (Numerator.EPoly k n) m =
      ((LatticeCount.interior n m (k * m)).card : ℚ) := by
    rw [Reciprocity.seqB, if_neg (by omega),
      card_interior_eq_EPoly (k := k) (n := n) (by omega) (by omega) hm1]
  have hbm : Reciprocity.seqB (Numerator.EPoly k n) m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbm_val
    have : (0 : ℚ) < ((LatticeCount.interior n m (k * m)).card : ℚ) := by exact_mod_cast hpos
    linarith
  obtain ⟨hdeg, hlc⟩ := Reciprocity.numPoly_degree_eq (n - 1) m (Numerator.EPoly k n)
    (Numerator.EPoly_natDegree_le k n) hm1 (by omega) hvan hbm
  rw [← hbridge] at hdeg hlc
  rw [natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))] at hdeg
  rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)), hbm_val,
    eq_intCast] at hlc
  refine ⟨by rw [hdeg]; omega, ?_⟩
  exact_mod_cast hlc

/-- **(L4), degree.** For `2 ≤ k` and `2 k ≤ n`: `natDegree H = D = n - ⌈n/k⌉₊`. -/
theorem numerator_natDegree {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (Numerator.numerator k n).natDegree = n - ⌈(n : ℝ) / k⌉₊ :=
  (numerator_natDegree_leadingCoeff hk hkn).1

/-- **(L4), leading coefficient.** For `2 ≤ k` and `2 k ≤ n`: the leading coefficient of `H` is
the interior count at dilation `m = ⌈n/k⌉₊`. -/
theorem numerator_leadingCoeff {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (Numerator.numerator k n).leadingCoeff =
      ((LatticeCount.interior n ⌈(n : ℝ) / k⌉₊ (k * ⌈(n : ℝ) / k⌉₊)).card : ℤ) :=
  (numerator_natDegree_leadingCoeff hk hkn).2

/-- **(L4), sign.** For `2 ≤ k` and `2 k ≤ n`: the leading coefficient of `H` is positive. -/
theorem numerator_leadingCoeff_pos {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    0 < (Numerator.numerator k n).leadingCoeff := by
  rw [numerator_leadingCoeff hk hkn]
  exact_mod_cast LatticeCount.card_interior_pos hk hkn

/-- **(L4), bundled.** For `2 ≤ k` and `2 k ≤ n`, with `m = ⌈n/k⌉₊` and `D = n - m`:
`1 ≤ m`, `m ≤ n`, `1 ≤ D`, `natDegree H = D`, the leading coefficient of `H` is the interior count
at dilation `m`, and it is positive. -/
theorem degree_theorem {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    1 ≤ ⌈(n : ℝ) / k⌉₊ ∧ ⌈(n : ℝ) / k⌉₊ ≤ n ∧ 1 ≤ n - ⌈(n : ℝ) / k⌉₊ ∧
      (Numerator.numerator k n).natDegree = n - ⌈(n : ℝ) / k⌉₊ ∧
      (Numerator.numerator k n).leadingCoeff =
        ((LatticeCount.interior n ⌈(n : ℝ) / k⌉₊ (k * ⌈(n : ℝ) / k⌉₊)).card : ℤ) ∧
      0 < (Numerator.numerator k n).leadingCoeff := by
  obtain ⟨h1, h2, h3⟩ := ceil_facts hk hkn
  exact ⟨h1, h2, h3, numerator_natDegree hk hkn, numerator_leadingCoeff hk hkn,
    numerator_leadingCoeff_pos hk hkn⟩

/-- **(L4), real form** (the hypotheses `hdeg`, `hlc`, `hH0` of
`Criterion.real_rooted_of_grid_signs`). For `2 ≤ k` and `2 k ≤ n`, the real polynomial
`H = (numerator k n).map (Int.castRingHom ℝ)` has `natDegree H = n - ⌈n/k⌉₊`, a positive leading
coefficient, and `H(0) = 1`. -/
theorem numerator_real {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    ((Numerator.numerator k n).map (Int.castRingHom ℝ)).natDegree = n - ⌈(n : ℝ) / k⌉₊ ∧
      0 < ((Numerator.numerator k n).map (Int.castRingHom ℝ)).leadingCoeff ∧
      ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval 0 = 1 := by
  have hinj := RingHom.injective_int (Int.castRingHom ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_map_eq_of_injective hinj, numerator_natDegree hk hkn]
  · rw [leadingCoeff_map_of_injective hinj, eq_intCast]
    exact_mod_cast numerator_leadingCoeff_pos hk hkn
  · rw [eval_zero_map, Numerator.numerator_eval_zero (by omega) (by omega), map_one]

/-! ## Instances at concrete numbers -/

/-- `⌈7/3⌉ = 3`. -/
theorem ceil_seven_three : ⌈((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- `⌈5/2⌉ = 3`. -/
theorem ceil_five_two : ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- (L3) at `(k, n) = (3, 7)`.
example : (Numerator.numerator 3 7).map (Int.castRingHom ℚ) =
    Reciprocity.numPoly (7 - 1) (Numerator.EPoly 3 7) :=
  numerator_map_eq_numPoly (by norm_num) (by norm_num)

-- (L1) at `n = 4`, cap `2`, sum `4`: the count is `C(7,3) - 4 C(4,3) = 35 - 16 = 19`.
example : ((LatticeCount.capped 4 2 4).card : ℤ) =
    ∑ i ∈ (range (4 + 1)).filter (fun i => i * (2 + 1) ≤ 4),
      (-1 : ℤ) ^ i * ((4 : ℕ).choose i : ℤ) * ((4 - i * (2 + 1) + 4 - 1).choose (4 - 1) : ℤ) :=
  card_capped_eq_sum (by norm_num) 2 4

example : ((LatticeCount.capped 4 2 4).card : ℤ) = 19 := by
  rw [card_capped_eq_sum (by norm_num)]
  decide

-- (L2) at `(k, n, t) = (2, 5, 3)`: vectors in `{1,2}^5` with sum `6` number `5`.
example : ((LatticeCount.interior 5 3 (2 * 3)).card : ℚ) =
    (-1) ^ (5 - 1) * (Numerator.EPoly 2 5).eval (-((3 : ℕ) : ℚ)) :=
  card_interior_eq_EPoly (by norm_num) (by norm_num) (by norm_num)

example : (Numerator.EPoly 2 5).eval (-3) = 5 := by
  have h := card_interior_eq_EPoly (k := 2) (n := 5) (t := 3) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (LatticeCount.interior 5 3 (2 * 3)).card = 5 by decide] at h
  push_cast at h
  linarith

-- (L2) at `t = 1` (empty alphabet): `E(-1) = 0` for `(k, n) = (3, 7)`.
example : (Numerator.EPoly 3 7).eval (-1) = 0 := by
  have h := card_interior_eq_EPoly (k := 3) (n := 7) (t := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [LatticeCount.card_interior_of_lt (by norm_num)] at h
  push_cast at h
  linarith

-- (L4) at `(k, n) = (3, 7)`: `m = 3`, `D = 4`.
example : (Numerator.numerator 3 7).natDegree = 4 := by
  rw [numerator_natDegree (by norm_num) (by norm_num), ceil_seven_three]

example : 0 < (Numerator.numerator 3 7).leadingCoeff :=
  numerator_leadingCoeff_pos (by norm_num) (by norm_num)

example := degree_theorem (k := 3) (n := 7) (by norm_num) (by norm_num)

-- (L4) at `(k, n) = (2, 5)`: `m = 3`, `D = 2`, leading coefficient `5`.
example : (Numerator.numerator 2 5).natDegree = 2 ∧ (Numerator.numerator 2 5).leadingCoeff = 5 := by
  rw [numerator_natDegree (by norm_num) (by norm_num), numerator_leadingCoeff (by norm_num)
    (by norm_num), ceil_five_two]
  refine ⟨rfl, ?_⟩
  rw [show (LatticeCount.interior 5 3 (2 * 3)).card = 5 by decide]
  rfl

-- (L4), real form, at `(k, n) = (2, 4)`: degree `2`, positive leading coefficient, `H(0) = 1`.
example : ((Numerator.numerator 2 4).map (Int.castRingHom ℝ)).natDegree = 2 ∧
    0 < ((Numerator.numerator 2 4).map (Int.castRingHom ℝ)).leadingCoeff ∧
    ((Numerator.numerator 2 4).map (Int.castRingHom ℝ)).eval 0 = 1 := by
  obtain ⟨h1, h2, h3⟩ := numerator_real (k := 2) (n := 4) (by norm_num) (by norm_num)
  refine ⟨?_, h2, h3⟩
  rw [h1, show ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 2 by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num]

end Hypersimplex.Degree

#print axioms Hypersimplex.Degree.numerator_map_eq_numPoly
#print axioms Hypersimplex.Degree.card_capped_eq_sum
#print axioms Hypersimplex.Degree.binomPoly_eval_neg
#print axioms Hypersimplex.Degree.EPoly_eval_neg
#print axioms Hypersimplex.Degree.card_interior_eq_sum
#print axioms Hypersimplex.Degree.card_interior_eq_EPoly
#print axioms Hypersimplex.Degree.ceil_facts
#print axioms Hypersimplex.Degree.numerator_natDegree_leadingCoeff
#print axioms Hypersimplex.Degree.numerator_natDegree
#print axioms Hypersimplex.Degree.numerator_leadingCoeff
#print axioms Hypersimplex.Degree.numerator_leadingCoeff_pos
#print axioms Hypersimplex.Degree.degree_theorem
#print axioms Hypersimplex.Degree.numerator_real
