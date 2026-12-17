import Hypersimplex.Ownership
import Hypersimplex.Degree

/-!
# The counting bridge: from the opposite-parity charge to the sign condition (chapter 2)

PROOF-6.md, chapter 2, lines 187 to 222 (the capped count in both orientations, lines 200 to 214;
the counting sum at the active radius, the tie and the parity of the terms, lines 216 to 222),
and the tilt identity of line 230.

In plain words, this file proves the exact algebra that turns the counting lemma of chapter 2
into the sign condition (G). It proves no analytic estimate and uses no interval certificate.

* (1) Forward. For `0 < x < 1`, `S(x) = H(-x)/(1+x)^n = Σ_i E(i) (-x)^i`, absolutely convergent
  (`forward_series`). If the opposite-parity sum `Σ_{i + j odd} E(i) x^i` is below the central
  term `E(j) x^j`, then `(-1)^j S(x) > 0` (`forward_sign`); the same with the normalized ratio
  `R_opp = (opposite-parity sum)/(E(j) x^j) < 1` (`forward_sign_ratio`). The terms of even
  displacement are nonnegative because `E(i) ≥ 1` is a count (`one_le_E`).
* (2) Forward at a node. At a node `1 ≤ j < D`, `r_j < 1` holds exactly when `2jk + n < nk`
  (`gridR_lt_one_iff`; `r_j = 1` exactly at the tie `2jk + n = nk`, `tie_iff`). There the
  forward inequality at `x_j = r_j^k` gives `Ownership.SignG k n j` (`signG_forward`,
  `signG_forward_ratio`).
* (3) `E(i)` is the coefficient of `z^(ki)` in `(1 + z + ... + z^i)^n` and the number of capped
  vectors (`capped_count_forward`; line 203 with `B = 1`).
* (4) Reversed count. `Ehat(s) := (-1)^(n-1) E(-s-m)`, with `E` read as the polynomial
  `Numerator.EPoly` at a negative integer. It is the number of integer vectors in
  `[1, s+m-1]^n` with sum `k(s+m)` (`Ehat_eq_card`), hence a natural number (`Ehat_isNat`), and
  the coefficient of `z^(k(s+m)-n)` in `(1 + z + ... + z^(s+m-2))^n` (`Ehat_eq_coeff`; line 203
  with `B = c - 1`, see `reversed_bookkeeping`). For `2 ≤ k`, `2k ≤ n`, `Ehat(s) ≥ 1` for every
  `s` (`one_le_Ehat`).
* (5) Reversed series. As power series over `ℚ`, `(1 - X)^n Σ_s Ehat(s) X^s = Hrev(X)` with
  `Hrev = X^D H(1/X)` the reversed numerator (`genfun`; lines 209 to 214). For `0 < y < 1` the
  series `Σ_s Ehat(s) (-y)^s` converges absolutely to `Srev(y) = Hrev(-y)/(1+y)^n`
  (`reversed_series`), which equals `(-1)^D y^D/y^n S(1/y)` and
  `(-y)^D H(-1/y)/(1+y)^n` (`reversed_series_eq`). At a node with `r_j > 1` (exactly
  `nk < 2jk + n`), with active index `j_act = D - j` and `y_j = 1/x_j`, the reversed
  opposite-parity inequality gives `SignG k n j` (`signG_reversed`, `signG_reversed_ratio`),
  through `Reversal.sign_bridge`.
* (6) Owner form. At a tie `2jk + n = nk` (`r_j = 1`): `2j + c = n`, `λ = 4n/(n² - c²)`, which is
  below 1 when `n ≥ 5`, and the active index is `j ≥ k - 1` (`tie_facts`). So no tie lies in the
  domain of either counting owner (`tie_not_count65`, `tie_not_count129`). If the counting
  inequality (`CountIneq`: forward at `r_j < 1`, reversed at `r_j > 1`) holds at every node of
  the domain of `count65` or `count129`, that owner's statement `∀ k n j, dom → SignG` holds
  (`owner_signG_of_count`, `owner_count65`, `owner_count129`).
* (7) The tilt identity (line 230) for an arbitrary real tilt `θ`: the coefficient of `z^N` in
  `(1 + ... + z^(L-1))^n` equals `Z(θ)^n e^(θN) P`, where `Z(θ) = Σ_{i<L} e^(-θi)` and `P` is the
  probability that `n` independent variables with masses `e^(-θi)/Z(θ)` on `{0, ..., L-1}` sum
  to `N`, written as a finite sum over vectors (`tilt_identity`).

Non-vacuity. The node theorems are run at the pair `(k,n) = (10,20)`: at the forward node
`j = 1` the counting inequality is proved in Lean (`count_ten_twenty`; with `E(1) = 184756`,
`E(2) = 377379369`, `r_1 ∈ [0.331, 0.36]` from sine bounds, and a geometric tail), which gives
`SignG 10 20 1` through (2), and at the reversed node `j = 17` (`j_act = 1`) it gives
`SignG 10 20 17` through (5), since at `n = 2k` the reversed counts equal the forward counts
(`Ehat_eq_E_of_eq`) and `1/r_17 = r_1`. The counting owners themselves (ranks `k ≥ 65`) are not
evaluated here: their inequalities are the content of chapter 2 and its transcripts.
-/

open Polynomial Finset

namespace Hypersimplex.CountBridge

open Hypersimplex

/-! ## The parity lemma -/

/-- The opposite-parity sum `Σ_{i : i + j odd} f(i)`. -/
noncomputable def oppSum (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' i, if Odd (i + j) then f i else 0

/-- **The parity lemma.** If `f ≥ 0` is summable and the opposite-parity sum at `j` is below
`f(j)`, then `(-1)^j Σ_i (-1)^i f(i) > 0`: the central term is `f(j)`, the other terms of even
displacement are `≥ 0`, and only the terms of odd displacement can decrease the sum. -/
theorem parity_pos {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hfs : Summable f) (j : ℕ)
    (h : oppSum f j < f j) :
    0 < (-1 : ℝ) ^ j * ∑' i, (-1 : ℝ) ^ i * f i := by
  have hs1 : Summable (fun i => (-1 : ℝ) ^ i * f i) := by
    refine Summable.of_norm_bounded hfs fun i => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hf0 i)]
  have hso : Summable (fun i => if Odd (i + j) then f i else 0) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hfs
    · split_ifs
      · exact hf0 i
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact hf0 i
  have hsc : Summable (fun i => if i = j then f j else 0) := summable_of_ne_finset_zero
    (s := {j}) (fun i hi => by rw [Finset.mem_singleton] at hi; rw [if_neg hi])
  rw [← tsum_mul_left]
  have key : ∀ i, (if i = j then f j else 0) - (if Odd (i + j) then f i else 0) ≤
      (-1 : ℝ) ^ j * ((-1 : ℝ) ^ i * f i) := by
    intro i
    rw [← mul_assoc, ← pow_add]
    by_cases hij : i = j
    · subst hij
      have : ¬ Odd (i + i) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul i)
      rw [if_pos rfl, if_neg this, sub_zero, ← two_mul, pow_mul]
      norm_num
    · rw [if_neg hij, zero_sub]
      by_cases ho : Odd (j + i)
      · rw [if_pos (by rwa [add_comm]), ho.neg_one_pow]
        linarith
      · rw [if_neg (by rwa [add_comm]), (Nat.not_odd_iff_even.mp ho).neg_one_pow]
        linarith [hf0 i]
  have hle := Summable.tsum_le_tsum key (hsc.sub hso) (hs1.mul_left _)
  rw [Summable.tsum_sub hsc hso, tsum_ite_eq] at hle
  unfold oppSum at h
  linarith

/-- The parity lemma for a series `Σ a(i) (-y)^i` with `a ≥ 0` and `y > 0`: if the
opposite-parity sum `Σ_{i + j odd} a(i) y^i` is below `a(j) y^j`, the sum `A` of the series has
`(-1)^j A > 0`. -/
theorem sign_of_series {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {y A : ℝ} (hy0 : 0 < y)
    (hsn : Summable (fun i => ‖a i * (-y) ^ i‖)) (hA : HasSum (fun i => a i * (-y) ^ i) A)
    (j : ℕ) (h : oppSum (fun i => a i * y ^ i) j < a j * y ^ j) : 0 < (-1 : ℝ) ^ j * A := by
  have hf0 : ∀ i, 0 ≤ a i * y ^ i := fun i => mul_nonneg (ha i) (pow_nonneg hy0.le i)
  have hfs : Summable (fun i => a i * y ^ i) := by
    refine hsn.congr fun i => ?_
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg (ha i)]
  have := parity_pos hf0 hfs j h
  rw [← hA.tsum_eq]
  convert this using 3
  funext i
  rw [neg_pow]
  ring

/-! ## (1) Forward: the count series and the forward test -/

/-- The numerator `H = (1 - x)^n Σ_t E(t) x^t` read over `ℝ`. -/
noncomputable abbrev Hr (k n : ℕ) : ℝ[X] := (Numerator.numerator k n).map (Int.castRingHom ℝ)

/-- `Σ_{i : Fin n} [i < r] s = r s` for `r ≤ n`. -/
theorem sum_ite_lt {n r : ℕ} (hr : r ≤ n) (s : ℕ) :
    ∑ i : Fin n, (if (i : ℕ) < r then s else 0) = r * s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then s else 0) n]
  obtain ⟨q, rfl⟩ : ∃ q, n = r + q := ⟨n - r, by omega⟩
  rw [sum_range_add, sum_congr rfl (fun i hi => if_pos (mem_range.mp hi)),
    sum_congr rfl (fun i _ => if_neg (by omega : ¬ r + i < r))]
  simp

/-- `E(t) ≥ 0`: it is a count. -/
theorem E_nonneg {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) : 0 ≤ E k n t := by
  rw [← LatticeCount.card_capped_eq_E hk hkn t]
  positivity

/-- `E(t) ≥ 1`: the vector with `k` coordinates equal to `t` and the others `0` is counted. -/
theorem one_le_E {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) : 1 ≤ E k n t := by
  rw [← LatticeCount.card_capped_eq_E hk hkn t]
  have hmem : (fun i : Fin n => if (i : ℕ) < k then t else 0) ∈
      LatticeCount.capped n t (k * t) := by
    rw [LatticeCount.mem_capped]
    refine ⟨fun i => ?_, sum_ite_lt hkn t⟩
    split_ifs <;> omega
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  exact_mod_cast this

/-- `E(t) ≤ (t+1)^n`: at most every vector of `{0, ..., t}^n` is counted. -/
theorem E_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) : E k n t ≤ ((t + 1) ^ n : ℕ) := by
  rw [← LatticeCount.card_capped_eq_E hk hkn t]
  have h1 : (LatticeCount.capped n t (k * t)).card ≤
      (Fintype.piFinset fun _ : Fin n => range (t + 1)).card := Finset.card_filter_le _ _
  rw [Fintype.card_piFinset] at h1
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1

/-- **(1) The forward series.** For `0 < x < 1`, `Σ_i E(i) (-x)^i` converges absolutely and its
sum is `S(x) = H(-x)/(1+x)^n` (from `RootFilter.formulaF` and `Numerator.series_hasSum`). -/
theorem forward_series {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun i : ℕ => ‖(E k n i : ℝ) * (-x) ^ i‖) ∧
    HasSum (fun i : ℕ => (E k n i : ℝ) * (-x) ^ i) (Criterion.S (Hr k n) n x) :=
  ⟨(formulaF hk hkn hx0 hx1).1, Numerator.series_hasSum hk hkn hx0 hx1⟩

/-- **(1) The forward test.** For `0 < x < 1` and a natural `j`: if
`Σ_{i : i + j odd} E(i) x^i < E(j) x^j`, then `0 < (-1)^j S(x)`. -/
theorem forward_sign {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (j : ℕ) (h : oppSum (fun i => (E k n i : ℝ) * x ^ i) j < (E k n j : ℝ) * x ^ j) :
    0 < (-1 : ℝ) ^ j * Criterion.S (Hr k n) n x := by
  obtain ⟨hs, hS⟩ := forward_series hk hkn hx0 hx1
  exact sign_of_series (fun i => by exact_mod_cast E_nonneg hk hkn i) hx0 hs hS j h

/-- The normalized forward charge `R_opp(x, j) = (Σ_{i + j odd} E(i) x^i) / (E(j) x^j)`. -/
noncomputable def RoppF (k n j : ℕ) (x : ℝ) : ℝ :=
  oppSum (fun i => (E k n i : ℝ) * x ^ i) j / ((E k n j : ℝ) * x ^ j)

/-- `R_opp < 1` is the unnormalized inequality (the central term `E(j) x^j` is positive). -/
theorem lt_of_RoppF {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (j : ℕ)
    (h : RoppF k n j x < 1) :
    oppSum (fun i => (E k n i : ℝ) * x ^ i) j < (E k n j : ℝ) * x ^ j := by
  have h1 : (1 : ℝ) ≤ E k n j := by exact_mod_cast one_le_E hk hkn j
  have hpos : 0 < (E k n j : ℝ) * x ^ j := mul_pos (by linarith) (pow_pos hx0 j)
  rwa [RoppF, div_lt_one hpos] at h

/-- **(1), normalized form.** For `0 < x < 1`: `R_opp(x, j) < 1` implies `0 < (-1)^j S(x)`. -/
theorem forward_sign_ratio {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (j : ℕ) (h : RoppF k n j x < 1) :
    0 < (-1 : ℝ) ^ j * Criterion.S (Hr k n) n x :=
  forward_sign hk hkn hx0 hx1 j (lt_of_RoppF hk hkn hx0 j h)

/-! ## (2) Forward at a node -/

/-- **(2) Which nodes are forward.** At a node `1 ≤ j < D`: `r_j < 1` exactly when
`2jk + n < nk` (that is `2j + c < n`). -/
theorem gridR_lt_one_iff {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    gridR k n j < 1 ↔ 2 * j * k + n < n * k := by
  have hjk := Reversal.node_mul_lt hk hj (by omega : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1)
  rw [lt_iff_le_and_ne, gridR_le_one_iff hj hjk, Ne, gridR_eq_one_iff hj hjk]
  omega

/-- At a node `1 ≤ j < D`: `r_j > 1` exactly when `nk < 2jk + n` (the reversed half apart from
the tie). -/
theorem one_lt_gridR_iff {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    1 < gridR k n j ↔ n * k < 2 * j * k + n := by
  have hjk := Reversal.node_mul_lt hk hj (by omega : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1)
  rw [← not_le, gridR_le_one_iff hj hjk]
  omega

/-- At a node `1 ≤ j < D`: the tie `r_j = 1` is exactly `2jk + n = nk`. -/
theorem tie_iff {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    gridR k n j = 1 ↔ 2 * j * k + n = n * k :=
  gridR_eq_one_iff hj (Reversal.node_mul_lt hk hj (by omega))

/-- From the `S` form to `SignG`: `(1 + x_j)^n > 0`, and `hStar = numerator` for `1 ≤ k < n`. -/
theorem signG_of_S {k n j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hx : 0 < gridR k n j ^ k)
    (h : 0 < (-1 : ℝ) ^ j * Criterion.S (Hr k n) n (gridR k n j ^ k)) :
    Ownership.SignG k n j := by
  rw [Ownership.SignG, Main.hStar_eq_numerator hk hkn]
  exact (Main.eval_sign_iff_S_sign _ n j (by linarith)).mpr h

/-- **(2) Forward at a node.** For `1 ≤ k < n` and a node `1 ≤ j < D` with `r_j < 1`: if the
forward opposite-parity inequality holds at `x_j = r_j^k`, then `SignG k n j`. -/
theorem signG_forward {k n j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (hr : gridR k n j < 1)
    (h : oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
      (E k n j : ℝ) * (gridR k n j ^ k) ^ j) :
    Ownership.SignG k n j := by
  have hr0 := (Reversal.grid_node (n := n) (by omega : 0 < k) hj (by omega)).2.2.2
  have hx0 : 0 < gridR k n j ^ k := pow_pos hr0 k
  have hx1 : gridR k n j ^ k < 1 := pow_lt_one₀ hr0.le hr (by omega)
  exact signG_of_S hk hkn hx0 (forward_sign hk hkn.le hx0 hx1 j h)

/-- **(2), normalized form.** At a forward node: `R_opp(x_j, j) < 1` implies `SignG k n j`. -/
theorem signG_forward_ratio {k n j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (hr : gridR k n j < 1)
    (h : RoppF k n j (gridR k n j ^ k) < 1) : Ownership.SignG k n j := by
  have hr0 := (Reversal.grid_node (n := n) (by omega : 0 < k) hj (by omega)).2.2.2
  exact signG_forward hk hkn hj hjD hr (lt_of_RoppF hk hkn.le (pow_pos hr0 k) j h)

/-- On the forward side the active index of `Ownership` is `j`. -/
theorem jAct_of_lt_one {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < Ownership.degD k n)
    (hr : gridR k n j < 1) : Ownership.jAct k n j = j := by
  have h := (gridR_lt_one_iff hk hj hjD).mp hr
  rw [Ownership.jAct, if_pos (by unfold Ownership.Forward; omega)]

/-! ## (3) The capped count, forward -/

/-- **(3)** `E(i)` is the coefficient of `z^(k i)` in `(1 + z + ... + z^i)^n`, and the number of
vectors of `{0, ..., i}^n` with sum `k i` (line 203 with `B = 1`). -/
theorem capped_count_forward {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : ℕ) :
    E k n i = ((∑ a ∈ range (i + 1), (X : ℤ[X]) ^ a) ^ n).coeff (k * i) ∧
    E k n i = ((LatticeCount.capped n i (k * i)).card : ℤ) :=
  ⟨E_eq_coeff hk hkn i, (LatticeCount.card_capped_eq_E hk hkn i).symm⟩

/-! ## (4) The reversed count -/

/-- `Ehat(s) = (-1)^(n-1) E(-s-m)`, `m = ⌈n/k⌉₊`, with `E` read as the polynomial
`Numerator.EPoly k n` (line 205). -/
noncomputable def Ehat (k n s : ℕ) : ℚ :=
  (-1) ^ (n - 1) * (Numerator.EPoly k n).eval (-(s : ℚ) - (⌈(n : ℝ) / k⌉₊ : ℚ))

/-- **(4)** For `1 ≤ k < n`: `Ehat(s)` is the number of integer vectors in `[1, s+m-1]^n` with
sum `k(s+m)` (the interior count at dilation `s + m`, `Degree.card_interior_eq_EPoly`). -/
theorem Ehat_eq_card {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (s : ℕ) :
    Ehat k n s = ((LatticeCount.interior n (s + ⌈(n : ℝ) / k⌉₊)
      (k * (s + ⌈(n : ℝ) / k⌉₊))).card : ℚ) := by
  have hm := Reversal.two_le_ceil (by omega : 0 < k) hkn
  rw [Degree.card_interior_eq_EPoly hk (by omega) (by omega), Ehat]
  push_cast
  ring_nf

/-- **(4)** `Ehat(s)` is a natural number. -/
theorem Ehat_isNat {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (s : ℕ) : ∃ N : ℕ, Ehat k n s = N :=
  ⟨_, Ehat_eq_card hk hkn s⟩

/-- **(4)** For `1 ≤ k < n`: `Ehat(s)` is the coefficient of `z^(k(s+m) - n)` in
`(1 + z + ... + z^(s+m-2))^n` (line 203 with `B = c - 1`). -/
theorem Ehat_eq_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (s : ℕ) :
    Ehat k n s = ((∑ a ∈ range (s + ⌈(n : ℝ) / k⌉₊ - 1), (X : ℚ[X]) ^ a) ^ n).coeff
      (k * (s + ⌈(n : ℝ) / k⌉₊) - n) := by
  have hm := Reversal.two_le_ceil (by omega : 0 < k) hkn
  have h1 := LatticeCount.le_mul_ceil (n := n) hk
  rw [Ehat_eq_card hk hkn s, LatticeCount.card_interior_eq_coeff (by omega)]
  calc n ≤ k * ⌈(n : ℝ) / k⌉₊ := h1
    _ ≤ k * (s + ⌈(n : ℝ) / k⌉₊) := Nat.mul_le_mul_left k (by omega)

/-- The bookkeeping of line 201 in reversal: with `v = s + m - c` and `B = c - 1`, the cap
`v + B - 1` is `s + m - 2` and the degree `k v` is `k(s+m) - n`. -/
theorem reversed_bookkeeping {k n : ℕ} (hk : 0 < k) (s : ℕ) :
    ((s : ℝ) + ⌈(n : ℝ) / k⌉₊ - n / k) + ((n : ℝ) / k - 1) - 1 = (s : ℝ) + ⌈(n : ℝ) / k⌉₊ - 2 ∧
    (k : ℝ) * ((s : ℝ) + ⌈(n : ℝ) / k⌉₊ - n / k) = k * ((s : ℝ) + ⌈(n : ℝ) / k⌉₊) - n := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · ring
  · field_simp

/-- A point of the interior count at dilation `s + m`: the witness of `LatticeCount` at `m`
(coordinates `1` and `2`, sum `k m`) with `s` added to `k` of its coordinates. -/
theorem interior_witness {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (s : ℕ) :
    (fun i : Fin n => LatticeCount.witness n (k * ⌈(n : ℝ) / k⌉₊ - n) i +
        (if (i : ℕ) < k then s else 0)) ∈
      LatticeCount.interior n (s + ⌈(n : ℝ) / k⌉₊) (k * (s + ⌈(n : ℝ) / k⌉₊)) := by
  have hw := LatticeCount.witness_mem_interior hk hkn
  rw [LatticeCount.mem_interior] at hw ⊢
  obtain ⟨hb, hsum⟩ := hw
  refine ⟨fun i => ?_, ?_⟩
  · have := hb i
    split_ifs <;> omega
  · rw [sum_add_distrib, hsum, sum_ite_lt (by omega) s]
    ring

/-- **(4)** For `2 ≤ k` and `2k ≤ n`: `Ehat(s) ≥ 1` for every `s`. -/
theorem one_le_Ehat {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (s : ℕ) : 1 ≤ Ehat k n s := by
  rw [Ehat_eq_card (by omega) (by omega) s]
  have := Finset.card_pos.mpr ⟨_, interior_witness hk hkn s⟩
  exact_mod_cast this

/-- `Ehat(s) ≤ (s+m)^n` (used for absolute convergence). -/
theorem Ehat_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (s : ℕ) :
    Ehat k n s ≤ (((s + ⌈(n : ℝ) / k⌉₊) ^ n : ℕ) : ℚ) := by
  rw [Ehat_eq_card hk hkn s]
  have h1 : (LatticeCount.interior n (s + ⌈(n : ℝ) / k⌉₊) (k * (s + ⌈(n : ℝ) / k⌉₊))).card ≤
      (Fintype.piFinset fun _ : Fin n => Icc 1 (s + ⌈(n : ℝ) / k⌉₊ - 1)).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset] at h1
  simp only [Nat.card_Icc, prod_const, card_univ, Fintype.card_fin] at h1
  have h2 : (s + ⌈(n : ℝ) / k⌉₊ - 1 + 1 - 1) ^ n ≤ (s + ⌈(n : ℝ) / k⌉₊) ^ n :=
    Nat.pow_le_pow_left (by omega) n
  exact_mod_cast h1.trans h2

/-- At `n = 2k` (so `m = 2`) the reversed counts are the forward counts: `Ehat(s) = E(s)`. -/
theorem Ehat_eq_E_of_eq {k n : ℕ} (hk : 2 ≤ k) (hn : n = 2 * k) (s : ℕ) :
    Ehat k n s = (E k n s : ℚ) := by
  have hm : ⌈(n : ℝ) / k⌉₊ = 2 := (LatticeCount.ceil_eq_two_iff (by omega) (by omega)).mpr hn
  rw [Ehat_eq_card (by omega) (by omega) s, hm,
    LatticeCount.card_interior_eq_card_capped (by omega) (by rw [hn]; nlinarith),
    show s + 2 - 2 = s by omega, show k * (s + 2) - n = k * s by rw [hn]; ring_nf; omega,
    ← LatticeCount.card_capped_eq_E (by omega) (by omega) s]
  push_cast
  rfl

/-! ## (5) The reversed series and its bridge -/

/-- `Reciprocity.seqB (EPoly) t = (-1)^(n-1) · (0 for t < m, Ehat(t - m) for t ≥ m)`: the
reflected counts vanish below `m` (line 209). -/
theorem seqB_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    Reciprocity.seqB (Numerator.EPoly k n) t =
      (-1) ^ (n - 1) * (if ⌈(n : ℝ) / k⌉₊ ≤ t then Ehat k n (t - ⌈(n : ℝ) / k⌉₊) else 0) := by
  have hm := Reversal.two_le_ceil (by omega : 0 < k) hkn
  have hsq : ((-1 : ℚ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  unfold Reciprocity.seqB
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_pos rfl, if_neg (by omega), mul_zero]
  rw [if_neg ht0]
  by_cases htm : ⌈(n : ℝ) / k⌉₊ ≤ t
  · rw [if_pos htm, Ehat, ← mul_assoc, hsq, one_mul, Nat.cast_sub htm]
    ring_nf
  · rw [if_neg htm, mul_zero]
    have h1 := Degree.card_interior_eq_EPoly (k := k) (n := n) (t := t) hk (by omega) (by omega)
    rw [LatticeCount.card_interior_of_lt_ceil hk (by omega), Nat.cast_zero] at h1
    have h2 := congrArg (fun z => (-1 : ℚ) ^ (n - 1) * z) h1
    simp only [mul_zero] at h2
    rw [← mul_assoc, hsq, one_mul] at h2
    exact h2.symm

/-- `Σ_t seqB(t) X^t = (-1)^(n-1) X^m Σ_s Ehat(s) X^s`. -/
theorem mk_seqB {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    PowerSeries.mk (Reciprocity.seqB (Numerator.EPoly k n)) =
      PowerSeries.C ((-1 : ℚ) ^ (n - 1)) *
        (PowerSeries.X ^ ⌈(n : ℝ) / k⌉₊ * PowerSeries.mk (Ehat k n)) := by
  ext t
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    seqB_eq hk hkn t]
  split_ifs <;> simp [PowerSeries.coeff_mk]

/-- The coefficients of `H` over `ℚ` are the `h i` of `Reciprocity`. -/
theorem numQ_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : ℕ) :
    ((Numerator.numerator k n).map (Int.castRingHom ℚ)).coeff i =
      Reciprocity.hcoef (n - 1) (Numerator.EPoly k n) i := by
  rw [Degree.numerator_map_eq_numPoly hk hkn,
    Reciprocity.numPoly_coeff _ _ (Numerator.EPoly_natDegree_le k n)]

/-- The coefficient form of `genfun`, through `Reciprocity.coeff_lhs`. -/
theorem genfun_coeff {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (N : ℕ) :
    PowerSeries.coeff N ((1 - PowerSeries.X) ^ n * PowerSeries.mk (Ehat k n)) =
      ((Numerator.numerator k n).map (Int.castRingHom ℚ)).reverse.coeff N := by
  have hm := Reversal.two_le_ceil (by omega : 0 < k) (by omega : k < n)
  have hmn := (Degree.ceil_facts hk hkn).2.1
  have hn1 : n - 1 + 1 = n := by omega
  have hsq : ((-1 : ℚ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h1 := Reciprocity.coeff_lhs (n - 1) (Numerator.EPoly k n)
    (Numerator.EPoly_natDegree_le k n) (N + ⌈(n : ℝ) / k⌉₊)
  rw [hn1, mk_seqB (by omega) (by omega)] at h1
  have e : (1 - PowerSeries.X) ^ n * (PowerSeries.C ((-1 : ℚ) ^ (n - 1)) *
      (PowerSeries.X ^ ⌈(n : ℝ) / k⌉₊ * PowerSeries.mk (Ehat k n))) =
      PowerSeries.C ((-1 : ℚ) ^ (n - 1)) * (PowerSeries.X ^ ⌈(n : ℝ) / k⌉₊ *
        ((1 - PowerSeries.X) ^ n * PowerSeries.mk (Ehat k n))) := by ring
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul] at h1
  have h2 : PowerSeries.coeff N ((1 - PowerSeries.X) ^ n * PowerSeries.mk (Ehat k n)) =
      if N + ⌈(n : ℝ) / k⌉₊ ≤ n then
        Reciprocity.hcoef (n - 1) (Numerator.EPoly k n) (n - (N + ⌈(n : ℝ) / k⌉₊)) else 0 := by
    have h3 := congrArg (fun z => (-1 : ℚ) ^ (n - 1) * z) h1
    rw [← mul_assoc, hsq, one_mul] at h3
    rw [h3]
    split_ifs with ha hb hb
    · rw [← mul_assoc, hsq, one_mul]
    · exact absurd ha.2 hb
    · exact absurd ⟨by omega, hb⟩ ha
    · rw [mul_zero]
  rw [h2, Polynomial.coeff_reverse, natDegree_map_eq_of_injective (RingHom.injective_int _),
    Degree.numerator_natDegree hk hkn]
  by_cases hN : N + ⌈(n : ℝ) / k⌉₊ ≤ n
  · rw [if_pos hN, revAt_le (by omega), numQ_coeff (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hN, revAt_eq_self_of_lt (by omega)]
    symm
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), Degree.numerator_natDegree hk hkn]
    omega

/-- **(5) The generating function of the reversed counts** (lines 209 to 214). For `2 ≤ k`,
`2k ≤ n`, as power series over `ℚ`: `(1 - X)^n Σ_s Ehat(s) X^s = Hrev(X)`, where
`Hrev = X^D H(1/X)` is the reversal of the numerator (degree `D`). -/
theorem genfun {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (1 - PowerSeries.X) ^ n * PowerSeries.mk (Ehat k n) =
      ((((Numerator.numerator k n).map (Int.castRingHom ℚ)).reverse : ℚ[X]) : PowerSeries ℚ) := by
  ext N
  rw [genfun_coeff hk hkn, Polynomial.coeff_coe]

theorem map_genfun (k n : ℕ) :
    PowerSeries.map (Rat.castHom ℝ) ((1 - PowerSeries.X) ^ n * PowerSeries.mk (Ehat k n)) =
      (1 - PowerSeries.X) ^ n * PowerSeries.mk (fun s => (Ehat k n s : ℝ)) := by
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
  congr 1

/-- `genfun` over `ℝ`, coefficient by coefficient. -/
theorem genfun_coeff_real {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (N : ℕ) :
    PowerSeries.coeff N ((((1 - X) ^ n : ℝ[X]) : PowerSeries ℝ) *
      PowerSeries.mk (fun s => (Ehat k n s : ℝ))) = (Hr k n).reverse.coeff N := by
  rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, ← map_genfun,
    PowerSeries.coeff_map, genfun_coeff hk hkn, Polynomial.coeff_reverse, Polynomial.coeff_reverse,
    natDegree_map_eq_of_injective (RingHom.injective_int _),
    natDegree_map_eq_of_injective (RingHom.injective_int _), coeff_map, coeff_map]
  simp

theorem summable_shift_pow {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (m n : ℕ) :
    Summable (fun s : ℕ => (((s + m) ^ n : ℕ) : ℝ) * y ^ s) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n (r := y)
    (by rw [Real.norm_of_nonneg hy0.le]; exact hy1)
  have h2 := (summable_nat_add_iff m).mpr h
  have h3 := h2.mul_left (y ^ m)⁻¹
  refine h3.congr fun s => ?_
  push_cast
  rw [pow_add]
  field_simp

/-- **(5) The reversed series.** For `2 ≤ k`, `2k ≤ n` and `0 < y < 1`, `Σ_s Ehat(s) (-y)^s`
converges absolutely and its sum is `Srev(y) = Hrev(-y)/(1+y)^n`. -/
theorem reversed_series {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    Summable (fun s : ℕ => ‖(Ehat k n s : ℝ) * (-y) ^ s‖) ∧
    HasSum (fun s : ℕ => (Ehat k n s : ℝ) * (-y) ^ s) (Criterion.S (Hr k n).reverse n y) := by
  have hE0 : ∀ s, (0 : ℝ) ≤ Ehat k n s := fun s => by
    have := one_le_Ehat hk hkn s
    exact_mod_cast (by linarith : (0 : ℚ) ≤ Ehat k n s)
  have hnorm : ∀ s, ‖(Ehat k n s : ℝ) * (-y) ^ s‖ = (Ehat k n s : ℝ) * y ^ s := fun s => by
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg (hE0 s)]
  have hsn : Summable (fun s : ℕ => ‖(Ehat k n s : ℝ) * (-y) ^ s‖) := by
    refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_)
      (summable_shift_pow hy0 hy1 ⌈(n : ℝ) / k⌉₊ n)
    rw [hnorm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy0.le s)
    exact_mod_cast Ehat_le (by omega) (by omega) s
  refine ⟨hsn, ?_⟩
  have hs := hsn.of_norm
  have h1 := Numerator.hasSum_coeff_mul ((1 - X) ^ n : ℝ[X]) (fun s => (Ehat k n s : ℝ)) hs.hasSum
  simp only [genfun_coeff_real hk hkn] at h1
  have h2 := h1.unique (Numerator.hasSum_coeff_eval (Hr k n).reverse (-y))
  rw [eval_pow, eval_sub, eval_one, eval_X, sub_neg_eq_add] at h2
  have hpos : (0 : ℝ) < (1 + y) ^ n := by positivity
  have hval : ∑' s : ℕ, (Ehat k n s : ℝ) * (-y) ^ s = Criterion.S (Hr k n).reverse n y := by
    unfold Criterion.S
    rw [← h2]
    field_simp
  rw [← hval]
  exact hs.hasSum

/-- **(5) The tie to the numerator at `-1/y`** (lines 208 to 214 with Reversal). For `2 ≤ k`,
`2k ≤ n`, `0 < y < 1`, `D = n - m`:
`Σ_s Ehat(s)(-y)^s = Srev(y) = (-1)^D y^D/y^n S(1/y) = (-y)^D H(-1/y)/(1+y)^n`. -/
theorem reversed_series_eq {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    ∑' s : ℕ, (Ehat k n s : ℝ) * (-y) ^ s = Criterion.S (Hr k n).reverse n y ∧
    ∑' s : ℕ, (Ehat k n s : ℝ) * (-y) ^ s =
      (-1) ^ (n - ⌈(n : ℝ) / k⌉₊) * y ^ (n - ⌈(n : ℝ) / k⌉₊) / y ^ n *
        Criterion.S (Hr k n) n (1 / y) ∧
    ∑' s : ℕ, (Ehat k n s : ℝ) * (-y) ^ s =
      (-y) ^ (n - ⌈(n : ℝ) / k⌉₊) * (Hr k n).eval (-(1 / y)) / (1 + y) ^ n := by
  have h0 := (reversed_series hk hkn hy0 hy1).2.tsum_eq
  have hdeg := (Degree.numerator_real hk hkn).1
  refine ⟨h0, h0.trans (Reversal.Srev_eq hdeg hy0), ?_⟩
  rw [h0, Criterion.S, Reversal.reverse_eval _ (neg_ne_zero.mpr hy0.ne'), hdeg,
    one_div_neg_eq_neg_one_div]

/-- **(5) The reversed test.** For `0 < y < 1` and a natural `j'`: if
`Σ_{s : s + j' odd} Ehat(s) y^s < Ehat(j') y^(j')`, then `0 < (-1)^(j') Srev(y)`. -/
theorem reversed_sign {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) (j' : ℕ)
    (h : oppSum (fun s => (Ehat k n s : ℝ) * y ^ s) j' < (Ehat k n j' : ℝ) * y ^ j') :
    0 < (-1 : ℝ) ^ j' * Criterion.S (Hr k n).reverse n y := by
  obtain ⟨hs, hS⟩ := reversed_series hk hkn hy0 hy1
  have hE0 : ∀ s, (0 : ℝ) ≤ Ehat k n s := fun s => by
    have := one_le_Ehat hk hkn s
    exact_mod_cast (by linarith : (0 : ℚ) ≤ Ehat k n s)
  exact sign_of_series hE0 hy0 hs hS j' h

/-- The normalized reversed charge `(Σ_{s + j odd} Ehat(s) y^s) / (Ehat(j) y^j)`. -/
noncomputable def RoppR (k n j : ℕ) (y : ℝ) : ℝ :=
  oppSum (fun s => (Ehat k n s : ℝ) * y ^ s) j / ((Ehat k n j : ℝ) * y ^ j)

theorem lt_of_RoppR {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) {y : ℝ} (hy0 : 0 < y) (j : ℕ)
    (h : RoppR k n j y < 1) :
    oppSum (fun s => (Ehat k n s : ℝ) * y ^ s) j < (Ehat k n j : ℝ) * y ^ j := by
  have h1 : (1 : ℝ) ≤ Ehat k n j := by exact_mod_cast one_le_Ehat hk hkn j
  have hpos : 0 < (Ehat k n j : ℝ) * y ^ j := mul_pos (by linarith) (pow_pos hy0 j)
  rwa [RoppR, div_lt_one hpos] at h

/-- **(5), normalized form of the reversed test.** -/
theorem reversed_sign_ratio {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) (j' : ℕ) (h : RoppR k n j' y < 1) :
    0 < (-1 : ℝ) ^ j' * Criterion.S (Hr k n).reverse n y :=
  reversed_sign hk hkn hy0 hy1 j' (lt_of_RoppR hk hkn hy0 j' h)

/-- **(5) Reversed at a node.** For `2 ≤ k`, `2k ≤ n` and a node `j < D` with `r_j > 1`: with the
active index `j_act = D - j` and `y_j = 1/x_j = 1/r_j^k`, if
`Σ_{s : s + j_act odd} Ehat(s) y_j^s < Ehat(j_act) y_j^(j_act)`, then `SignG k n j`. -/
theorem signG_reversed {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (hr : 1 < gridR k n j)
    (h : oppSum (fun s => (Ehat k n s : ℝ) * (1 / gridR k n j ^ k) ^ s)
        (n - ⌈(n : ℝ) / k⌉₊ - j) <
      (Ehat k n (n - ⌈(n : ℝ) / k⌉₊ - j) : ℝ) *
        (1 / gridR k n j ^ k) ^ (n - ⌈(n : ℝ) / k⌉₊ - j)) :
    Ownership.SignG k n j := by
  have hx1 : 1 < gridR k n j ^ k := one_lt_pow₀ hr (by omega)
  have hx0 : 0 < gridR k n j ^ k := by linarith
  have hy0 : 0 < 1 / gridR k n j ^ k := by positivity
  have hy1 : 1 / gridR k n j ^ k < 1 := by rw [div_lt_one hx0]; exact hx1
  have hrev := reversed_sign hk hkn hy0 hy1 _ h
  have hdeg := (Degree.numerator_real hk hkn).1
  have hb := (Reversal.sign_bridge (n := n) hdeg (j := j) (by omega) hx0).mp hrev
  exact signG_of_S (by omega) (by omega) hx0 hb

/-- **(5), normalized form at a node.** -/
theorem signG_reversed_ratio {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (hr : 1 < gridR k n j)
    (h : RoppR k n (n - ⌈(n : ℝ) / k⌉₊ - j) (1 / gridR k n j ^ k) < 1) :
    Ownership.SignG k n j := by
  have hx1 : 1 < gridR k n j ^ k := one_lt_pow₀ hr (by omega)
  have hy0 : 0 < 1 / gridR k n j ^ k := by
    have : 0 < gridR k n j ^ k := by linarith
    positivity
  exact signG_reversed hk hkn hjD hr (lt_of_RoppR hk hkn hy0 _ h)

/-- On the reversed side the active index of `Ownership` is `D - j`. -/
theorem jAct_of_one_lt {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < Ownership.degD k n)
    (hr : 1 < gridR k n j) : Ownership.jAct k n j = Ownership.degD k n - j := by
  have h := (one_lt_gridR_iff hk hj hjD).mp hr
  rw [Ownership.jAct, if_neg (by unfold Ownership.Forward; omega)]

/-! ## (6) The owner form -/

theorem lam0_ge_four (c : ℝ) : 4 ≤ Ownership.lam0 c := by
  unfold Ownership.lam0; split_ifs <;> norm_num

/-- **(6) The tie.** For `2 ≤ k`, `2k ≤ n` and `2jk + n = nk` (that is `r_j = 1` at a node,
`tie_iff`): `2j + c = n`, `λ = 4n/(n² - c²)`, `λ < 1` when `n ≥ 5`, and the active index is
`j_act = j ≥ k - 1`. -/
theorem tie_facts {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (htie : 2 * j * k + n = n * k) :
    2 * (j : ℝ) + Ownership.ratio k n = n ∧
    Ownership.lam k n j = 4 * n / ((n : ℝ) ^ 2 - Ownership.ratio k n ^ 2) ∧
    (5 ≤ n → Ownership.lam k n j < 1) ∧
    Ownership.jAct k n j = j ∧ k ≤ j + 1 := by
  have hF : Ownership.Forward k n j := by unfold Ownership.Forward; omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnR : (2 * k : ℝ) ≤ n := by exact_mod_cast hkn
  have htR : 2 * (j : ℝ) * k + n = n * k := by exact_mod_cast htie
  have hc : Ownership.ratio k n = n / k := rfl
  have h1 : 2 * (j : ℝ) + Ownership.ratio k n = n := by
    rw [hc]
    field_simp
    linarith
  have hcle : Ownership.ratio k n ≤ n / 2 := by
    rw [hc, div_le_div_iff₀ hk0 (by norm_num)]
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hc0 : 0 < Ownership.ratio k n := by rw [hc]; apply div_pos <;> linarith
  have hjR : (j : ℝ) = (n - Ownership.ratio k n) / 2 := by linarith
  have hprod : (j : ℝ) * (j + Ownership.ratio k n) =
      ((n : ℝ) ^ 2 - Ownership.ratio k n ^ 2) / 4 := by
    rw [hjR]; ring
  have hlam : Ownership.lam k n j = 4 * n / ((n : ℝ) ^ 2 - Ownership.ratio k n ^ 2) := by
    rw [Ownership.lam, Ownership.uAct, if_pos hF, hprod, div_div_eq_mul_div]
    ring
  refine ⟨h1, hlam, fun hn5 => ?_, by rw [Ownership.jAct, if_pos hF], ?_⟩
  · have hn6 : 6 ≤ n := by
      by_contra hcon
      have hk2 : k = 2 := by omega
      subst hk2
      omega
    have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    have hpos : 0 < (n : ℝ) ^ 2 - Ownership.ratio k n ^ 2 := by nlinarith
    rw [hlam, div_lt_one hpos]
    nlinarith
  · by_contra hcon
    have hcon' : j + 2 ≤ k := by omega
    nlinarith

/-- **(6)** No tie lies in the domain of the counting owner `count65`: there `k ≥ 65`, so a tie
would have active index `j ≥ 64` and `λ < 1`, and the domain asks `j_act ∈ {1, 2}` or `λ ≥ 12`. -/
theorem tie_not_count65 {k n j : ℕ} (h : Ownership.Owner.count65.dom k n j) :
    2 * j * k + n ≠ n * k := by
  intro htie
  obtain ⟨⟨hk, hkn, _, _⟩, h65, _, _, hcl⟩ := h
  obtain ⟨_, _, hlam, hjA, hkj⟩ := tie_facts hk hkn htie
  have hl := hlam (by omega)
  rcases hcl with h1 | h2 | h3
  · omega
  · omega
  · linarith

/-- **(6)** No tie lies in the domain of the counting owner `count129`: there `k ≥ 129`, and the
domain asks `j_act ∈ {1, 2}` or `λ ≥ Λ₀(c) ≥ 4`. -/
theorem tie_not_count129 {k n j : ℕ} (h : Ownership.Owner.count129.dom k n j) :
    2 * j * k + n ≠ n * k := by
  intro htie
  obtain ⟨⟨hk, hkn, _, _⟩, h129, hcl⟩ := h
  obtain ⟨_, _, hlam, hjA, hkj⟩ := tie_facts hk hkn htie
  have hl := hlam (by omega)
  rcases hcl with h1 | h2 | h3
  · omega
  · omega
  · linarith [lam0_ge_four (Ownership.ratio k n)]

/-- The counting inequality at node `j`, in the orientation of the node: the forward
opposite-parity inequality at `x_j` if `r_j < 1`, the reversed one at `y_j = 1/x_j` with active
index `D - j` if `r_j > 1`. -/
def CountIneq (k n j : ℕ) : Prop :=
  (gridR k n j < 1 →
    oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
      (E k n j : ℝ) * (gridR k n j ^ k) ^ j) ∧
  (1 < gridR k n j →
    oppSum (fun s => (Ehat k n s : ℝ) * (1 / gridR k n j ^ k) ^ s) (Ownership.degD k n - j) <
      (Ehat k n (Ownership.degD k n - j) : ℝ) *
        (1 / gridR k n j ^ k) ^ (Ownership.degD k n - j))

/-- **(6)** At a grid node that is not a tie, the counting inequality gives `SignG`. -/
theorem signG_of_countIneq {k n j : ℕ} (hN : Ownership.GridNode k n j)
    (htie : 2 * j * k + n ≠ n * k) (h : CountIneq k n j) : Ownership.SignG k n j := by
  obtain ⟨hk, hkn, hj, hjD⟩ := hN
  have hjD' : j < n - ⌈(n : ℝ) / k⌉₊ := hjD
  rcases lt_trichotomy (2 * j * k + n) (n * k) with hlt | heq | hgt
  · have hr := (gridR_lt_one_iff (by omega) hj hjD').mpr hlt
    exact signG_forward (by omega) (by omega) hj hjD' hr (h.1 hr)
  · exact absurd heq htie
  · have hr := (one_lt_gridR_iff (by omega) hj hjD').mpr hgt
    exact signG_reversed hk hkn hjD' hr (h.2 hr)

/-- **(6) The owner form.** For either counting owner (`count65` or `count129` of
`Ownership`): if the counting inequality holds at every node of its domain, the owner's
statement `∀ k n j, dom k n j → SignG k n j` holds. No tie needs to be excluded by hand. -/
theorem owner_signG_of_count {o : Ownership.Owner}
    (ho : o = Ownership.Owner.count65 ∨ o = Ownership.Owner.count129)
    (h : ∀ k n j, o.dom k n j → CountIneq k n j) :
    ∀ k n j, o.dom k n j → Ownership.SignG k n j := by
  intro k n j hd
  rcases ho with rfl | rfl
  · exact signG_of_countIneq hd.1 (tie_not_count65 hd) (h k n j hd)
  · exact signG_of_countIneq hd.1 (tie_not_count129 hd) (h k n j hd)

/-- **(6)** The owner `count65` (ranks 65 to 128 from `22k`). -/
theorem owner_count65 (h : ∀ k n j, Ownership.Owner.count65.dom k n j → CountIneq k n j) :
    ∀ k n j, Ownership.Owner.count65.dom k n j → Ownership.SignG k n j :=
  owner_signG_of_count (Or.inl rfl) h

/-- **(6)** The owner `count129` (ranks from 129). -/
theorem owner_count129 (h : ∀ k n j, Ownership.Owner.count129.dom k n j → CountIneq k n j) :
    ∀ k n j, Ownership.Owner.count129.dom k n j → Ownership.SignG k n j :=
  owner_signG_of_count (Or.inr rfl) h

/-! ## (7) The tilt identity (line 230) -/

/-- The normalizer `Z(θ) = Σ_{i<L} e^(-θ i)`. -/
noncomputable def tiltZ (θ : ℝ) (L : ℕ) : ℝ := ∑ l ∈ range L, Real.exp (-θ * l)

/-- The vectors of `{0, ..., L-1}^n` with coordinate sum `N`. -/
def tiltVecs (L n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => range L).filter (fun a => ∑ i, a i = N)

/-- The probability that `n` independent variables with masses `e^(-θ i)/Z(θ)` on
`{0, ..., L-1}` sum to `N`: the sum over vectors of the product of the normalized masses. -/
noncomputable def tiltProb (θ : ℝ) (L n N : ℕ) : ℝ :=
  ∑ a ∈ tiltVecs L n N, ∏ i, Real.exp (-θ * a i) / tiltZ θ L

theorem tiltZ_pos (θ : ℝ) {L : ℕ} (hL : 1 ≤ L) : 0 < tiltZ θ L :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_range.mpr hL⟩

/-- **(7) The tilt identity.** For every real `θ` (in particular `θ ≥ 0`) and `L ≥ 1`: the
coefficient of `z^N` in `(1 + z + ... + z^(L-1))^n` is `Z(θ)^n e^(θ N) P`, with `P` the tilted
probability that the sum is `N`. -/
theorem tilt_identity (θ : ℝ) {L : ℕ} (hL : 1 ≤ L) (n N : ℕ) :
    ((∑ a ∈ range L, (X : ℝ[X]) ^ a) ^ n).coeff N =
      tiltZ θ L ^ n * Real.exp (θ * N) * tiltProb θ L n N := by
  have hZ := tiltZ_pos θ hL
  have hcard := LatticeCount.card_capped_eq_coeff (R := ℝ) n (L - 1) N
  rw [Nat.sub_add_cancel hL] at hcard
  have hvecs : LatticeCount.capped n (L - 1) N = tiltVecs L n N := by
    unfold LatticeCount.capped tiltVecs
    rw [Nat.sub_add_cancel hL]
  rw [← hcard, hvecs]
  have hterm : ∀ a ∈ tiltVecs L n N, ∏ i, Real.exp (-θ * a i) / tiltZ θ L =
      Real.exp (-θ * N) / tiltZ θ L ^ n := by
    intro a ha
    have hsum : ∑ i, a i = N := (mem_filter.mp ha).2
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ← mul_sum]
    congr 3
    exact_mod_cast hsum
  rw [tiltProb, sum_congr rfl hterm, sum_const, nsmul_eq_mul,
    show θ * (N : ℝ) = -(-θ * N) by ring, Real.exp_neg]
  have he := Real.exp_pos (-θ * N)
  field_simp

/-! ## Non-vacuity: a counting node proved in Lean, at `(k, n) = (10, 20)` -/

/-- The opposite-parity sum at `j = 1` is at most `f(0) + f(2) + B/(1-q)` when the tail from
`i = 3` is below `B q^(i-3)`. -/
theorem oppSum_one_le {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hfs : Summable f) {B q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : ∀ i, f (i + 3) ≤ B * q ^ i) :
    oppSum f 1 ≤ f 0 + f 2 + B / (1 - q) := by
  set F : ℕ → ℝ := fun i => if Odd (i + 1) then f i else 0 with hFdef
  have hF0 : ∀ i, 0 ≤ F i := fun i => by
    simp only [hFdef]
    split_ifs
    · exact hf0 i
    · exact le_rfl
  have hFf : ∀ i, F i ≤ f i := fun i => by
    simp only [hFdef]
    split_ifs
    · exact le_rfl
    · exact hf0 i
  have hF : Summable F := Summable.of_nonneg_of_le hF0 hFf hfs
  have hF3 : Summable (fun i => F (i + 3)) := (summable_nat_add_iff 3).mpr hF
  have hopp : oppSum f 1 = ∑' i, F i := rfl
  rw [hopp, ← hF.sum_add_tsum_nat_add 3]
  have h3 : ∑ i ∈ range 3, F i = f 0 + f 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hFdef]
    norm_num
  rw [h3]
  have hg : Summable (fun i : ℕ => B * q ^ i) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left B
  have hle : ∑' i, F (i + 3) ≤ ∑' i : ℕ, B * q ^ i :=
    Summable.tsum_le_tsum (fun i => (hFf (i + 3)).trans (hB i)) hF3 hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at hle
  rw [div_eq_mul_inv]
  linarith

/-- The tail bound `E(i+3) x^(i+3) ≤ 4^n x^3 ((5/4)^n x)^i` (from `E(t) ≤ (t+1)^n` and
`(i+4)/4 ≤ (5/4)^i`). -/
theorem E_tail_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    (E k n (i + 3) : ℝ) * x ^ (i + 3) ≤ 4 ^ n * x ^ 3 * ((5 / 4) ^ n * x) ^ i := by
  have h1 : (E k n (i + 3) : ℝ) ≤ ((i + 3 + 1 : ℕ) : ℝ) ^ n := by
    exact_mod_cast E_le hk hkn (i + 3)
  have hb : 1 + (i : ℝ) * (1 / 4) ≤ (1 + 1 / 4) ^ i := one_add_mul_le_pow (by norm_num) i
  have h2 : ((i + 3 + 1 : ℕ) : ℝ) ≤ 4 * (5 / 4) ^ i := by
    push_cast
    norm_num at hb ⊢
    linarith
  have h3 : ((i + 3 + 1 : ℕ) : ℝ) ^ n ≤ (4 * (5 / 4) ^ i) ^ n :=
    pow_le_pow_left₀ (by positivity) h2 n
  calc (E k n (i + 3) : ℝ) * x ^ (i + 3) ≤ (4 * (5 / 4) ^ i) ^ n * x ^ (i + 3) :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (pow_nonneg hx _)
    _ = 4 ^ n * x ^ 3 * ((5 / 4) ^ n * x) ^ i := by
        rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, pow_add]
        ring

section Example1020

lemma ceil_twenty_ten : ⌈((20 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

lemma degD_ten_twenty : Ownership.degD 10 20 = 18 := by
  unfold Ownership.degD; rw [ceil_twenty_ten]

lemma gridR_ten_twenty_one :
    gridR 10 20 1 = Real.sin (Real.pi / 20) / Real.sin (3 * (Real.pi / 20)) := by
  rw [gridR]
  have e1 : ((1 : ℕ) : ℝ) * Real.pi / ((20 : ℕ) : ℝ) = Real.pi / 20 := by push_cast; ring
  have e2 : (((1 : ℕ) : ℝ) + ((20 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) * Real.pi / ((20 : ℕ) : ℝ) =
      3 * (Real.pi / 20) := by push_cast; ring
  rw [e1, e2]

/-- `0.331 ≤ r_1 ≤ 0.36` at `(10, 20)`, from `a - a³/6 < sin a < a` and `3.14 < π < 3.15`. -/
lemma gridR_ten_twenty_one_bounds : 331 / 1000 ≤ gridR 10 20 1 ∧ gridR 10 20 1 ≤ 36 / 100 := by
  rw [gridR_ten_twenty_one]
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  norm_num at hp1 hp2
  have ha0 : 0 < Real.pi / 20 := by positivity
  have ha1 : Real.pi / 20 < 1575 / 10000 := by linarith
  set a := Real.pi / 20 with ha
  have hsq : a ^ 2 < 1 / 40 := by nlinarith
  have hcube : a ^ 3 < 1 / 40 * a := by
    have : a ^ 3 = a ^ 2 * a := by ring
    rw [this]; nlinarith
  have s1 := Real.sin_gt_sub_cube ha0
  have s2 := Real.sin_lt ha0
  have h3a : 0 < 3 * a := by linarith
  have s3 := Real.sin_gt_sub_cube h3a
  have s4 := Real.sin_lt h3a
  have hc3 : (3 * a) ^ 3 = 27 * a ^ 3 := by ring
  rw [hc3] at s3
  have hsin3 : 0 < Real.sin (3 * a) := by nlinarith
  constructor
  · rw [le_div_iff₀ hsin3]; nlinarith
  · rw [div_le_iff₀ hsin3]; nlinarith

lemma node_ten_twenty_bounds :
    1 / 65000 ≤ gridR 10 20 1 ^ 10 ∧ gridR 10 20 1 ^ 10 ≤ 4 / 100000 := by
  obtain ⟨h1, h2⟩ := gridR_ten_twenty_one_bounds
  constructor
  · calc (1 : ℝ) / 65000 ≤ (331 / 1000) ^ 10 := by norm_num
      _ ≤ gridR 10 20 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  · calc gridR 10 20 1 ^ 10 ≤ (36 / 100 : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) h2 10
      _ ≤ 4 / 100000 := by norm_num

lemma gridR_ten_twenty_one_lt_one : gridR 10 20 1 < 1 := by
  linarith [gridR_ten_twenty_one_bounds.2]

lemma E_ten_twenty_one : E 10 20 1 = 184756 := by
  simp only [E, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial, Nat.choose_eq_zero_of_lt]

lemma E_ten_twenty_two : E 10 20 2 = 377379369 := by
  simp only [E, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial, Nat.choose_eq_zero_of_lt]

/-- **The forward counting inequality at the node `(k, n, j) = (10, 20, 1)`, proved:**
`Σ_{i even} E(i) x_1^i < E(1) x_1` (numerically `R_opp ≈ 0.278`). -/
theorem count_ten_twenty :
    oppSum (fun i => (E 10 20 i : ℝ) * (gridR 10 20 1 ^ 10) ^ i) 1 <
      (E 10 20 1 : ℝ) * (gridR 10 20 1 ^ 10) ^ 1 := by
  obtain ⟨hxl, hxu⟩ := node_ten_twenty_bounds
  set x := gridR 10 20 1 ^ 10 with hx
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  obtain ⟨hs, -⟩ := forward_series (k := 10) (n := 20) (by norm_num) (by norm_num) hx0 hx1
  have hE0 : ∀ i, (0 : ℝ) ≤ E 10 20 i := fun i => by
    exact_mod_cast E_nonneg (by norm_num) (by norm_num) i
  have hf0 : ∀ i, 0 ≤ (E 10 20 i : ℝ) * x ^ i := fun i => mul_nonneg (hE0 i) (pow_nonneg hx0.le i)
  have hfs : Summable (fun i => (E 10 20 i : ℝ) * x ^ i) := hs.congr fun i => by
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg (hE0 i)]
  have hq0 : 0 ≤ (5 / 4 : ℝ) ^ 20 * x := by positivity
  have hq1 : (5 / 4 : ℝ) ^ 20 * x ≤ 1 / 2 := by
    calc (5 / 4 : ℝ) ^ 20 * x ≤ (5 / 4) ^ 20 * (4 / 100000) :=
          mul_le_mul_of_nonneg_left hxu (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have h := oppSum_one_le hf0 hfs hq0 (by linarith)
    (fun i => E_tail_le (by norm_num) (by norm_num) hx0.le i)
  have e0 : E 10 20 0 = 1 := E_zero (by norm_num) (by norm_num)
  rw [e0, E_ten_twenty_two] at h
  rw [E_ten_twenty_one]
  have htail : (4 : ℝ) ^ 20 * x ^ 3 / (1 - (5 / 4) ^ 20 * x) ≤ 2 * 4 ^ 20 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (4 : ℝ) ^ 20 * x ^ 3 := by positivity
    nlinarith
  have hx2 : x ^ 2 ≤ 4 / 100000 * x := by nlinarith
  have hx3 : x ^ 3 ≤ (4 / 100000) ^ 2 * x := by
    have : x ^ 3 = x ^ 2 * x := by ring
    rw [this]
    have : x ^ 2 ≤ (4 / 100000) ^ 2 := by nlinarith
    nlinarith
  push_cast at h ⊢
  norm_num at h ⊢
  nlinarith

/-- At `n = 2k` the reversed counts are the forward counts, so the same inequality holds for
`Ehat` at `x_1`. -/
theorem count_ten_twenty_hat :
    oppSum (fun s => (Ehat 10 20 s : ℝ) * (gridR 10 20 1 ^ 10) ^ s) 1 <
      (Ehat 10 20 1 : ℝ) * (gridR 10 20 1 ^ 10) ^ 1 := by
  have hE : ∀ s, (Ehat 10 20 s : ℝ) = (E 10 20 s : ℝ) := fun s => by
    rw [Ehat_eq_E_of_eq (by norm_num) (by norm_num) s]
    exact Rat.cast_intCast _
  simp only [hE]
  exact count_ten_twenty

/-- `1/r_17 = r_1` at `(10, 20)` (the reversed coordinate `u = n - c - j = 1`). -/
lemma one_div_gridR_ten_twenty : 1 / gridR 10 20 17 = gridR 10 20 1 := by
  rw [Reversal.one_div_gridR (k := 10) (n := 20) (by norm_num) 17, gridR]
  congr 2 <;> push_cast <;> ring

lemma gridR_ten_twenty_seventeen_pos : 0 < gridR 10 20 17 :=
  (Reversal.grid_node (k := 10) (n := 20) (j := 17) (by norm_num) (by norm_num)
    (by rw [ceil_twenty_ten])).2.2.2

lemma one_lt_gridR_ten_twenty_seventeen : 1 < gridR 10 20 17 := by
  have h := gridR_ten_twenty_one_lt_one
  rw [← one_div_gridR_ten_twenty] at h
  exact (div_lt_one gridR_ten_twenty_seventeen_pos).mp h

/-- **The reversed counting inequality at the node `(10, 20, 17)`, proved** (`j_act = 1`,
`y_17 = 1/x_17 = x_1`). -/
theorem count_ten_twenty_rev :
    oppSum (fun s => (Ehat 10 20 s : ℝ) * (1 / gridR 10 20 17 ^ 10) ^ s) 1 <
      (Ehat 10 20 1 : ℝ) * (1 / gridR 10 20 17 ^ 10) ^ 1 := by
  rw [← one_div_pow, one_div_gridR_ten_twenty]
  exact count_ten_twenty_hat

lemma gridNode_ten_twenty {j : ℕ} (hj : 1 ≤ j) (hj' : j < 18) : Ownership.GridNode 10 20 j :=
  ⟨by norm_num, by norm_num, hj, by rw [degD_ten_twenty]; exact hj'⟩

theorem countIneq_ten_twenty_one : CountIneq 10 20 1 :=
  ⟨fun _ => count_ten_twenty,
    fun h => absurd h (not_lt.mpr gridR_ten_twenty_one_lt_one.le)⟩

theorem countIneq_ten_twenty_seventeen : CountIneq 10 20 17 := by
  refine ⟨fun h => absurd h (not_lt.mpr one_lt_gridR_ten_twenty_seventeen.le), fun _ => ?_⟩
  rw [degD_ten_twenty]
  exact count_ten_twenty_rev

end Example1020

/-! ## Examples: each main theorem at concrete numbers -/

section Examples

-- `parity_pos` with `f = [i = 0]`.
example : 0 < (-1 : ℝ) ^ 0 * ∑' i : ℕ, (-1 : ℝ) ^ i * (if i = 0 then (1 : ℝ) else 0) := by
  refine parity_pos (fun i => by split_ifs <;> norm_num)
    (summable_of_ne_finset_zero (s := {0})
      (fun i hi => by rw [Finset.mem_singleton] at hi; rw [if_neg hi])) 0 ?_
  have h0 : ∀ i : ℕ, (if Odd (i + 0) then (if i = 0 then (1 : ℝ) else 0) else 0) = 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have : oppSum (fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 0 = 0 := by
    unfold oppSum
    simp only [h0, tsum_zero]
  rw [this]
  norm_num

-- (1) `forward_series` at `(3, 6)`, `x = 1/2`.
example : HasSum (fun i : ℕ => (E 3 6 i : ℝ) * (-(1 / 2 : ℝ)) ^ i)
    (Criterion.S (Hr 3 6) 6 (1 / 2)) :=
  (forward_series (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

-- (1) `forward_sign` at `(10, 20)`, `x = x_1`, `j = 1`.
example : 0 < (-1 : ℝ) ^ 1 * Criterion.S (Hr 10 20) 20 (gridR 10 20 1 ^ 10) :=
  forward_sign (by norm_num) (by norm_num) (by linarith [node_ten_twenty_bounds.1])
    (by linarith [node_ten_twenty_bounds.2]) 1 count_ten_twenty

-- (1) `forward_sign_ratio` at the same point: `R_opp < 1` there.
theorem RoppF_ten_twenty : RoppF 10 20 1 (gridR 10 20 1 ^ 10) < 1 := by
  have hx0 : 0 < gridR 10 20 1 ^ 10 := by linarith [node_ten_twenty_bounds.1]
  have h1 : (1 : ℝ) ≤ E 10 20 1 := by exact_mod_cast one_le_E (by norm_num) (by norm_num) 1
  rw [RoppF, div_lt_one (mul_pos (by linarith) (pow_pos hx0 1))]
  exact count_ten_twenty

example : 0 < (-1 : ℝ) ^ 1 * Criterion.S (Hr 10 20) 20 (gridR 10 20 1 ^ 10) :=
  forward_sign_ratio (by norm_num) (by norm_num) (by linarith [node_ten_twenty_bounds.1])
    (by linarith [node_ten_twenty_bounds.2]) 1 RoppF_ten_twenty

-- (2) `gridR_lt_one_iff` at `(3, 6, 1)` (`r_1 = 1/2`).
example : gridR 3 6 1 < 1 :=
  (gridR_lt_one_iff (by norm_num) le_rfl (by rw [Main.ceil_six_three]; norm_num)).mpr
    (by norm_num)

-- (2) `tie_iff` at `(3, 6, 2)` (`r_2 = 1`).
example : gridR 3 6 2 = 1 :=
  (tie_iff (by norm_num) (by norm_num) (by rw [Main.ceil_six_three]; norm_num)).mpr
    (by norm_num)

-- (2) `signG_forward` and `signG_forward_ratio` at the forward node `(10, 20, 1)`.
theorem signG_ten_twenty_one : Ownership.SignG 10 20 1 :=
  signG_forward (by norm_num) (by norm_num) le_rfl (by rw [ceil_twenty_ten]; norm_num)
    gridR_ten_twenty_one_lt_one count_ten_twenty

example : Ownership.SignG 10 20 1 :=
  signG_forward_ratio (by norm_num) (by norm_num) le_rfl (by rw [ceil_twenty_ten]; norm_num)
    gridR_ten_twenty_one_lt_one RoppF_ten_twenty

-- (2) `jAct_of_lt_one` and (5) `jAct_of_one_lt` at `(10, 20)`.
example : Ownership.jAct 10 20 1 = 1 :=
  jAct_of_lt_one (by norm_num) le_rfl (by rw [degD_ten_twenty]; norm_num)
    gridR_ten_twenty_one_lt_one

example : Ownership.jAct 10 20 17 = 1 := by
  rw [jAct_of_one_lt (by norm_num) (by norm_num) (by rw [degD_ten_twenty]; norm_num)
    one_lt_gridR_ten_twenty_seventeen, degD_ten_twenty]

-- (3) `capped_count_forward` at `(3, 6, 1)`.
example : E 3 6 1 = ((∑ a ∈ range (1 + 1), (X : ℤ[X]) ^ a) ^ 6).coeff (3 * 1) :=
  (capped_count_forward (by norm_num) (by norm_num) 1).1

-- (4) `Ehat_eq_coeff`, `Ehat_eq_card`, `Ehat_isNat`, `one_le_Ehat` at `(3, 7)` (`m = 3`):
-- `Ehat(0) = 21`, the coefficient of `z^2` in `(1 + z)^7`, the leading coefficient of `H`.
example : Ehat 3 7 0 = 21 := by
  rw [Ehat_eq_coeff (by norm_num) (by norm_num), Reversal.ceil_seven_thirds]
  norm_num [Finset.sum_range_succ, add_comm, Polynomial.coeff_one_add_X_pow]
  rfl

example : Ehat 3 7 0 = ((LatticeCount.interior 7 (0 + 3) (3 * (0 + 3))).card : ℚ) := by
  have h := Ehat_eq_card (k := 3) (n := 7) (by norm_num) (by norm_num) 0
  rwa [Reversal.ceil_seven_thirds] at h

example : ∃ N : ℕ, Ehat 3 7 4 = N := Ehat_isNat (by norm_num) (by norm_num) 4

example : 1 ≤ Ehat 3 7 5 := one_le_Ehat (by norm_num) (by norm_num) 5

example : Ehat 3 6 2 = (E 3 6 2 : ℚ) := Ehat_eq_E_of_eq (by norm_num) (by norm_num) 2

example := reversed_bookkeeping (k := 3) (n := 7) (by norm_num) 0

-- (5) `genfun` at `(3, 6)`.
example : (1 - PowerSeries.X) ^ 6 * PowerSeries.mk (Ehat 3 6) =
    ((((Numerator.numerator 3 6).map (Int.castRingHom ℚ)).reverse : ℚ[X]) : PowerSeries ℚ) :=
  genfun (by norm_num) (by norm_num)

-- (5) `reversed_series` and `reversed_series_eq` at `(3, 6)`, `y = 1/2`.
example : HasSum (fun s : ℕ => (Ehat 3 6 s : ℝ) * (-(1 / 2 : ℝ)) ^ s)
    (Criterion.S (Hr 3 6).reverse 6 (1 / 2)) :=
  (reversed_series (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

example : ∑' s : ℕ, (Ehat 3 6 s : ℝ) * (-(1 / 2 : ℝ)) ^ s =
    (-(1 / 2 : ℝ)) ^ (6 - ⌈((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊) * (Hr 3 6).eval (-(1 / (1 / 2))) /
      (1 + 1 / 2) ^ 6 :=
  (reversed_series_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

-- (5) `reversed_sign` at `(10, 20)`, `y = x_1`, `j' = 1`.
example : 0 < (-1 : ℝ) ^ 1 * Criterion.S (Hr 10 20).reverse 20 (gridR 10 20 1 ^ 10) :=
  reversed_sign (by norm_num) (by norm_num) (by linarith [node_ten_twenty_bounds.1])
    (by linarith [node_ten_twenty_bounds.2]) 1 count_ten_twenty_hat

theorem RoppR_ten_twenty : RoppR 10 20 1 (gridR 10 20 1 ^ 10) < 1 := by
  have hx0 : 0 < gridR 10 20 1 ^ 10 := by linarith [node_ten_twenty_bounds.1]
  have h1 : (1 : ℝ) ≤ Ehat 10 20 1 := by exact_mod_cast one_le_Ehat (by norm_num) (by norm_num) 1
  rw [RoppR, div_lt_one (mul_pos (by linarith) (pow_pos hx0 1))]
  exact count_ten_twenty_hat

example : 0 < (-1 : ℝ) ^ 1 * Criterion.S (Hr 10 20).reverse 20 (gridR 10 20 1 ^ 10) :=
  reversed_sign_ratio (by norm_num) (by norm_num) (by linarith [node_ten_twenty_bounds.1])
    (by linarith [node_ten_twenty_bounds.2]) 1 RoppR_ten_twenty

-- (5) `signG_reversed` and `signG_reversed_ratio` at the reversed node `(10, 20, 17)`.
theorem signG_ten_twenty_seventeen : Ownership.SignG 10 20 17 :=
  signG_reversed (by norm_num) (by norm_num) (by rw [ceil_twenty_ten]; norm_num)
    one_lt_gridR_ten_twenty_seventeen (by rw [ceil_twenty_ten]; exact count_ten_twenty_rev)

example : Ownership.SignG 10 20 17 := by
  refine signG_reversed_ratio (by norm_num) (by norm_num) (by rw [ceil_twenty_ten]; norm_num)
    one_lt_gridR_ten_twenty_seventeen ?_
  rw [ceil_twenty_ten, ← one_div_pow, one_div_gridR_ten_twenty]
  exact RoppR_ten_twenty

-- (6) `tie_facts` at the tie `(3, 6, 2)`: `λ = 24/32 < 1`, `j_act = 2`.
example : Ownership.lam 3 6 2 < 1 ∧ Ownership.jAct 3 6 2 = 2 :=
  ⟨(tie_facts (k := 3) (n := 6) (j := 2) (by norm_num) (by norm_num) (by norm_num)).2.2.1
      (by norm_num),
    (tie_facts (k := 3) (n := 6) (j := 2) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1⟩

lemma ceil_1430_65 : ⌈((1430 : ℕ) : ℝ) / ((65 : ℕ) : ℝ)⌉₊ = 22 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

lemma ceil_258_129 : ⌈((258 : ℕ) : ℝ) / ((129 : ℕ) : ℝ)⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- The domain of `count65` is not empty: the node `(65, 1430, 1)`. -/
lemma count65_dom_example : Ownership.Owner.count65.dom 65 1430 1 := by
  refine ⟨⟨by norm_num, by norm_num, le_rfl, ?_⟩, by norm_num, by norm_num, by norm_num,
    Or.inl ?_⟩
  · unfold Ownership.degD; rw [ceil_1430_65]; norm_num
  · unfold Ownership.jAct; rw [if_pos (by unfold Ownership.Forward; norm_num)]

/-- The domain of `count129` is not empty: the node `(129, 258, 1)`. -/
lemma count129_dom_example : Ownership.Owner.count129.dom 129 258 1 := by
  refine ⟨⟨by norm_num, by norm_num, le_rfl, ?_⟩, by norm_num, Or.inl ?_⟩
  · unfold Ownership.degD; rw [ceil_258_129]; norm_num
  · unfold Ownership.jAct; rw [if_pos (by unfold Ownership.Forward; norm_num)]

-- (6) `tie_not_count65`, `tie_not_count129` at these nodes.
example : 2 * 1 * 65 + 1430 ≠ 1430 * 65 := tie_not_count65 count65_dom_example
example : 2 * 1 * 129 + 258 ≠ 258 * 129 := tie_not_count129 count129_dom_example

-- (6) `signG_of_countIneq` at both nodes of `(10, 20)`, forward and reversed.
example : Ownership.SignG 10 20 1 :=
  signG_of_countIneq (gridNode_ten_twenty le_rfl (by norm_num)) (by norm_num)
    countIneq_ten_twenty_one

example : Ownership.SignG 10 20 17 :=
  signG_of_countIneq (gridNode_ten_twenty (by norm_num) (by norm_num)) (by norm_num)
    countIneq_ten_twenty_seventeen

-- (6) `owner_signG_of_count` (via `owner_count65`, `owner_count129`) at nodes of the two
-- domains. The counting inequality at ranks `k ≥ 65` is not evaluated in Lean; it is the
-- hypothesis.
example (h : ∀ k n j, Ownership.Owner.count65.dom k n j → CountIneq k n j) :
    Ownership.SignG 65 1430 1 :=
  owner_count65 h 65 1430 1 count65_dom_example

example (h : ∀ k n j, Ownership.Owner.count129.dom k n j → CountIneq k n j) :
    Ownership.SignG 129 258 1 :=
  owner_count129 h 129 258 1 count129_dom_example

-- (7) `tilt_identity` at `θ = 1`, `L = 2`, `n = 3`, `N = 1`: the coefficient is `3`.
example : tiltZ 1 2 ^ 3 * Real.exp (1 * ((1 : ℕ) : ℝ)) * tiltProb 1 2 3 1 = 3 := by
  rw [← tilt_identity 1 (by norm_num) 3 1]
  norm_num [Finset.sum_range_succ, add_comm, Polynomial.coeff_one_add_X_pow]

end Examples

end Hypersimplex.CountBridge

/-!
## Not in this file

Nothing the unit asked for is left unproved. Outside the unit, and not formalized here: the
counting estimates of chapter 2 themselves (the tilted kernel bounds, the count ratios, the
secant and gradient budgets of the transcripts `count-*.txt` and `endpoint-5.txt`), i.e. the
hypothesis `∀ k n j, o.dom k n j → CountIneq k n j` of `owner_count65` and `owner_count129`.
-/

#print axioms Hypersimplex.CountBridge.parity_pos
#print axioms Hypersimplex.CountBridge.forward_series
#print axioms Hypersimplex.CountBridge.forward_sign
#print axioms Hypersimplex.CountBridge.forward_sign_ratio
#print axioms Hypersimplex.CountBridge.gridR_lt_one_iff
#print axioms Hypersimplex.CountBridge.one_lt_gridR_iff
#print axioms Hypersimplex.CountBridge.tie_iff
#print axioms Hypersimplex.CountBridge.signG_forward
#print axioms Hypersimplex.CountBridge.signG_forward_ratio
#print axioms Hypersimplex.CountBridge.capped_count_forward
#print axioms Hypersimplex.CountBridge.Ehat_eq_card
#print axioms Hypersimplex.CountBridge.Ehat_isNat
#print axioms Hypersimplex.CountBridge.Ehat_eq_coeff
#print axioms Hypersimplex.CountBridge.one_le_Ehat
#print axioms Hypersimplex.CountBridge.Ehat_eq_E_of_eq
#print axioms Hypersimplex.CountBridge.genfun
#print axioms Hypersimplex.CountBridge.reversed_series
#print axioms Hypersimplex.CountBridge.reversed_series_eq
#print axioms Hypersimplex.CountBridge.reversed_sign
#print axioms Hypersimplex.CountBridge.reversed_sign_ratio
#print axioms Hypersimplex.CountBridge.signG_reversed
#print axioms Hypersimplex.CountBridge.signG_reversed_ratio
#print axioms Hypersimplex.CountBridge.tie_facts
#print axioms Hypersimplex.CountBridge.tie_not_count65
#print axioms Hypersimplex.CountBridge.tie_not_count129
#print axioms Hypersimplex.CountBridge.signG_of_countIneq
#print axioms Hypersimplex.CountBridge.owner_signG_of_count
#print axioms Hypersimplex.CountBridge.owner_count65
#print axioms Hypersimplex.CountBridge.owner_count129
#print axioms Hypersimplex.CountBridge.tilt_identity
#print axioms Hypersimplex.CountBridge.count_ten_twenty
#print axioms Hypersimplex.CountBridge.signG_ten_twenty_one
#print axioms Hypersimplex.CountBridge.signG_ten_twenty_seventeen
