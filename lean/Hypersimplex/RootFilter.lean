import Mathlib

/-!
# The root-of-unity filter and formula (F) inside the unit disk

This file proves the exact identities behind formula (F) of
`PROOF-6.md`, chapter 1 ("Exact grid identities"), lines 42 to 60.

* `card_nthRootsFinset_of_ne_zero`, `sum_nthRootsFinset_pow` (multisection, PROOF-6 line 57):
  for `l ≥ 1` and a complex `y ≠ 0` the equation `v ^ l = y` has exactly `l` complex solutions,
  and the sum of `v ^ m` over them is `l * y ^ (m / l)` when `l ∣ m` and `0` otherwise.
  The solutions are the finset `Polynomial.nthRootsFinset l y`; inside the proofs it is shown to be
  `{ζ ^ i * w : i < l}` with `ζ = exp (2 π i / l)` a primitive `l`-th root of unity and `w` any
  `l`-th root of `y` (`nthRootsFinset_eq_image`).
* `one_section`, `one_section_tsum` (PROOF-6 lines 56 to 59): for `l ≥ 1`, any `q`, `n ≥ 1` and `0 < ‖y‖ < 1`,
  `(1/l) * Σ_{v^l = y} v^q / (1 - v)^n = Σ_{i ≥ 0, l i ≥ q} C(l i - q + n - 1, n - 1) y^i`,
  as an unconditional (`HasSum`) and absolutely convergent series.
* `formulaF`, `formulaF_hasSum` (PROOF-6 lines 50 to 60, formula (F) for `0 < x < 1`): with the
  inclusion-exclusion sequence
  `E k n t = Σ_{q<k} (-1)^q C(n,q) C((k-q) t + n - 1 - q, n - 1)` (PROOF-6 lines 44 to 46),
  for `1 ≤ k ≤ n` and real `0 < x < 1`,
  `Σ_{q<k} (-1)^q C(n,q)/(k-q) Σ_{v^(k-q) = -x} v^q/(1-v)^n = Σ_{t ≥ 0} E(t) (-x)^t`,
  the right side absolutely convergent and real.
* `E_zero` and `E_eq_coeff` (PROOF-6 lines 43 to 46): `E k n 0 = 1`, and `E k n t` is the
  coefficient of `z^(k t)` in the integer polynomial `(1 + z + ... + z^t)^n`.

Not done here: the analytic continuation of (F) to all `x > 0` (PROOF-6 line 60), and the
identification of that coefficient with the number of lattice points of the `t`-th dilate.
-/

namespace Hypersimplex

open Polynomial Finset

/-- The `l` solutions of `v ^ l = y`: `ζ ^ i * w` for `i < l`, with `ζ` a primitive `l`-th root of
unity and `w ^ l = y`. -/
theorem nthRootsFinset_eq_image {l : ℕ} {ζ w y : ℂ} (hζ : IsPrimitiveRoot ζ l)
    (hw : w ^ l = y) :
    nthRootsFinset l y = (range l).image (fun i => ζ ^ i * w) := by
  classical
  ext x
  simp [nthRootsFinset_def, hζ.nthRoots_eq hw]

/-- (1a) For `l ≥ 1` and `y ≠ 0` the equation `v ^ l = y` has exactly `l` complex solutions. -/
theorem card_nthRootsFinset_of_ne_zero {l : ℕ} (hl : 1 ≤ l) {y : ℂ} (hy : y ≠ 0) :
    #(nthRootsFinset l y) = l := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp l (by omega)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq y (by omega : 0 < l)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hy (by rw [← hw, zero_pow (by omega)])
  rw [nthRootsFinset_eq_image hζ hw, card_image_of_injOn (hζ.injOn_pow_mul hw0), card_range]

/-- (1b) Multisection: the sum of `v ^ m` over the `l` solutions of `v ^ l = y` is `l * y ^ (m / l)`
if `l ∣ m` and `0` otherwise. -/
theorem sum_nthRootsFinset_pow {l : ℕ} (hl : 1 ≤ l) {y : ℂ} (hy : y ≠ 0) (m : ℕ) :
    ∑ v ∈ nthRootsFinset l y, v ^ m = if l ∣ m then (l : ℂ) * y ^ (m / l) else 0 := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp l (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq y (by omega : 0 < l)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hy (by rw [← hw, zero_pow (by omega)])
  rw [nthRootsFinset_eq_image hζ hw, sum_image (hζ.injOn_pow_mul hw0)]
  have : ∀ i ∈ range l, (ζ ^ i * w) ^ m = w ^ m * (ζ ^ m) ^ i := by
    intro i _
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i m]; ring
  rw [sum_congr rfl this, ← mul_sum]
  split_ifs with hdiv
  · obtain ⟨j, rfl⟩ := hdiv
    have h1 : ζ ^ (l * j) = 1 := (hζ.pow_eq_one_iff_dvd _).2 (dvd_mul_right l j)
    rw [h1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left j (by omega), ← hw, ← pow_mul]
    ring
  · have h1 : ζ ^ m ≠ 1 := fun h => hdiv ((hζ.pow_eq_one_iff_dvd _).1 h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm m l, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

/-- Binomial series for `(1 - v)^(-n)`, multiplied by `v^q` and indexed by the total power `e`. -/
theorem hasSum_pow_div_one_sub_pow {v : ℂ} (hv : ‖v‖ < 1) (q n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun e : ℕ => if q ≤ e then ((e - q + n - 1).choose (n - 1) : ℂ) * v ^ e else 0)
      (v ^ q / (1 - v) ^ n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one N hv).mul_left (v ^ q)
  have hinj : Function.Injective (fun d : ℕ => d + q) := add_left_injective q
  have hfun : ((fun e : ℕ => if q ≤ e then ((e - q + (N + 1) - 1).choose (N + 1 - 1) : ℂ) * v ^ e
      else 0) ∘ fun d => d + q) = fun d => v ^ q * (((d + N).choose N : ℂ) * v ^ d) := by
    funext d
    simp only [Function.comp_apply, Nat.le_add_left, if_true]
    rw [show d + q - q + (N + 1) - 1 = d + N by omega, show N + 1 - 1 = N by omega, pow_add]
    ring
  rw [← hinj.hasSum_iff ?_, hfun,
    show v ^ q / (1 - v) ^ (N + 1) = v ^ q * (1 / (1 - v) ^ (N + 1)) by ring]
  · exact h
  · intro e he
    have : ¬ q ≤ e := by
      intro hqe
      exact he ⟨e - q, by simp only; omega⟩
    simp [this]

/-- Every solution of `v ^ l = y` with `‖y‖ < 1` lies in the open unit disk. -/
theorem norm_lt_one_of_mem_nthRootsFinset {l : ℕ} (hl : 1 ≤ l) {y v : ℂ} (hy1 : ‖y‖ < 1)
    (hv : v ∈ nthRootsFinset l y) : ‖v‖ < 1 := by
  rw [mem_nthRootsFinset (by omega)] at hv
  by_contra h
  push Not at h
  have : 1 ≤ ‖v‖ ^ l := one_le_pow₀ h
  rw [← norm_pow, hv] at this
  linarith

/-- One section, as an unconditional sum (the hypothesis is `y ≠ 0`). -/
theorem section_hasSum {l : ℕ} (hl : 1 ≤ l) (q n : ℕ) (hn : 1 ≤ n) {y : ℂ} (hy0 : y ≠ 0)
    (hy1 : ‖y‖ < 1) :
    HasSum (fun i : ℕ => if q ≤ l * i then ((l * i - q + n - 1).choose (n - 1) : ℂ) * y ^ i else 0)
      (1 / (l : ℂ) * ∑ v ∈ nthRootsFinset l y, v ^ q / (1 - v) ^ n) := by
  classical
  have h1 := hasSum_sum (fun v hvv =>
    hasSum_pow_div_one_sub_pow (norm_lt_one_of_mem_nthRootsFinset hl hy1 hvv) q n hn)
  set F : ℕ → ℂ := fun e => if q ≤ e then ((e - q + n - 1).choose (n - 1) : ℂ) *
    (if l ∣ e then (l : ℂ) * y ^ (e / l) else 0) else 0 with hF
  have h2 : HasSum F (∑ v ∈ nthRootsFinset l y, v ^ q / (1 - v) ^ n) := by
    convert h1 using 1
    ext e
    by_cases h : q ≤ e
    · simp only [hF, h, if_true, ← mul_sum, sum_nthRootsFinset_pow hl hy0]
    · simp [hF, h]
  have hinj : Function.Injective (fun i : ℕ => l * i) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  have h3 := (hinj.hasSum_iff (f := F) (by
    intro e he
    have : ¬ l ∣ e := by
      rintro ⟨i, rfl⟩
      exact he ⟨i, rfl⟩
    simp [hF, this])).2 h2
  have h4 := h3.mul_left (1 / (l : ℂ))
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hfun : (fun i : ℕ => if q ≤ l * i then ((l * i - q + n - 1).choose (n - 1) : ℂ) * y ^ i
      else 0) = fun i => 1 / (l : ℂ) * (F ∘ fun i => l * i) i := by
    funext i
    simp only [Function.comp_apply, hF, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left i (show 0 < l by omega)]
    split_ifs
    · field_simp
    · simp
  rw [hfun]
  exact h4

/-- (2) One section: for `l ≥ 1`, any `q`, `n ≥ 1` and `0 < ‖y‖ < 1`,
`(1/l) Σ_{v^l=y} v^q/(1-v)^n = Σ_i [q ≤ l i] C(l i - q + n - 1, n - 1) y^i`, and the series
converges absolutely. -/
theorem one_section {l : ℕ} (hl : 1 ≤ l) (q n : ℕ) (hn : 1 ≤ n) {y : ℂ} (hy0 : 0 < ‖y‖)
    (hy1 : ‖y‖ < 1) :
    HasSum (fun i : ℕ => if q ≤ l * i then ((l * i - q + n - 1).choose (n - 1) : ℂ) * y ^ i else 0)
      (1 / (l : ℂ) * ∑ v ∈ nthRootsFinset l y, v ^ q / (1 - v) ^ n) ∧
    Summable (fun i : ℕ =>
      ‖if q ≤ l * i then ((l * i - q + n - 1).choose (n - 1) : ℂ) * y ^ i else 0‖) := by
  have h := section_hasSum hl q n hn (norm_pos_iff.1 hy0) hy1
  exact ⟨h, summable_norm_iff.2 h.summable⟩

/-- (2), equation form: `(1/l) Σ_{v^l=y} v^q/(1-v)^n = Σ' i, [q ≤ l i] C(l i - q + n - 1, n - 1) y^i`. -/
theorem one_section_tsum {l : ℕ} (hl : 1 ≤ l) (q n : ℕ) (hn : 1 ≤ n) {y : ℂ} (hy0 : 0 < ‖y‖)
    (hy1 : ‖y‖ < 1) :
    1 / (l : ℂ) * ∑ v ∈ nthRootsFinset l y, v ^ q / (1 - v) ^ n =
      ∑' i : ℕ, if q ≤ l * i then ((l * i - q + n - 1).choose (n - 1) : ℂ) * y ^ i else 0 :=
  (one_section hl q n hn hy0 hy1).1.tsum_eq.symm

/-- The inclusion-exclusion count `E(t) = Σ_{q<k} (-1)^q C(n,q) C((k-q) t + n - 1 - q, n - 1)`.
Natural subtraction is harmless when `k ≤ n` (then `q ≤ n - 1`). -/
def E (k n t : ℕ) : ℤ :=
  ∑ q ∈ range k, (-1 : ℤ) ^ q * (n.choose q : ℤ) * (((k - q) * t + n - 1 - q).choose (n - 1) : ℤ)

/-- (3) Formula (F) on `0 < x < 1`, as an unconditional complex sum. -/
theorem formulaF_hasSum {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    HasSum (fun t : ℕ => (E k n t : ℂ) * (-(x : ℂ)) ^ t)
      (∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
        ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n) := by
  have hy0 : (-(x : ℂ)) ≠ 0 := by simp [hx0.ne']
  have hy1 : ‖(-(x : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hq : ∀ q ∈ range k, HasSum (fun t : ℕ => (-1 : ℂ) ^ q * (n.choose q : ℂ) *
      (if q ≤ (k - q) * t then (((k - q) * t - q + n - 1).choose (n - 1) : ℂ) * (-(x : ℂ)) ^ t
        else 0))
      ((-1 : ℂ) ^ q * (n.choose q : ℂ) * (1 / ((k - q : ℕ) : ℂ) *
        ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n)) := by
    intro q hq
    rw [mem_range] at hq
    exact (section_hasSum (by omega) q n (by omega) hy0 hy1).mul_left _
  have h := hasSum_sum hq
  have hfun : (fun t : ℕ => (E k n t : ℂ) * (-(x : ℂ)) ^ t) = fun t => ∑ q ∈ range k,
      (-1 : ℂ) ^ q * (n.choose q : ℂ) * (if q ≤ (k - q) * t then
        (((k - q) * t - q + n - 1).choose (n - 1) : ℂ) * (-(x : ℂ)) ^ t else 0) := by
    funext t
    simp only [E]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro q hq
    rw [mem_range] at hq
    split_ifs with h
    · rw [show (k - q) * t - q + n - 1 = (k - q) * t + n - 1 - q by omega]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show (k - q) * t + n - 1 - q < n - 1 by omega)]
      simp
  rw [hfun]
  convert h using 1
  apply sum_congr rfl
  intro q _
  ring

/-- (3) Formula (F) on `0 < x < 1`: the series `Σ_t E(t) (-x)^t` converges absolutely and the
root-of-unity expression equals its (real) sum. -/
theorem formulaF {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun t : ℕ => ‖(E k n t : ℝ) * (-x) ^ t‖) ∧
    (∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
        ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n)
      = ((∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t : ℝ) : ℂ) := by
  have h := formulaF_hasSum hk hkn hx0 hx1
  have hfun : (fun t : ℕ => (E k n t : ℂ) * (-(x : ℂ)) ^ t) =
      fun t => (((E k n t : ℝ) * (-x) ^ t : ℝ) : ℂ) := by
    funext t
    push_cast
    ring
  rw [hfun] at h
  have hs : Summable (fun t : ℕ => (E k n t : ℝ) * (-x) ^ t) :=
    Complex.summable_ofReal.1 h.summable
  exact ⟨summable_norm_iff.2 hs, h.unique (Complex.hasSum_ofReal.2 hs.hasSum)⟩

/-- (4a) `E(0) = 1` for `1 ≤ k ≤ n`. -/
theorem E_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : E k n 0 = 1 := by
  unfold E
  rw [sum_eq_single 0]
  · simp
  · intro q hq hq0
    rw [mem_range] at hq
    rw [show (k - q) * 0 + n - 1 - q = n - 1 - q by rw [mul_zero, zero_add],
      Nat.choose_eq_zero_of_lt (show n - 1 - q < n - 1 by omega)]
    simp
  · intro h
    simp at h
    omega

/-- One binomial term of `(1 - X^(t+1))^n (1 - X)^(-n)`, read at degree `N`. -/
theorem coeff_term (n t N m : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff N ((-(PowerSeries.X : PowerSeries ℤ) ^ (t + 1)) ^ m * 1 ^ (n - m) *
      ((n.choose m : ℕ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ n).val) =
      (-1 : ℤ) ^ m * (n.choose m : ℤ) *
        (if (t + 1) * m ≤ N then ((n - 1 + (N - (t + 1) * m)).choose (n - 1) : ℤ) else 0) := by
  have h1 : (-(PowerSeries.X : PowerSeries ℤ) ^ (t + 1)) ^ m * 1 ^ (n - m) *
      ((n.choose m : ℕ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ n).val =
      PowerSeries.C ((-1 : ℤ) ^ m * (n.choose m : ℤ)) *
        (PowerSeries.X ^ ((t + 1) * m) * (PowerSeries.invOneSubPow ℤ n).val) := by
    rw [neg_pow, ← pow_mul, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn]
  split_ifs
  · rw [PowerSeries.coeff_mk]
  · rfl

/-- (4b) For `1 ≤ k ≤ n`, `E k n t` is the coefficient of `z^(k t)` in `(1 + z + ... + z^t)^n`. -/
theorem E_eq_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℕ) :
    E k n t = ((∑ a ∈ range (t + 1), (Polynomial.X : Polynomial ℤ) ^ a) ^ n).coeff (k * t) := by
  have hn : 1 ≤ n := le_trans hk hkn
  rw [← Polynomial.coeff_coe]
  have hcoe : (((∑ a ∈ range (t + 1), (Polynomial.X : Polynomial ℤ) ^ a) ^ n : Polynomial ℤ) :
      PowerSeries ℤ) = (∑ a ∈ range (t + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sum]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcoe]
  have hG : (1 - PowerSeries.X : PowerSeries ℤ) ^ n * (PowerSeries.invOneSubPow ℤ n).val = 1 := by
    have := (PowerSeries.invOneSubPow ℤ n).inv_val
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
  have hP := geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (t + 1)
  have key : (∑ a ∈ range (t + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n =
      (-(PowerSeries.X : PowerSeries ℤ) ^ (t + 1) + 1) ^ n * (PowerSeries.invOneSubPow ℤ n).val := by
    rw [neg_add_eq_sub, ← hP, mul_pow, mul_assoc, hG, mul_one]
  rw [key, add_pow, sum_mul, map_sum]
  simp only [coeff_term n t (k * t) _ hn]
  unfold E
  rw [← sum_subset (show range k ⊆ range (n + 1) by
    intro q hq
    rw [mem_range] at hq ⊢
    omega) ?_]
  · apply sum_congr rfl
    intro q hq
    rw [mem_range] at hq
    have hs : (k - q) * t = k * t - q * t := Nat.sub_mul k q t
    have h3 : (t + 1) * q = q * t + q := by ring
    have h4 : q * t ≤ k * t := Nat.mul_le_mul_right _ (by omega)
    rw [hs, h3]
    split_ifs with h
    · rw [show k * t - q * t + n - 1 - q = n - 1 + (k * t - (q * t + q)) by omega]
    · rw [Nat.choose_eq_zero_of_lt (show k * t - q * t + n - 1 - q < n - 1 by omega)]
      simp
  · intro m hm hmk
    rw [mem_range] at hm hmk
    have h1 : (t + 1) * k ≤ (t + 1) * m := Nat.mul_le_mul_left _ (by omega)
    have h2 : (t + 1) * k = k * t + k := by ring
    rw [if_neg (by omega), mul_zero]

/-! ## The hypotheses can all hold: each main theorem at concrete numbers -/

example : #(nthRootsFinset 3 (2 : ℂ)) = 3 :=
  card_nthRootsFinset_of_ne_zero (by norm_num) (by norm_num)

example : ∑ v ∈ nthRootsFinset 3 (2 : ℂ), v ^ 6 = (3 : ℂ) * 2 ^ 2 := by
  rw [sum_nthRootsFinset_pow (by norm_num) (by norm_num) 6]
  norm_num

example : ∑ v ∈ nthRootsFinset 3 (2 : ℂ), v ^ 5 = 0 := by
  rw [sum_nthRootsFinset_pow (by norm_num) (by norm_num) 5]
  norm_num

example := one_section (l := 2) (by norm_num) 1 3 (by norm_num) (y := (1 / 2 : ℂ))
  (by norm_num) (by norm_num)

example := one_section_tsum (l := 3) (by norm_num) 5 2 (by norm_num) (y := (-1 / 3 : ℂ))
  (by norm_num) (by norm_num)

example := formulaF_hasSum (k := 2) (n := 4) (by norm_num) (by norm_num) (x := 1 / 2)
  (by norm_num) (by norm_num)

example := formulaF (k := 2) (n := 4) (by norm_num) (by norm_num) (x := 1 / 2)
  (by norm_num) (by norm_num)

example : E 2 4 0 = 1 := E_zero (by norm_num) (by norm_num)

/-- `Δ(2,4)` has 6 lattice points: `E 2 4 1 = 6`. -/
example : E 2 4 1 = 6 := by decide

example : E 2 4 1 = ((∑ a ∈ range 2, (Polynomial.X : Polynomial ℤ) ^ a) ^ 4).coeff 2 :=
  E_eq_coeff (k := 2) (n := 4) (by norm_num) (by norm_num) 1

end Hypersimplex

#print axioms Hypersimplex.card_nthRootsFinset_of_ne_zero
#print axioms Hypersimplex.sum_nthRootsFinset_pow
#print axioms Hypersimplex.one_section
#print axioms Hypersimplex.one_section_tsum
#print axioms Hypersimplex.formulaF_hasSum
#print axioms Hypersimplex.formulaF
#print axioms Hypersimplex.E_zero
#print axioms Hypersimplex.E_eq_coeff
