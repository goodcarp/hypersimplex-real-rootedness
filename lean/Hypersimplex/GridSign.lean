import Mathlib

/-!
# The sign of the principal pair on the sine grid, in both orientations

This file proves the exact trigonometric facts behind the sign test (G) on the sine grid, in the
notation of chapter 1 of `PROOF-6.md`.

* Part (1), lines 69 to 71 and 142 to 144. For `0 < φ`, `0 < α`, `φ + α < π` and
  `r = sin φ / sin (φ + α)` we have `0 < r` and
  `1 - r exp(-iα) = (sin α / sin (φ + α)) exp(iφ)`; also the conjugate identity
  `1 - r exp(iα) = (sin α / sin (φ + α)) exp(-iφ)`.
* Part (2), lines 70 to 72. If `n φ = j π` then `(1 - r exp(∓iα))^n = (sin α / sin(φ+α))^n (-1)^j`,
  so both conjugate roots `v = r exp(±iα)` give `(1 - v)^(-n) = (-1)^j (sin(φ+α)/sin α)^n`, and the
  pair sums to `2 (-1)^j (sin(φ+α)/sin α)^n`.
* Part (3), lines 69 to 72. On the grid `φ = jπ/n`, `α = π/k`, `r_j = sin(jπ/n)/sin((j+c)π/n)`,
  `c = n/k`, under `1 ≤ j` and `j k + n < n k` the hypotheses of (1) hold, the two roots
  `r_j exp(±iπ/k)` solve `v^k = -r_j^k`, and the `q = 0` principal pair of formula (F) at
  `x = r_j^k` equals `(2/k) (-1)^j (sin((j+c)π/n)/sin(π/k))^n`.
* Part (4), lines 90 to 97 (the reversed orientation, formula (R)). With `ρ = 1/r_j` and
  `v0 = ρ exp(-iπ/k)`: `v0^n/(1-v0)^n = (-1)^n (1 - r_j exp(iπ/k))^(-n)
  = (-1)^(n+j) (sin((j+c)π/n)/sin(π/k))^n`, the same for the conjugate root, and the `q = 0` pair
  of (R), whose prefactor is `(-1)^(D+n)` times a positive number, has sign
  `(-1)^(D+j) = (-1)^(D-j)`.
* Part (5), lines 72 to 73 and 1468 to 1469. The radii strictly increase in `j`, and
  `r_j ≤ 1 ↔ 2 j k + n ≤ n k`, with `r_j = 1 ↔ 2 j k + n = n k`.
* Rank two, chapter 8 lines 1457 to 1459: for `k = 2`, `r_j = tan(jπ/n)` and the pair `±i r_j`
  gives `(-1)^j cos(jπ/n)^n`.

Hypotheses. The grid theorems assume only `1 ≤ j` and `j * k + n < n * k`; the conditions
`k ≥ 2`, `n ≥ 1` follow from these, and `n ≥ 2k` is not needed. Part (2) assumes `n φ = j π`
in place of `φ = jπ/n` with `n ≥ 1` (this covers it). Negative powers `(1 - v)^(-n)` are written
`((1 - v)^n)⁻¹`; `grid_principal_pair_zpow` restates part (3) with integer powers `^ (-(n : ℤ))`.
-/

namespace Hypersimplex

open Complex

noncomputable section

/-! ### Part (1): the sine-addition identity -/

/-- The sine ratio `sin φ / sin (φ + α)`. -/
def sineRatio (φ α : ℝ) : ℝ := Real.sin φ / Real.sin (φ + α)

lemma sin_add_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    0 < Real.sin (φ + α) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ

lemma sin_alpha_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα (by linarith)

/-- Part (1): the sine ratio is positive. -/
theorem sineRatio_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    0 < sineRatio φ α :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)) (sin_add_pos hφ hα hπ)

lemma exp_neg_mul_I_eq (x : ℝ) :
    Complex.exp (-(x * I)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

lemma exp_mul_I_eq (x : ℝ) :
    Complex.exp (x * I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Part (1): `1 - r exp(-iα) = (sin α / sin (φ + α)) exp(iφ)`. -/
theorem one_sub_ratio_mul_exp_neg {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    (1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I)) =
      ((Real.sin α / Real.sin (φ + α) : ℝ) : ℂ) * Complex.exp (φ * I) := by
  have hs : Real.sin (φ + α) ≠ 0 := (sin_add_pos hφ hα hπ).ne'
  rw [exp_neg_mul_I_eq, exp_mul_I_eq]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im,
      Complex.mul_im, Complex.add_im]
    unfold sineRatio
    field_simp
    rw [Real.sin_add]
    ring
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im,
      Complex.mul_im, Complex.add_im, Complex.one_im]
    unfold sineRatio
    field_simp
    ring

/-- Part (1), conjugate root: `1 - r exp(iα) = (sin α / sin (φ + α)) exp(-iφ)`. -/
theorem one_sub_ratio_mul_exp_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    (1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I) =
      ((Real.sin α / Real.sin (φ + α) : ℝ) : ℂ) * Complex.exp (-(φ * I)) := by
  have hs : Real.sin (φ + α) ≠ 0 := (sin_add_pos hφ hα hπ).ne'
  rw [exp_neg_mul_I_eq, exp_mul_I_eq]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im,
      Complex.mul_im, Complex.add_im]
    unfold sineRatio
    field_simp
    rw [Real.sin_add]
    ring
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im,
      Complex.mul_im, Complex.add_im, Complex.one_im]
    unfold sineRatio
    field_simp
    ring

/-! ### Part (2): `n`-th powers when `n φ = j π` -/

lemma natCast_mul_eq {φ : ℝ} {n j : ℕ} (hnj : (n : ℝ) * φ = j * Real.pi) :
    (n : ℂ) * ((φ : ℂ) * I) = (j : ℂ) * ((Real.pi : ℂ) * I) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) hnj
  push_cast at h
  rw [← mul_assoc, h, mul_assoc]

/-- Part (2): `(1 - r exp(-iα))^n = (sin α / sin (φ + α))^n (-1)^j` when `n φ = j π`. -/
theorem pow_one_sub_ratio_mul_exp_neg {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (hπ : φ + α < Real.pi) (n j : ℕ) (hnj : (n : ℝ) * φ = j * Real.pi) :
    ((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I))) ^ n =
      (((Real.sin α / Real.sin (φ + α)) ^ n : ℝ) : ℂ) * (-1) ^ j := by
  rw [one_sub_ratio_mul_exp_neg hφ hα hπ, mul_pow, ← Complex.exp_nat_mul, natCast_mul_eq hnj,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- Part (2), conjugate root (`α ↦ -α`, `φ ↦ -φ`):
`(1 - r exp(iα))^n = (sin α / sin (φ + α))^n (-1)^j` when `n φ = j π`. -/
theorem pow_one_sub_ratio_mul_exp_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (hπ : φ + α < Real.pi) (n j : ℕ) (hnj : (n : ℝ) * φ = j * Real.pi) :
    ((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I)) ^ n =
      (((Real.sin α / Real.sin (φ + α)) ^ n : ℝ) : ℂ) * (-1) ^ j := by
  rw [one_sub_ratio_mul_exp_pos hφ hα hπ, mul_pow, ← Complex.exp_nat_mul, mul_neg,
    natCast_mul_eq hnj, ← mul_neg, Complex.exp_nat_mul, Complex.exp_neg_pi_mul_I]
  push_cast
  ring

lemma neg_one_pow_mul_self (j : ℕ) : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by
  rw [← mul_pow]; norm_num

lemma inv_real_pow_mul_neg_one_pow {a : ℝ} (ha : a ≠ 0) (n j : ℕ) :
    (((a ^ n : ℝ) : ℂ) * (-1) ^ j)⁻¹ = (-1) ^ j * (((a⁻¹) ^ n : ℝ) : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  have h1 : ((a ^ n : ℝ) : ℂ) * (((a⁻¹) ^ n : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ ha, one_pow, Complex.ofReal_one]
  calc ((a ^ n : ℝ) : ℂ) * (-1) ^ j * ((-1) ^ j * (((a⁻¹) ^ n : ℝ) : ℂ))
      = (((a ^ n : ℝ) : ℂ) * (((a⁻¹) ^ n : ℝ) : ℂ)) * (((-1 : ℂ) ^ j) * (-1) ^ j) := by ring
    _ = 1 := by rw [h1, neg_one_pow_mul_self, one_mul]

/-- Part (2): for `v = r exp(-iα)`, `(1 - v)^(-n) = (-1)^j (sin (φ + α) / sin α)^n`. -/
theorem inv_pow_one_sub_ratio_mul_exp_neg {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (hπ : φ + α < Real.pi) (n j : ℕ) (hnj : (n : ℝ) * φ = j * Real.pi) :
    (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I))) ^ n)⁻¹ =
      (-1) ^ j * (((Real.sin (φ + α) / Real.sin α) ^ n : ℝ) : ℂ) := by
  rw [pow_one_sub_ratio_mul_exp_neg hφ hα hπ n j hnj,
    inv_real_pow_mul_neg_one_pow (div_pos (sin_alpha_pos hφ hα hπ) (sin_add_pos hφ hα hπ)).ne',
    inv_div]

/-- Part (2): for `v = r exp(iα)`, `(1 - v)^(-n) = (-1)^j (sin (φ + α) / sin α)^n`. -/
theorem inv_pow_one_sub_ratio_mul_exp_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (hπ : φ + α < Real.pi) (n j : ℕ) (hnj : (n : ℝ) * φ = j * Real.pi) :
    (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I)) ^ n)⁻¹ =
      (-1) ^ j * (((Real.sin (φ + α) / Real.sin α) ^ n : ℝ) : ℂ) := by
  rw [pow_one_sub_ratio_mul_exp_pos hφ hα hπ n j hnj,
    inv_real_pow_mul_neg_one_pow (div_pos (sin_alpha_pos hφ hα hπ) (sin_add_pos hφ hα hπ)).ne',
    inv_div]

/-- Part (2): the two conjugate roots together give `2 (-1)^j (sin (φ + α) / sin α)^n`. -/
theorem conj_pair_sum {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α)
    (hπ : φ + α < Real.pi) (n j : ℕ) (hnj : (n : ℝ) * φ = j * Real.pi) :
    (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I)) ^ n)⁻¹ +
      (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I))) ^ n)⁻¹ =
      2 * (-1) ^ j * (((Real.sin (φ + α) / Real.sin α) ^ n : ℝ) : ℂ) := by
  rw [inv_pow_one_sub_ratio_mul_exp_pos hφ hα hπ n j hnj,
    inv_pow_one_sub_ratio_mul_exp_neg hφ hα hπ n j hnj]
  ring

/-- Part (2): the real number `sin (φ + α) / sin α` raised to `n` is positive, so the values
above are real of sign `(-1)^j`. -/
theorem sin_ratio_inv_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) (n : ℕ) :
    0 < (Real.sin (φ + α) / Real.sin α) ^ n :=
  pow_pos (div_pos (sin_add_pos hφ hα hπ) (sin_alpha_pos hφ hα hπ)) n

/-! ### Part (3): the sine grid -/

/-- The sine-grid radius `r_j = sin (j π / n) / sin ((j + c) π / n)` with `c = n / k` real. -/
def gridR (k n j : ℕ) : ℝ :=
  Real.sin (j * Real.pi / n) / Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n)

/-- The grid hypothesis `j k + n < n k` forces `k ≥ 1` and `n ≥ 1`. -/
lemma grid_pos_of {k n j : ℕ} (hjk : j * k + n < n * k) : 0 < k ∧ 0 < n := by
  constructor
  · rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hjk
    · exact h
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hjk
    · exact h

lemma grid_angle {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    ((j : ℝ) + (n : ℝ) / k) * Real.pi / n = j * Real.pi / n + Real.pi / k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma gridR_eq_sineRatio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    gridR k n j = sineRatio (j * Real.pi / n) (Real.pi / k) := by
  unfold gridR sineRatio
  rw [grid_angle hk hn]

/-- Part (3): on the grid, `φ = jπ/n` and `α = π/k` satisfy the hypotheses of part (1). -/
theorem grid_hyp {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    0 < (j : ℝ) * Real.pi / n ∧ 0 < Real.pi / k ∧
      (j : ℝ) * Real.pi / n + Real.pi / k < Real.pi := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hn', div_pos Real.pi_pos hk', ?_⟩
  have hc : (j : ℝ) * k + n < n * k := by exact_mod_cast hjk
  rw [div_add_div _ _ hn'.ne' hk'.ne', div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma grid_nphi {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n : ℝ) * (j * Real.pi / n) = j * Real.pi := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Part (3): the grid radius is positive. -/
theorem gridR_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) : 0 < gridR k n j := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn]
  exact sineRatio_pos h1 h2 h3

/-- Part (3): the base `sin ((j + c) π / n) / sin (π / k)` of the pair value is positive. -/
theorem grid_ratio_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    0 < Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [grid_angle hk hn]
  exact div_pos (sin_add_pos h1 h2 h3) (sin_alpha_pos h1 h2 h3)

lemma pow_mul_exp_pi_div (ρ : ℝ) {k : ℕ} (hk : 0 < k) :
    ((ρ : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ k = -((ρ ^ k : ℝ) : ℂ) ∧
      ((ρ : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ k = -((ρ ^ k : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : (k : ℂ) * (((Real.pi / k : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
    push_cast
    field_simp
  constructor
  · rw [mul_pow, ← Complex.exp_nat_mul, e, Complex.exp_pi_mul_I]
    push_cast
    ring
  · rw [mul_pow, ← Complex.exp_nat_mul, mul_neg, e, Complex.exp_neg_pi_mul_I]
    push_cast
    ring

/-- Part (3): `r_j exp(± iπ/k)` are roots of `v^k = -x_j`, `x_j = r_j^k` (the `q = 0` section
of (F)). -/
theorem grid_roots {k n j : ℕ} (hjk : j * k + n < n * k) :
    ((gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ k =
        -((gridR k n j ^ k : ℝ) : ℂ) ∧
      ((gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ k =
        -((gridR k n j ^ k : ℝ) : ℂ) :=
  pow_mul_exp_pi_div _ (grid_pos_of hjk).1

/-- Part (3), the main grid statement: the `q = 0` principal pair of (F) at `x = r_j^k`,
`(1/k) [(1 - r_j e^{iπ/k})^{-n} + (1 - r_j e^{-iπ/k})^{-n}]`, equals
`(2/k) (-1)^j (sin ((j + c) π / n) / sin (π / k))^n`. -/
theorem grid_principal_pair {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (1 / (k : ℂ)) *
        ((((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n)⁻¹ +
          (((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n)⁻¹) =
      (2 / (k : ℂ)) * (-1) ^ j *
        (((Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
          ℂ) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn, conj_pair_sum h1 h2 h3 n j (grid_nphi hn j), grid_angle hk hn]
  ring

/-- Part (3) with integer powers `(1 - v)^(-n)`. -/
theorem grid_principal_pair_zpow {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (1 / (k : ℂ)) *
        (((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ (-(n : ℤ)) +
          ((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ (-(n : ℤ))) =
      (2 / (k : ℂ)) * (-1) ^ j *
        (((Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
          ℂ) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact grid_principal_pair hj hjk

/-- Rank two (chapter 8, lines 1457 to 1459): for `k = 2`, `r_j = tan (jπ/n)` and the pair of
roots `±i r_j` gives `(-1)^j cos (jπ/n)^n`. -/
theorem rank_two_pair {n j : ℕ} (hj : 1 ≤ j) (h : 2 * j < n) :
    gridR 2 n j = Real.tan (j * Real.pi / n) ∧
      (1 / ((2 : ℕ) : ℂ)) *
          ((((1 : ℂ) - (gridR 2 n j : ℂ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ n)⁻¹ +
            (((1 : ℂ) - (gridR 2 n j : ℂ) *
              Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ n)⁻¹) =
        (-1) ^ j * ((Real.cos (j * Real.pi / n) ^ n : ℝ) : ℂ) := by
  have hjk : j * 2 + n < n * 2 := by omega
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  have hc : Real.sin (((j : ℝ) + (n : ℝ) / ((2 : ℕ) : ℝ)) * Real.pi / n) =
      Real.cos (j * Real.pi / n) := by
    rw [grid_angle hk hn, Nat.cast_ofNat, Real.sin_add_pi_div_two]
  constructor
  · unfold gridR
    rw [hc, Real.tan_eq_sin_div_cos]
  · rw [grid_principal_pair hj hjk, hc]
    simp only [Nat.cast_ofNat]
    rw [Real.sin_pi_div_two, div_one]
    push_cast
    ring

/-! ### Part (4): the reversed orientation -/

/-- Part (4), general angle: with `ρ = 1/r` and `v0 = ρ exp(-iα)`,
`v0^n / (1 - v0)^n = (-1)^n (1 - r exp(iα))^(-n)`. -/
theorem recip_quot_neg {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) (n : ℕ) :
    (((sineRatio φ α)⁻¹ : ℝ) * Complex.exp (-(α * I))) ^ n /
        ((1 : ℂ) - ((sineRatio φ α)⁻¹ : ℝ) * Complex.exp (-(α * I))) ^ n =
      (-1) ^ n * (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I)) ^ n)⁻¹ := by
  have hr : (sineRatio φ α : ℂ) ≠ 0 := by exact_mod_cast (sineRatio_pos hφ hα hπ).ne'
  have hw : (1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (α * I) ≠ 0 := by
    rw [one_sub_ratio_mul_exp_pos hφ hα hπ]
    exact mul_ne_zero (by exact_mod_cast (div_pos (sin_alpha_pos hφ hα hπ)
      (sin_add_pos hφ hα hπ)).ne') (Complex.exp_ne_zero _)
  rw [Complex.exp_neg, Complex.ofReal_inv]
  set r : ℂ := (sineRatio φ α : ℂ)
  set E : ℂ := Complex.exp (α * I)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have h1 : (1 : ℂ) - r⁻¹ * E⁻¹ = -(r⁻¹ * E⁻¹) * (1 - r * E) := by
    field_simp
    ring
  have key : r⁻¹ * E⁻¹ / (1 - r⁻¹ * E⁻¹) = -(1 - r * E)⁻¹ := by
    rw [h1]
    field_simp
  rw [← div_pow, key, neg_pow, inv_pow]

/-- Part (4), general angle, conjugate root: with `v1 = ρ exp(iα)`,
`v1^n / (1 - v1)^n = (-1)^n (1 - r exp(-iα))^(-n)`. -/
theorem recip_quot_pos {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) (n : ℕ) :
    (((sineRatio φ α)⁻¹ : ℝ) * Complex.exp (α * I)) ^ n /
        ((1 : ℂ) - ((sineRatio φ α)⁻¹ : ℝ) * Complex.exp (α * I)) ^ n =
      (-1) ^ n * (((1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I))) ^ n)⁻¹ := by
  have hr : (sineRatio φ α : ℂ) ≠ 0 := by exact_mod_cast (sineRatio_pos hφ hα hπ).ne'
  have hw : (1 : ℂ) - (sineRatio φ α : ℂ) * Complex.exp (-(α * I)) ≠ 0 := by
    rw [one_sub_ratio_mul_exp_neg hφ hα hπ]
    exact mul_ne_zero (by exact_mod_cast (div_pos (sin_alpha_pos hφ hα hπ)
      (sin_add_pos hφ hα hπ)).ne') (Complex.exp_ne_zero _)
  have he : Complex.exp ((α : ℂ) * I) = (Complex.exp (-((α : ℂ) * I)))⁻¹ := by
    rw [Complex.exp_neg, inv_inv]
  rw [he, Complex.ofReal_inv]
  set r : ℂ := (sineRatio φ α : ℂ)
  set E : ℂ := Complex.exp (-((α : ℂ) * I))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have h1 : (1 : ℂ) - r⁻¹ * E⁻¹ = -(r⁻¹ * E⁻¹) * (1 - r * E) := by
    field_simp
    ring
  have key : r⁻¹ * E⁻¹ / (1 - r⁻¹ * E⁻¹) = -(1 - r * E)⁻¹ := by
    rw [h1]
    field_simp
  rw [← div_pow, key, neg_pow, inv_pow]

/-- Part (4): `(r_j⁻¹ exp(± iπ/k))^k = -(r_j⁻¹)^k`, so `ρ exp(± iπ/k)` are roots of the `q = 0`
section `v^k = -x` of (R) at `x = r_j^(-k)`. -/
theorem grid_reversed_roots {k n j : ℕ} (hjk : j * k + n < n * k) :
    ((((gridR k n j)⁻¹ : ℝ) : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ k =
        -(((gridR k n j)⁻¹ ^ k : ℝ) : ℂ) ∧
      ((((gridR k n j)⁻¹ : ℝ) : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ k =
        -(((gridR k n j)⁻¹ ^ k : ℝ) : ℂ) :=
  pow_mul_exp_pi_div _ (grid_pos_of hjk).1

/-- Part (4) on the grid: with `ρ = 1/r_j` and `v0 = ρ exp(-iπ/k)`,
`v0^n/(1-v0)^n = (-1)^n (1 - r_j exp(iπ/k))^(-n) = (-1)^(n+j) (sin((j+c)π/n)/sin(π/k))^n`. -/
theorem grid_reversed_root {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n /
        ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n =
      (-1) ^ n * (((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n)⁻¹ ∧
    (((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n /
        ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n =
      (-1) ^ (n + j) *
        (((Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
          ℂ) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn, grid_angle hk hn, recip_quot_neg h1 h2 h3 n,
    inv_pow_one_sub_ratio_mul_exp_pos h1 h2 h3 n j (grid_nphi hn j)]
  refine ⟨rfl, ?_⟩
  rw [pow_add]
  ring

/-- Part (4) on the grid, conjugate root `v1 = ρ exp(iπ/k)`: the same value
`(-1)^(n+j) (sin((j+c)π/n)/sin(π/k))^n`. -/
theorem grid_reversed_root_conj {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n /
        ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n =
      (-1) ^ (n + j) *
        (((Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
          ℂ) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn, grid_angle hk hn, recip_quot_pos h1 h2 h3 n,
    inv_pow_one_sub_ratio_mul_exp_neg h1 h2 h3 n j (grid_nphi hn j), pow_add]
  ring

/-- `(-1)^(D - j) = (-1)^(D + j)` when `j ≤ D`. -/
lemma neg_one_pow_sub_eq_add {R : Type*} [Monoid R] [HasDistribNeg R] {D j : ℕ} (h : j ≤ D) :
    (-1 : R) ^ (D - j) = (-1) ^ (D + j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, show j + t + j = t + 2 * j by ring, pow_add, pow_mul]
  simp

/-- Part (4), sign with an arbitrary positive prefactor: `(-1)^(D+n) P` times the `q = 0` pair of
(R) equals `(-1)^(D+j)` times the positive real number `2 P (sin((j+c)π/n)/sin(π/k))^n`. -/
theorem grid_reversed_pair_sign_of_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D : ℕ) {P : ℝ} (hP : 0 < P) :
    ((-1 : ℂ) ^ (D + n) * (P : ℂ)) *
        ((((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n +
          (((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n) =
      (-1) ^ (D + j) *
        ((2 * P *
          (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
            ℂ) ∧
    0 < 2 * P * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n := by
  have hX := grid_ratio_pos hj hjk
  refine ⟨?_, by positivity⟩
  rw [(grid_reversed_root hj hjk).2, grid_reversed_root_conj hj hjk]
  have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := neg_one_pow_mul_self n
  push_cast
  rw [pow_add, pow_add, pow_add]
  linear_combination
    (2 * (P : ℂ) *
      (Complex.sin (((j : ℂ) + (n : ℂ) / k) * Real.pi / n) / Complex.sin (Real.pi / k)) ^ n *
        (-1) ^ D * (-1) ^ j) * hsq

/-- Part (4), the actual prefactor of (R) at `q = 0`: `(-1)^(D+n) x^(-m) binom(n,0)/k` with
`x = r_j^(-k)`. The `q = 0` pair of (R) at `x` has sign `(-1)^(D+j)`. -/
theorem grid_reversed_pair_sign {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    ((-1 : ℂ) ^ (D + n) * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k : ℝ)) *
        ((((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n +
          (((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n) =
      (-1) ^ (D + j) *
        ((2 * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k) *
          (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) : ℂ) ∧
    0 < 2 * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k) *
          (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n := by
  have hr := gridR_pos hj hjk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (grid_pos_of hjk).1
  exact grid_reversed_pair_sign_of_pos hj hjk D (by positivity)

/-- Part (4) in the text's form: when `j ≤ D` the sign is `(-1)^(D-j)`. -/
theorem grid_reversed_pair_sign_sub {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ)
    (hjD : j ≤ D) :
    ((-1 : ℂ) ^ (D + n) * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k : ℝ)) *
        ((((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * I))) ^ n +
          (((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n /
            ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * I)) ^ n) =
      (-1) ^ (D - j) *
        ((2 * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k) *
          (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) :
            ℂ) := by
  rw [neg_one_pow_sub_eq_add hjD]
  exact (grid_reversed_pair_sign hj hjk D m).1

/-! ### Part (5): monotonicity and the forward half -/

lemma sin_mul_sin_sub (φ₁ φ₂ α : ℝ) :
    Real.sin φ₂ * Real.sin (φ₁ + α) - Real.sin φ₁ * Real.sin (φ₂ + α) =
      Real.sin (φ₂ - φ₁) * Real.sin α := by
  rw [Real.sin_add, Real.sin_add, Real.sin_sub]
  ring

/-- Part (5), general angle: the sine ratio is strictly increasing in `φ`. -/
theorem sineRatio_lt {φ₁ φ₂ α : ℝ} (h1 : 0 < φ₁) (h12 : φ₁ < φ₂) (hα : 0 < α)
    (h2 : φ₂ + α < Real.pi) : sineRatio φ₁ α < sineRatio φ₂ α := by
  have hs1 : 0 < Real.sin (φ₁ + α) := sin_add_pos h1 hα (by linarith)
  have hs2 : 0 < Real.sin (φ₂ + α) := sin_add_pos (by linarith) hα h2
  have hd : 0 < Real.sin (φ₂ - φ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ha : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  unfold sineRatio
  rw [div_lt_div_iff₀ hs1 hs2]
  nlinarith [sin_mul_sin_sub φ₁ φ₂ α, mul_pos hd ha]

lemma sineRatio_half {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi) :
    sineRatio ((Real.pi - α) / 2) α = 1 := by
  unfold sineRatio
  have e1 : Real.sin ((Real.pi - α) / 2) = Real.cos (α / 2) := by
    rw [show (Real.pi - α) / 2 = Real.pi / 2 - α / 2 by ring, Real.sin_pi_div_two_sub]
  have e2 : Real.sin ((Real.pi - α) / 2 + α) = Real.cos (α / 2) := by
    rw [show (Real.pi - α) / 2 + α = α / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hc : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [e1, e2, div_self hc.ne']

theorem sineRatio_le_one_iff {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    sineRatio φ α ≤ 1 ↔ φ ≤ (Real.pi - α) / 2 := by
  have hαπ : α < Real.pi := by linarith
  have hh := sineRatio_half hα hαπ
  have hs0 : 0 < (Real.pi - α) / 2 := by linarith
  have hs1 : (Real.pi - α) / 2 + α < Real.pi := by linarith
  constructor
  · intro h
    by_contra hc
    have := sineRatio_lt hs0 (not_le.mp hc) hα hπ
    linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · have := sineRatio_lt hφ h hα hs1
      linarith
    · rw [h, hh]

theorem sineRatio_eq_one_iff {φ α : ℝ} (hφ : 0 < φ) (hα : 0 < α) (hπ : φ + α < Real.pi) :
    sineRatio φ α = 1 ↔ φ = (Real.pi - α) / 2 := by
  have hαπ : α < Real.pi := by linarith
  have hh := sineRatio_half hα hαπ
  have hs0 : 0 < (Real.pi - α) / 2 := by linarith
  have hs1 : (Real.pi - α) / 2 + α < Real.pi := by linarith
  constructor
  · intro h
    rcases lt_trichotomy φ ((Real.pi - α) / 2) with h' | h' | h'
    · have := sineRatio_lt hφ h' hα hs1
      linarith
    · exact h'
    · have := sineRatio_lt hs0 h' hα hπ
      linarith
  · intro h
    rw [h, hh]

lemma grid_half_key {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    (Real.pi - Real.pi / k) / 2 - j * Real.pi / n =
      Real.pi / (2 * n * k) * ((n : ℝ) * k - n - 2 * j * k) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma grid_half_le_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    (j : ℝ) * Real.pi / n ≤ (Real.pi - Real.pi / k) / 2 ↔ 2 * j * k + n ≤ n * k := by
  have key := grid_half_key hk hn j
  have hc : 0 < Real.pi / (2 * n * k) := by positivity
  constructor
  · intro h
    have h' : 0 ≤ Real.pi / (2 * n * k) * ((n : ℝ) * k - n - 2 * j * k) := by
      rw [← key]; linarith
    have h'' := (mul_nonneg_iff_of_pos_left hc).mp h'
    exact_mod_cast (show ((2 * j * k + n : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) by push_cast; linarith)
  · intro h
    have hr : ((2 * j * k + n : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    have : 0 ≤ Real.pi / (2 * n * k) * ((n : ℝ) * k - n - 2 * j * k) :=
      mul_nonneg hc.le (by linarith)
    linarith

lemma grid_half_eq_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    (j : ℝ) * Real.pi / n = (Real.pi - Real.pi / k) / 2 ↔ 2 * j * k + n = n * k := by
  have key := grid_half_key hk hn j
  have hc : 0 < Real.pi / (2 * n * k) := by positivity
  constructor
  · intro h
    have h' : Real.pi / (2 * n * k) * ((n : ℝ) * k - n - 2 * j * k) = 0 := by
      rw [← key, h, sub_self]
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hc.ne'
    · exact_mod_cast (show ((2 * j * k + n : ℕ) : ℝ) = ((n * k : ℕ) : ℝ) by push_cast; linarith)
  · intro h
    have hr : ((2 * j * k + n : ℕ) : ℝ) = ((n * k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    have : (Real.pi - Real.pi / k) / 2 - j * Real.pi / n = 0 := by
      rw [key, show (n : ℝ) * k - n - 2 * j * k = 0 by linarith, mul_zero]
    linarith

/-- Part (5): the grid radii strictly increase: `r_j < r_j'` for `1 ≤ j < j'` with
`j' k + n < n k`. -/
theorem gridR_lt_of_lt {k n j j' : ℕ} (hj : 1 ≤ j) (hjj' : j < j') (hj'k : j' * k + n < n * k) :
    gridR k n j < gridR k n j' := by
  have hjk : j * k + n < n * k :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right k hjj'.le) n) hj'k
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, _⟩ := grid_hyp hj hjk
  obtain ⟨_, _, h3'⟩ := grid_hyp (hj.trans hjj'.le) hj'k
  rw [gridR_eq_sineRatio hk hn, gridR_eq_sineRatio hk hn]
  have hjr : (j : ℝ) < j' := by exact_mod_cast hjj'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact sineRatio_lt h1
    ((div_lt_div_iff_of_pos_right hn').mpr (mul_lt_mul_of_pos_right hjr Real.pi_pos)) h2 h3'

/-- Part (5): `r_j < r_(j+1)` when both indices are on the grid (the hypothesis for `j + 1`
implies the one for `j`). -/
theorem gridR_lt_succ {k n j : ℕ} (hj : 1 ≤ j) (h : (j + 1) * k + n < n * k) :
    gridR k n j < gridR k n (j + 1) :=
  gridR_lt_of_lt hj (Nat.lt_succ_self j) h

/-- Part (5): the forward half: `r_j ≤ 1 ↔ 2 j k + n ≤ n k`. -/
theorem gridR_le_one_iff {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    gridR k n j ≤ 1 ↔ 2 * j * k + n ≤ n * k := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn, sineRatio_le_one_iff h1 h2 h3, grid_half_le_iff hk hn]

/-- Part (5): equality `r_j = 1` holds exactly at `2 j k + n = n k`. -/
theorem gridR_eq_one_iff {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    gridR k n j = 1 ↔ 2 * j * k + n = n * k := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [gridR_eq_sineRatio hk hn, sineRatio_eq_one_iff h1 h2 h3, grid_half_eq_iff hk hn]

/-! ### Non-vacuity: every main theorem at concrete numbers -/

section Examples

-- Parts (1) and (2) at `φ = α = π/3`, `n = 3`, `j = 1` (so `n φ = j π`).
lemma ex_hφ : (0 : ℝ) < Real.pi / 3 := by positivity
lemma ex_hπ : Real.pi / 3 + Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
lemma ex_hnj : ((3 : ℕ) : ℝ) * (Real.pi / 3) = ((1 : ℕ) : ℝ) * Real.pi := by push_cast; ring

example : 0 < sineRatio (Real.pi / 3) (Real.pi / 3) := sineRatio_pos ex_hφ ex_hφ ex_hπ

example : (1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I)) =
    ((Real.sin (Real.pi / 3) / Real.sin (Real.pi / 3 + Real.pi / 3) : ℝ) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I) :=
  one_sub_ratio_mul_exp_neg ex_hφ ex_hφ ex_hπ

example : (1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I) =
    ((Real.sin (Real.pi / 3) / Real.sin (Real.pi / 3 + Real.pi / 3) : ℝ) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I)) :=
  one_sub_ratio_mul_exp_pos ex_hφ ex_hφ ex_hπ

example : ((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3 =
    (((Real.sin (Real.pi / 3) / Real.sin (Real.pi / 3 + Real.pi / 3)) ^ 3 : ℝ) : ℂ) * (-1) ^ 1 :=
  pow_one_sub_ratio_mul_exp_neg ex_hφ ex_hφ ex_hπ 3 1 ex_hnj

example : ((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3 =
    (((Real.sin (Real.pi / 3) / Real.sin (Real.pi / 3 + Real.pi / 3)) ^ 3 : ℝ) : ℂ) * (-1) ^ 1 :=
  pow_one_sub_ratio_mul_exp_pos ex_hφ ex_hφ ex_hπ 3 1 ex_hnj

example : (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3)⁻¹ =
    (-1) ^ 1 * (((Real.sin (Real.pi / 3 + Real.pi / 3) / Real.sin (Real.pi / 3)) ^ 3 : ℝ) : ℂ) :=
  inv_pow_one_sub_ratio_mul_exp_neg ex_hφ ex_hφ ex_hπ 3 1 ex_hnj

example : (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3)⁻¹ =
    (-1) ^ 1 * (((Real.sin (Real.pi / 3 + Real.pi / 3) / Real.sin (Real.pi / 3)) ^ 3 : ℝ) : ℂ) :=
  inv_pow_one_sub_ratio_mul_exp_pos ex_hφ ex_hφ ex_hπ 3 1 ex_hnj

example : (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3)⁻¹ +
    (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3)⁻¹ =
    2 * (-1) ^ 1 * (((Real.sin (Real.pi / 3 + Real.pi / 3) / Real.sin (Real.pi / 3)) ^ 3 : ℝ) :
      ℂ) :=
  conj_pair_sum ex_hφ ex_hφ ex_hπ 3 1 ex_hnj

example : 0 < (Real.sin (Real.pi / 3 + Real.pi / 3) / Real.sin (Real.pi / 3)) ^ 3 :=
  sin_ratio_inv_pos ex_hφ ex_hφ ex_hπ 3

-- Part (3) at `k = 2`, `n = 5`, `j = 1` (`1 * 2 + 5 < 5 * 2`).
example : 0 < ((1 : ℕ) : ℝ) * Real.pi / (5 : ℕ) ∧ 0 < Real.pi / (2 : ℕ) ∧
    ((1 : ℕ) : ℝ) * Real.pi / (5 : ℕ) + Real.pi / (2 : ℕ) < Real.pi :=
  grid_hyp (k := 2) (n := 5) (j := 1) (by norm_num) (by norm_num)

example : 0 < gridR 2 5 1 := gridR_pos (by norm_num) (by norm_num)

example : 0 < Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
    Real.sin (Real.pi / (2 : ℕ)) :=
  grid_ratio_pos (k := 2) (n := 5) (j := 1) (by norm_num) (by norm_num)

example : ((gridR 2 5 1 : ℂ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 2 =
    -((gridR 2 5 1 ^ 2 : ℝ) : ℂ) :=
  (grid_roots (k := 2) (n := 5) (j := 1) (by norm_num)).1

example : (1 / ((2 : ℕ) : ℂ)) *
      ((((1 : ℂ) - (gridR 2 5 1 : ℂ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 5)⁻¹ +
        (((1 : ℂ) - (gridR 2 5 1 : ℂ) *
          Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ 5)⁻¹) =
    (2 / ((2 : ℕ) : ℂ)) * (-1) ^ 1 *
      (((Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
        Real.sin (Real.pi / (2 : ℕ))) ^ 5 : ℝ) : ℂ) :=
  grid_principal_pair (by norm_num) (by norm_num)

example : (1 / ((2 : ℕ) : ℂ)) *
      (((1 : ℂ) - (gridR 2 5 1 : ℂ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^
          (-((5 : ℕ) : ℤ)) +
        ((1 : ℂ) - (gridR 2 5 1 : ℂ) *
          Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ (-((5 : ℕ) : ℤ))) =
    (2 / ((2 : ℕ) : ℂ)) * (-1) ^ 1 *
      (((Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
        Real.sin (Real.pi / (2 : ℕ))) ^ 5 : ℝ) : ℂ) :=
  grid_principal_pair_zpow (by norm_num) (by norm_num)

example : gridR 2 5 1 = Real.tan (((1 : ℕ) : ℝ) * Real.pi / (5 : ℕ)) :=
  (rank_two_pair (n := 5) (j := 1) (by norm_num) (by norm_num)).1

-- Part (4) at `k = 2`, `n = 5`, `j = 1`; `m = ⌈5/2⌉ = 3`, `D = n - m = 2`.
example : 0 < sineRatio (Real.pi / 3) (Real.pi / 3) := sineRatio_pos ex_hφ ex_hφ ex_hπ

example : (((sineRatio (Real.pi / 3) (Real.pi / 3))⁻¹ : ℝ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3 /
      ((1 : ℂ) - ((sineRatio (Real.pi / 3) (Real.pi / 3))⁻¹ : ℝ) *
        Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3 =
    (-1) ^ 3 * (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3)⁻¹ :=
  recip_quot_neg ex_hφ ex_hφ ex_hπ 3

example : (((sineRatio (Real.pi / 3) (Real.pi / 3))⁻¹ : ℝ) *
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3 /
      ((1 : ℂ) - ((sineRatio (Real.pi / 3) (Real.pi / 3))⁻¹ : ℝ) *
        Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * I)) ^ 3 =
    (-1) ^ 3 * (((1 : ℂ) - (sineRatio (Real.pi / 3) (Real.pi / 3) : ℂ) *
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * I))) ^ 3)⁻¹ :=
  recip_quot_pos ex_hφ ex_hφ ex_hπ 3

example : ((((gridR 2 5 1)⁻¹ : ℝ) : ℂ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 2 =
    -(((gridR 2 5 1)⁻¹ ^ 2 : ℝ) : ℂ) :=
  (grid_reversed_roots (k := 2) (n := 5) (j := 1) (by norm_num)).1

example : (((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ 5 /
      ((1 : ℂ) - ((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ 5 =
    (-1) ^ (5 + 1) *
      (((Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
        Real.sin (Real.pi / (2 : ℕ))) ^ 5 : ℝ) : ℂ) :=
  (grid_reversed_root (by norm_num) (by norm_num)).2

example : (((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 5 /
      ((1 : ℂ) - ((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 5 =
    (-1) ^ (5 + 1) *
      (((Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
        Real.sin (Real.pi / (2 : ℕ))) ^ 5 : ℝ) : ℂ) :=
  grid_reversed_root_conj (by norm_num) (by norm_num)

example : (0 : ℝ) < 2 * ((((gridR 2 5 1)⁻¹ ^ 2) ^ 3)⁻¹ / ((2 : ℕ) : ℝ)) *
    (Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
      Real.sin (Real.pi / (2 : ℕ))) ^ 5 :=
  (grid_reversed_pair_sign (k := 2) (n := 5) (j := 1) (by norm_num) (by norm_num) 2 3).2

example : ((-1 : ℂ) ^ (2 + 5) * ((((gridR 2 5 1)⁻¹ ^ 2) ^ 3)⁻¹ / ((2 : ℕ) : ℝ) : ℝ)) *
      ((((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ 5 /
          ((1 : ℂ) - ((gridR 2 5 1)⁻¹ : ℝ) *
            Complex.exp (-(((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I))) ^ 5 +
        (((gridR 2 5 1)⁻¹ : ℝ) * Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 5 /
          ((1 : ℂ) - ((gridR 2 5 1)⁻¹ : ℝ) *
            Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I)) ^ 5) =
    (-1) ^ (2 - 1) *
      ((2 * ((((gridR 2 5 1)⁻¹ ^ 2) ^ 3)⁻¹ / ((2 : ℕ) : ℝ)) *
        (Real.sin ((((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ) / (2 : ℕ)) * Real.pi / (5 : ℕ)) /
          Real.sin (Real.pi / (2 : ℕ))) ^ 5 : ℝ) : ℂ) :=
  grid_reversed_pair_sign_sub (by norm_num) (by norm_num) 2 3 (by norm_num)

example : (-1 : ℤ) ^ (5 - 2) = (-1) ^ (5 + 2) := neg_one_pow_sub_eq_add (by norm_num)

-- Part (5): `k = 3`, `n = 7`: `r_1 < r_2` (`2 * 3 + 7 < 21`); `k = 2`, `n = 5`: `r_1 ≤ 1`,
-- `r_2 > 1`; `k = 2`, `n = 4`: `r_1 = 1` (`2 * 1 * 2 + 4 = 4 * 2`).
example : sineRatio (Real.pi / 6) (Real.pi / 3) < sineRatio (Real.pi / 3) (Real.pi / 3) :=
  sineRatio_lt (by positivity) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos])

example : gridR 3 7 1 < gridR 3 7 2 := gridR_lt_of_lt (by norm_num) (by norm_num) (by norm_num)

example : gridR 3 7 1 < gridR 3 7 (1 + 1) := gridR_lt_succ (by norm_num) (by norm_num)

example : gridR 2 5 1 ≤ 1 := (gridR_le_one_iff (by norm_num) (by norm_num)).mpr (by norm_num)

example : ¬ gridR 2 5 2 ≤ 1 := fun h =>
  absurd ((gridR_le_one_iff (by norm_num) (by norm_num)).mp h) (by norm_num)

example : gridR 2 4 1 = 1 := (gridR_eq_one_iff (by norm_num) (by norm_num)).mpr (by norm_num)

example : gridR 2 5 1 ≠ 1 := fun h =>
  absurd ((gridR_eq_one_iff (by norm_num) (by norm_num)).mp h) (by norm_num)

example : sineRatio (Real.pi / 3) (Real.pi / 3) ≤ 1 ↔
    Real.pi / 3 ≤ (Real.pi - Real.pi / 3) / 2 := sineRatio_le_one_iff ex_hφ ex_hφ ex_hπ

example : sineRatio (Real.pi / 3) (Real.pi / 3) = 1 ↔
    Real.pi / 3 = (Real.pi - Real.pi / 3) / 2 := sineRatio_eq_one_iff ex_hφ ex_hφ ex_hπ

end Examples

end

end Hypersimplex

#print axioms Hypersimplex.sineRatio_pos
#print axioms Hypersimplex.one_sub_ratio_mul_exp_neg
#print axioms Hypersimplex.one_sub_ratio_mul_exp_pos
#print axioms Hypersimplex.pow_one_sub_ratio_mul_exp_neg
#print axioms Hypersimplex.pow_one_sub_ratio_mul_exp_pos
#print axioms Hypersimplex.inv_pow_one_sub_ratio_mul_exp_neg
#print axioms Hypersimplex.inv_pow_one_sub_ratio_mul_exp_pos
#print axioms Hypersimplex.conj_pair_sum
#print axioms Hypersimplex.sin_ratio_inv_pos
#print axioms Hypersimplex.grid_hyp
#print axioms Hypersimplex.gridR_pos
#print axioms Hypersimplex.grid_ratio_pos
#print axioms Hypersimplex.grid_roots
#print axioms Hypersimplex.grid_principal_pair
#print axioms Hypersimplex.grid_principal_pair_zpow
#print axioms Hypersimplex.rank_two_pair
#print axioms Hypersimplex.recip_quot_neg
#print axioms Hypersimplex.recip_quot_pos
#print axioms Hypersimplex.grid_reversed_roots
#print axioms Hypersimplex.grid_reversed_root
#print axioms Hypersimplex.grid_reversed_root_conj
#print axioms Hypersimplex.neg_one_pow_sub_eq_add
#print axioms Hypersimplex.grid_reversed_pair_sign_of_pos
#print axioms Hypersimplex.grid_reversed_pair_sign
#print axioms Hypersimplex.grid_reversed_pair_sign_sub
#print axioms Hypersimplex.sineRatio_lt
#print axioms Hypersimplex.sineRatio_le_one_iff
#print axioms Hypersimplex.sineRatio_eq_one_iff
#print axioms Hypersimplex.gridR_lt_of_lt
#print axioms Hypersimplex.gridR_lt_succ
#print axioms Hypersimplex.gridR_le_one_iff
#print axioms Hypersimplex.gridR_eq_one_iff
