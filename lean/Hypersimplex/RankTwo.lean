/-
# Rank two of the hypersimplex sine-grid test

This file proves, with exact real and complex arithmetic and no numerics, the rank-two part of
`PROOF-6.md`:

* chapter 8, "Low rank at large ratio", lines 1457 to 1466 (the paragraph "For k=2 write
  theta=j*pi/n ..."), and the exceptional pair (n, k) = (4, 2) of chapter 10 (lines 1744 and
  1753 to 1754);
* it uses the notation of chapter 1 (lines 33 to 113): formula (F) at lines 50 to 54, the sine grid
  r_j = sin(j pi/n) / sin((j+c) pi/n), x_j = r_j^k at lines 69 to 72, condition (G) at lines 94 to 95,
  and D = n - ceil(n/k) at line 42.

What is proved, in plain words.

1. `mul_one_sub_rpow_le`: for a real exponent mu >= 0 and 0 <= y <= 1,
   y (1-y)^mu <= (1/(mu+1)) (mu/(mu+1))^mu, the value at y = 1/(mu+1) (`mul_one_sub_rpow_at_max`).
2. `two_mul_rpow_lt_one`: 2 (1 - 2/n)^((n-2)/2) < 1 for every natural n >= 5;
   `two_mul_rpow_four`: the same expression equals 1 at n = 4.
3. `rank_two_bound`: for n >= 5 and 0 <= y <= 1,
   n y (1-y)^((n-2)/2) <= 2 (1-2/n)^((n-2)/2) < 1.
4. `F2` is the right side of (F) for k = 2 at x, with its three roots: v = +-i sqrt x (section
   q = 0, weight 1/2) and v = -x (section q = 1, weight -binom(n,1)). `sq_eq_neg_iff` says the first
   two are exactly the roots of v^2 = -x; `F2_im` says F2 is real. `gridRadius_two` says the
   sine-grid radius for k = 2 is tan(j pi/n). `F2_closed_form` / `F2_closed_form_grid`: with
   theta = j pi/n, F2(tan(theta)^2) = (-1)^j cos(theta)^n (1 + (-1)^j n sin(theta)^2 cos(theta)^(n-2)).
5. `rank_two_grid_sign`: for n >= 5 and 1 <= j <= D-1, (-1)^j F2(x_j) is a positive real number
   (stated in the `ComplexOrder` order of the complex numbers, and again as real part > 0 and
   imaginary part = 0 in `rank_two_grid_sign_re_im`). `rank_two_exception`: at n = 4 the only grid
   index is j = 1, and F2(x_1) = F2(1) = 0.
6. `E4_eq`: with E(t) = binom(2t+3,3) - 4 binom(t+2,3) (the lattice count of the 4-dimensional
   hypersimplex Delta_{2,4} at dilation t, by the inclusion-exclusion of line 45),
   E(t) = binom(t+3,3) + 2 binom(t+2,3) + binom(t+1,3) for every t, i.e. the coefficients of
   (1+x)^2/(1-x)^4; `E4_values`: E(0) = 1, E(1) = 6, E(2) = 19; `E4_series`: the formal power series
   identity (sum_t E(t) x^t) (1-x)^4 = (1+x)^2, so the numerator H at (4,2) is 1 + 2x + x^2.

Not formalized here: the identity (F) itself for general k (chapter 1), and the fact that E(t) is the
lattice count (it is taken as the definition, as the unit asks).
-/
import Mathlib

namespace Hypersimplex

open Real

/-! ## (1) The one-variable maximum -/

/-- (1) For a real exponent `μ ≥ 0` and `0 ≤ y ≤ 1`: `y (1-y)^μ ≤ (1/(μ+1)) (μ/(μ+1))^μ`
(real powers; `0^0 = 1`). Proof: weighted AM-GM with weights `1/(μ+1)`, `μ/(μ+1)`. -/
theorem mul_one_sub_rpow_le {μ y : ℝ} (hμ : 0 ≤ μ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * (1 - y) ^ μ ≤ (1 / (μ + 1)) * (μ / (μ + 1)) ^ μ := by
  rcases hμ.eq_or_lt with rfl | hμpos
  · simp only [Real.rpow_zero, mul_one, zero_add, div_one]
    exact hy1
  · have hμ1 : 0 < μ + 1 := by linarith
    have h1y : 0 ≤ 1 - y := by linarith
    set p₁ : ℝ := (μ + 1) * y with hp₁
    set p₂ : ℝ := ((μ + 1) / μ) * (1 - y) with hp₂
    have hp₁0 : 0 ≤ p₁ := by positivity
    have hp₂0 : 0 ≤ p₂ := by positivity
    have hw₁ : (0 : ℝ) ≤ 1 / (μ + 1) := by positivity
    have hw₂ : (0 : ℝ) ≤ μ / (μ + 1) := by positivity
    have hw : 1 / (μ + 1) + μ / (μ + 1) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hμ1.ne']; ring
    have key := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁0 hp₂0 hw
    have hsum : 1 / (μ + 1) * p₁ + μ / (μ + 1) * p₂ = 1 := by
      rw [hp₁, hp₂]; field_simp; ring
    rw [hsum] at key
    have hpow := Real.rpow_le_rpow (by positivity) key hμ1.le
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp₁0, ← Real.rpow_mul hp₂0] at hpow
    have e1 : 1 / (μ + 1) * (μ + 1) = 1 := by field_simp
    have e2 : μ / (μ + 1) * (μ + 1) = μ := by field_simp
    rw [e1, e2, Real.rpow_one, hp₂, Real.mul_rpow (by positivity) h1y] at hpow
    -- hpow : (μ+1) * y * (((μ+1)/μ)^μ * (1-y)^μ) ≤ 1
    have hA : ((μ + 1) / μ) ^ μ * (μ / (μ + 1)) ^ μ = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : (μ + 1) / μ * (μ / (μ + 1)) = 1 := by field_simp
      rw [this, Real.one_rpow]
    have hBpos : 0 < (μ / (μ + 1)) ^ μ := Real.rpow_pos_of_pos (by positivity) _
    have hApos : 0 < ((μ + 1) / μ) ^ μ := Real.rpow_pos_of_pos (by positivity) _
    rw [hp₁] at hpow
    have : y * (1 - y) ^ μ * (μ + 1) * ((μ + 1) / μ) ^ μ ≤ 1 := by nlinarith
    calc y * (1 - y) ^ μ
        = y * (1 - y) ^ μ * (μ + 1) * ((μ + 1) / μ) ^ μ * ((1 / (μ + 1)) * (μ / (μ + 1)) ^ μ) := by
          have : y * (1 - y) ^ μ * (μ + 1) * ((μ + 1) / μ) ^ μ * ((1 / (μ + 1)) * (μ / (μ + 1)) ^ μ)
              = y * (1 - y) ^ μ * ((μ + 1) * (1 / (μ + 1))) *
                (((μ + 1) / μ) ^ μ * (μ / (μ + 1)) ^ μ) := by ring
          rw [this, hA, mul_one_div_cancel hμ1.ne', mul_one, mul_one]
      _ ≤ 1 * ((1 / (μ + 1)) * (μ / (μ + 1)) ^ μ) := by gcongr
      _ = (1 / (μ + 1)) * (μ / (μ + 1)) ^ μ := one_mul _

/-- The right side of (1) is the value of `y (1-y)^μ` at `y = 1/(μ+1)`. -/
theorem mul_one_sub_rpow_at_max {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 / (μ + 1)) * (1 - 1 / (μ + 1)) ^ μ = (1 / (μ + 1)) * (μ / (μ + 1)) ^ μ := by
  have hμ1 : 0 < μ + 1 := by linarith
  have : 1 - 1 / (μ + 1) = μ / (μ + 1) := by field_simp; ring
  rw [this]

/-! ## (2) The maximum value is below one from `n = 5` on -/

/-- The first three terms of the binomial expansion bound `(1+x)^m` from below for `x ≥ 0`. -/
theorem binom_three_terms {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    1 + m * x + m * (m - 1) / 2 * x ^ 2 ≤ (1 + x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m * (m - 1) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    rw [pow_succ (1 + x) m]
    push_cast
    have h1 : 0 ≤ 1 + x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih h1, mul_nonneg hm (pow_nonneg hx 3)]

/-- `(1 - 2/n)^(n-2) < 1/4` for natural `n ≥ 5` (natural power). -/
theorem one_sub_two_div_pow_lt (n : ℕ) (hn : 5 ≤ n) :
    (1 - 2 / (n : ℝ)) ^ (n - 2) < 1 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have hmpos : (0 : ℝ) < m := by linarith
  simp only [Nat.add_sub_cancel]
  have hb := binom_three_terms (x := 2 / (m : ℝ)) (by positivity) m
  have h4 : 4 < (1 + 2 / (m : ℝ)) ^ m := by
    refine lt_of_lt_of_le ?_ hb
    have : (m : ℝ) * (2 / m) = 2 := by field_simp
    rw [this]
    have : (m : ℝ) * (m - 1) / 2 * (2 / m) ^ 2 = 2 * (m - 1) / m := by field_simp
    rw [this]
    have : 1 < 2 * ((m : ℝ) - 1) / m := by rw [lt_div_iff₀ hmpos]; linarith
    linarith
  have heq : (1 - 2 / ((m + 2 : ℕ) : ℝ)) = 1 / (1 + 2 / (m : ℝ)) := by
    push_cast; field_simp; ring
  rw [heq, div_pow, one_pow]
  have hpos : 0 < (1 + 2 / (m : ℝ)) ^ m := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  linarith

/-- (2) For every natural `n ≥ 5`: `2 (1 - 2/n)^((n-2)/2) < 1` (real power). -/
theorem two_mul_rpow_lt_one (n : ℕ) (hn : 5 ≤ n) :
    2 * (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2) < 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbase : 0 ≤ 1 - 2 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hnpos]; exact_mod_cast (by omega : 2 ≤ n)
  have hy0 : 0 ≤ (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2) := Real.rpow_nonneg hbase _
  have hsq : ((1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2)) ^ 2 = (1 - 2 / (n : ℝ)) ^ (n - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase, ← Real.rpow_natCast _ (n - 2)]
    congr 1
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
    ring
  have := one_sub_two_div_pow_lt n hn
  nlinarith

/-- (2) At `n = 4` the same expression is exactly `1`. -/
theorem two_mul_rpow_four : 2 * (1 - 2 / ((4 : ℕ) : ℝ)) ^ ((((4 : ℕ) : ℝ) - 2) / 2) = 1 := by
  norm_num

/-! ## (3) The deviation bound -/

/-- (3) For `n ≥ 5` and `0 ≤ y ≤ 1`: `n y (1-y)^((n-2)/2) ≤ 2 (1-2/n)^((n-2)/2) < 1`. -/
theorem rank_two_bound (n : ℕ) (hn : 5 ≤ n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    n * y * (1 - y) ^ (((n : ℝ) - 2) / 2) ≤ 2 * (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2) ∧
    2 * (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2) < 1 := by
  have hN : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hμ0 : (0 : ℝ) ≤ ((n : ℝ) - 2) / 2 := by linarith
  have h := mul_one_sub_rpow_le hμ0 hy0 hy1
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hμ1 : ((n : ℝ) - 2) / 2 + 1 = n / 2 := by ring
  have e1 : 1 / (((n : ℝ) - 2) / 2 + 1) = 2 / (n : ℝ) := by
    rw [hμ1, one_div_div]
  have e2 : (((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2 + 1) = 1 - 2 / (n : ℝ) := by
    rw [hμ1]; field_simp
  rw [e1, e2] at h
  refine ⟨?_, two_mul_rpow_lt_one n hn⟩
  calc (n : ℝ) * y * (1 - y) ^ (((n : ℝ) - 2) / 2)
      = n * (y * (1 - y) ^ (((n : ℝ) - 2) / 2)) := by ring
    _ ≤ n * (2 / n * (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2)) := by gcongr
    _ = 2 * (1 - 2 / (n : ℝ)) ^ (((n : ℝ) - 2) / 2) := by field_simp

/-- `(c^2)^((n-2)/2) = c^(n-2)` for `c ≥ 0` and `n ≥ 2` (real power on the left). -/
theorem sq_rpow_half {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (hn : 2 ≤ n) :
    (c ^ 2) ^ (((n : ℝ) - 2) / 2) = c ^ (n - 2) := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc, ← Real.rpow_natCast c (n - 2)]
  congr 1
  push_cast [Nat.cast_sub hn]
  ring

/-! ## (4) The three-term formula (F) at rank two and its closed form -/

open Complex in
/-- The right side of formula (F) for `k = 2` at `x`: the roots `v = ± i √x` of `v^2 = -x` (section
`q = 0`, weight `binom(n,0)/2 = 1/2`, summand `(1-v)^(-n)`) and the single root `v = -x` of
`v^(2-1) = -x` (section `q = 1`, weight `(-1)^1 binom(n,1)/1`, summand `v/(1-v)^n`). -/
noncomputable def F2 (n : ℕ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((1 - I * (Real.sqrt x : ℂ)) ^ (-(n : ℤ)) + (1 + I * (Real.sqrt x : ℂ)) ^ (-(n : ℤ)))
    - (n : ℂ) * (-(x : ℂ)) / (1 + (x : ℂ)) ^ n

open Complex in
/-- For `x ≥ 0` the roots of `v^2 = -x` are exactly `i √x` and `-i √x`. -/
theorem sq_eq_neg_iff {x : ℝ} (hx : 0 ≤ x) (v : ℂ) :
    v ^ 2 = -(x : ℂ) ↔ v = I * (Real.sqrt x : ℂ) ∨ v = -(I * (Real.sqrt x : ℂ)) := by
  have h : (I * (Real.sqrt x : ℂ)) ^ 2 = -(x : ℂ) := by
    rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hx]; ring
  rw [← h, sq_eq_sq_iff_eq_or_eq_neg]

open Complex in
/-- `F2 n x` is real: its two `q = 0` summands are complex conjugates. -/
theorem F2_im (n : ℕ) (x : ℝ) : (F2 n x).im = 0 := by
  have hc : (1 + I * (Real.sqrt x : ℂ)) = (starRingEnd ℂ) (1 - I * (Real.sqrt x : ℂ)) := by
    simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h3 : (n : ℂ) * (-(x : ℂ)) / (1 + (x : ℂ)) ^ n
      = (((n : ℝ) * (-x) / (1 + x) ^ n : ℝ) : ℂ) := by push_cast; ring
  unfold F2
  rw [hc, ← map_zpow₀, h3]
  generalize (1 - I * (Real.sqrt x : ℂ)) ^ (-(n : ℤ)) = z
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  simp

open Complex in
/-- (4) The closed form. For `θ = jπ/n` with `0 ≤ θ < π/2` (that is `2j < n`) and `r = tan θ`:
`F2(r^2) = (-1)^j cos(θ)^n (1 + (-1)^j n sin(θ)^2 cos(θ)^(n-2))`. -/
theorem F2_closed_form (n j : ℕ) (hn : 2 ≤ n) (hj : 2 * j < n) :
    F2 n (Real.tan (j * π / n) ^ 2) =
      (((-1 : ℝ) ^ j * Real.cos (j * π / n) ^ n *
        (1 + (-1) ^ j * n * Real.sin (j * π / n) ^ 2 * Real.cos (j * π / n) ^ (n - 2)) : ℝ) : ℂ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 ≤ (j : ℝ) * π / n := by positivity
  have hθ1 : (j : ℝ) * π / n < π / 2 := by
    rw [div_lt_div_iff₀ hnpos two_pos]
    have : (2 * j : ℝ) < n := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (j * π / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hs : 0 ≤ Real.sin (j * π / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have htan : Real.tan (j * π / n) = Real.sin (j * π / n) / Real.cos (j * π / n) :=
    Real.tan_eq_sin_div_cos _
  have hsqrt : Real.sqrt (Real.tan (j * π / n) ^ 2) = Real.tan (j * π / n) :=
    Real.sqrt_sq (by rw [htan]; positivity)
  have hnθ : (n : ℝ) * (j * π / n) = j * π := by field_simp
  have hplus : ((Real.cos (j * π / n) : ℂ) + (Real.sin (j * π / n) : ℂ) * I) ^ n = (-1) ^ j := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hnθ, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    push_cast; ring
  have hminus : ((Real.cos (j * π / n) : ℂ) - (Real.sin (j * π / n) : ℂ) * I) ^ n = (-1) ^ j := by
    have e : ((Real.cos (j * π / n) : ℂ) - (Real.sin (j * π / n) : ℂ) * I)
        = Complex.cos (-((j * π / n : ℝ) : ℂ)) + Complex.sin (-((j * π / n : ℝ) : ℂ)) * I := by
      rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [e, Complex.cos_add_sin_mul_I_pow, mul_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hnθ, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    push_cast; ring
  have hsc : Real.sin (j * π / n) ^ 2 + Real.cos (j * π / n) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  generalize Real.cos (j * π / n) = c at *
  generalize Real.sin (j * π / n) = s at *
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hscC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
  unfold F2
  rw [hsqrt, htan]
  have hw1 : (1 - I * ((s / c : ℝ) : ℂ)) = ((c : ℂ) - (s : ℂ) * I) * (c : ℂ)⁻¹ := by
    push_cast; field_simp
  have hw2 : (1 + I * ((s / c : ℝ) : ℂ)) = ((c : ℂ) + (s : ℂ) * I) * (c : ℂ)⁻¹ := by
    push_cast; field_simp
  have hinv : ((-1 : ℂ) ^ j * ((c : ℂ)⁻¹) ^ n)⁻¹ = (-1) ^ j * (c : ℂ) ^ n := by
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_neg_one, inv_inv]
  have h1x : (1 + (((s / c) ^ 2 : ℝ) : ℂ)) = ((c : ℂ) ^ 2)⁻¹ := by
    push_cast; field_simp; linear_combination hscC
  rw [hw1, hw2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_pow, hplus, hminus,
    hinv, h1x, inv_pow, div_inv_eq_mul]
  have hσ : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hq : ((s : ℂ) / c) ^ 2 * ((c : ℂ) ^ 2) ^ (m + 2) = (s : ℂ) ^ 2 * (c : ℂ) ^ m * (c : ℂ) ^ (m + 2) := by
    field_simp; ring
  push_cast
  linear_combination (-(((m : ℂ) + 2) * (s : ℂ) ^ 2 * (c : ℂ) ^ m * (c : ℂ) ^ (m + 2))) * hσ
    + ((m : ℂ) + 2) * hq

/-! ## The sine grid at rank two -/

/-- The sine-grid radius `r_j = sin(jπ/n) / sin((j+c)π/n)` with `c = n/k` (chapter 1, line 69). -/
noncomputable def gridRadius (n k j : ℕ) : ℝ :=
  Real.sin (j * π / n) / Real.sin ((j + (n : ℝ) / k) * π / n)

/-- The grid node `x_j = r_j^k`. -/
noncomputable def gridPoint (n k j : ℕ) : ℝ := gridRadius n k j ^ k

/-- The degree `D = n - ⌈c⌉`, `c = n/k` (chapter 1, line 42); grid indices are `1 ≤ j ≤ D-1`. -/
noncomputable def gridD (n k : ℕ) : ℕ := n - ⌈(n : ℝ) / k⌉₊

/-- For `k = 2` (`c = n/2`) the sine-grid radius is `tan(jπ/n)`. -/
theorem gridRadius_two (n j : ℕ) (hn : n ≠ 0) : gridRadius n 2 j = Real.tan (j * π / n) := by
  unfold gridRadius
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : ((j : ℝ) + (n : ℝ) / ((2 : ℕ) : ℝ)) * π / n = j * π / n + π / 2 := by
    push_cast; field_simp
  rw [e, Real.sin_add_pi_div_two, Real.tan_eq_sin_div_cos]

/-- For `k = 2`, `D = n - ⌈n/2⌉ = ⌊n/2⌋`. -/
theorem gridD_two (n : ℕ) : gridD n 2 = n / 2 := by
  unfold gridD
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · have : ((2 * a : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((a : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
    omega
  · have : ⌈((2 * a + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = a + 1 := by
      rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
      push_cast
      constructor <;> linarith
    rw [this]
    omega

/-- A rank-two grid index `1 ≤ j ≤ D-1` satisfies `2j + 2 ≤ n` (so `n ≥ 4` and `0 < jπ/n < π/2`). -/
theorem two_mul_add_two_le_of_grid {n j : ℕ} (hj1 : 1 ≤ j) (hjD : j ≤ gridD n 2 - 1) :
    2 * j + 2 ≤ n := by
  unfold gridD at hjD
  have hceil : (n : ℝ) / ((2 : ℕ) : ℝ) ≤ ⌈(n : ℝ) / ((2 : ℕ) : ℝ)⌉₊ := Nat.le_ceil _
  generalize ⌈(n : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = m at *
  have h1 : j + 1 + m ≤ n := by omega
  have h2 : ((j : ℝ) + 1 + m) ≤ n := by exact_mod_cast h1
  push_cast at hceil
  have h3 : ((2 * j + 2 : ℕ) : ℝ) ≤ n := by push_cast; linarith
  exact_mod_cast h3

/-- At a rank-two grid index, `θ = jπ/n` lies in `(0, π/2)`. -/
theorem grid_theta_mem {n j : ℕ} (hj1 : 1 ≤ j) (hjD : j ≤ gridD n 2 - 1) :
    0 < (j : ℝ) * π / n ∧ (j : ℝ) * π / n < π / 2 := by
  have h := two_mul_add_two_le_of_grid hj1 hjD
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hnpos two_pos]
  have : (2 * j + 2 : ℝ) ≤ n := by exact_mod_cast h
  nlinarith [Real.pi_pos]

/-- (4) on the grid: for `1 ≤ j ≤ D-1` (which forces `n ≥ 4`), `r_j = tan θ` and
`F2(x_j) = (-1)^j cos(θ)^n (1 + (-1)^j n sin(θ)^2 cos(θ)^(n-2))`, `θ = jπ/n`. -/
theorem F2_closed_form_grid (n j : ℕ) (hj1 : 1 ≤ j) (hjD : j ≤ gridD n 2 - 1) :
    gridRadius n 2 j = Real.tan (j * π / n) ∧
    F2 n (gridPoint n 2 j) =
      (((-1 : ℝ) ^ j * Real.cos (j * π / n) ^ n *
        (1 + (-1) ^ j * n * Real.sin (j * π / n) ^ 2 * Real.cos (j * π / n) ^ (n - 2)) : ℝ) : ℂ) := by
  have h := two_mul_add_two_le_of_grid hj1 hjD
  have hr := gridRadius_two n j (by omega)
  refine ⟨hr, ?_⟩
  unfold gridPoint
  rw [hr]
  exact F2_closed_form n j (by omega) (by omega)

/-! ## (5) The sign condition (G) at rank two -/

open ComplexOrder in
/-- (5) For `n ≥ 5` and `2j < n`: `(-1)^j F2(tan(jπ/n)^2)` is a positive real number
(`0 < z` in `ComplexOrder` means `z.im = 0` and `0 < z.re`). -/
theorem F2_sign (n j : ℕ) (hn : 5 ≤ n) (hj : 2 * j < n) :
    0 < (-1 : ℂ) ^ j * F2 n (Real.tan (j * π / n) ^ 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 ≤ (j : ℝ) * π / n := by positivity
  have hθ1 : (j : ℝ) * π / n < π / 2 := by
    rw [div_lt_div_iff₀ hnpos two_pos]
    have : (2 * j : ℝ) < n := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (j * π / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hsc : Real.sin (j * π / n) ^ 2 + Real.cos (j * π / n) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [F2_closed_form n j (by omega) hj]
  have hb := (rank_two_bound n hn (y := Real.sin (j * π / n) ^ 2) (sq_nonneg _)
    (by nlinarith [sq_nonneg (Real.cos (j * π / n))]))
  have h1y : 1 - Real.sin (j * π / n) ^ 2 = Real.cos (j * π / n) ^ 2 := by linarith
  rw [h1y, sq_rpow_half hc.le n (by omega)] at hb
  generalize Real.cos (j * π / n) = c at *
  generalize Real.sin (j * π / n) = s at *
  have hX0 : 0 ≤ (n : ℝ) * s ^ 2 * c ^ (n - 2) := by positivity
  have hX1 : (n : ℝ) * s ^ 2 * c ^ (n - 2) < 1 := lt_of_le_of_lt hb.1 hb.2
  have hcn : 0 < c ^ n := pow_pos hc n
  have hreal : 0 < (-1 : ℝ) ^ j * ((-1) ^ j * c ^ n * (1 + (-1) ^ j * n * s ^ 2 * c ^ (n - 2))) := by
    rcases neg_one_pow_eq_or ℝ j with h | h
    · rw [h]; nlinarith
    · rw [h]; nlinarith
  have e : (-1 : ℂ) ^ j * (((-1 : ℝ) ^ j * c ^ n * (1 + (-1) ^ j * n * s ^ 2 * c ^ (n - 2)) : ℝ) : ℂ)
      = (((-1 : ℝ) ^ j * ((-1) ^ j * c ^ n * (1 + (-1) ^ j * n * s ^ 2 * c ^ (n - 2))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  exact Complex.zero_lt_real.2 hreal

open ComplexOrder in
/-- (5) Condition (G) at rank two: for `n ≥ 5` and every grid index `1 ≤ j ≤ D-1`,
`(-1)^j F2(x_j) > 0` (a positive real number). -/
theorem rank_two_grid_sign (n j : ℕ) (hn : 5 ≤ n) (hj1 : 1 ≤ j) (hjD : j ≤ gridD n 2 - 1) :
    0 < (-1 : ℂ) ^ j * F2 n (gridPoint n 2 j) := by
  have h := two_mul_add_two_le_of_grid hj1 hjD
  unfold gridPoint
  rw [gridRadius_two n j (by omega)]
  exact F2_sign n j hn (by omega)

open ComplexOrder in
/-- (5), spelled out without the complex order: real part positive, imaginary part zero. -/
theorem rank_two_grid_sign_re_im (n j : ℕ) (hn : 5 ≤ n) (hj1 : 1 ≤ j) (hjD : j ≤ gridD n 2 - 1) :
    0 < ((-1 : ℂ) ^ j * F2 n (gridPoint n 2 j)).re ∧
    ((-1 : ℂ) ^ j * F2 n (gridPoint n 2 j)).im = 0 := by
  have h := Complex.pos_iff.1 (rank_two_grid_sign n j hn hj1 hjD)
  exact ⟨h.1, h.2.symm⟩

/-! ## The exception `(n, k) = (4, 2)` -/

theorem gridD_four : gridD 4 2 = 2 := by
  unfold gridD
  norm_num

theorem gridPoint_four_one : gridPoint 4 2 1 = 1 := by
  unfold gridPoint
  rw [gridRadius_two 4 1 (by norm_num)]
  norm_num [Real.tan_pi_div_four]

open Complex in
theorem F2_four_one : F2 4 1 = 0 := by
  unfold F2
  have h1 : (1 - I) ^ 4 = (-4 : ℂ) := by linear_combination (I ^ 2 - 4 * I + 5) * I_sq
  have h2 : (1 + I) ^ 4 = (-4 : ℂ) := by linear_combination (I ^ 2 + 4 * I + 5) * I_sq
  simp only [Real.sqrt_one, Complex.ofReal_one, mul_one, zpow_neg, zpow_natCast]
  rw [h1, h2]
  norm_num

/-- (5) At `n = 4` the only grid index is `j = 1` (`D - 1 = 1`), and there `F2(x_1) = F2(1) = 0`. -/
theorem rank_two_exception : gridD 4 2 - 1 = 1 ∧ F2 4 (gridPoint 4 2 1) = 0 := by
  rw [gridD_four, gridPoint_four_one, F2_four_one]
  exact ⟨rfl, rfl⟩

/-! ## (6) The exceptional numerator `(1+x)^2` -/

/-- The lattice count of `Δ_{2,4}` at dilation `t`, by inclusion-exclusion (chapter 1, line 45):
`E(t) = binom(2t+3,3) - 4 binom(t+2,3)`. -/
def E4 (t : ℕ) : ℤ := ((2 * t + 3).choose 3 : ℤ) - 4 * ((t + 2).choose 3 : ℤ)

/-- (6) `E(0) = 1`, `E(1) = 6`, `E(2) = 19`. -/
theorem E4_values : E4 0 = 1 ∧ E4 1 = 6 ∧ E4 2 = 19 := by decide

/-- `binom(N,3) = N(N-1)(N-2)/6` in `ℚ`, for every natural `N`. -/
theorem cast_choose_three (N : ℕ) : (N.choose 3 : ℚ) = N * (N - 1) * (N - 2) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

/-- (6) For every `t`, `E(t) = binom(t+3,3) + 2 binom(t+2,3) + binom(t+1,3)`, the coefficient of
`x^t` in `(1+x)^2/(1-x)^4`. -/
theorem E4_eq (t : ℕ) :
    E4 t = ((t + 3).choose 3 : ℤ) + 2 * ((t + 2).choose 3 : ℤ) + ((t + 1).choose 3 : ℤ) := by
  have h : ((E4 t : ℤ) : ℚ) =
      ((((t + 3).choose 3 : ℤ) + 2 * ((t + 2).choose 3 : ℤ) + ((t + 1).choose 3 : ℤ) : ℤ) : ℚ) := by
    unfold E4
    push_cast
    simp only [cast_choose_three]
    push_cast; ring
  exact_mod_cast h

/-- (6) As formal power series over `ℤ`: `(∑_t E(t) x^t) (1-x)^4 = (1+x)^2`, so `H = 1 + 2x + x^2`
at `(n, k) = (4, 2)`. -/
theorem E4_series :
    (PowerSeries.mk fun t => E4 t) * (1 - PowerSeries.X) ^ 4 = (1 + PowerSeries.X) ^ 2 := by
  set f : ℕ → ℤ := fun t => ((3 + t).choose 3 : ℤ) with hf
  have hmk : (PowerSeries.mk fun t => E4 t) = (1 + PowerSeries.X) ^ 2 * PowerSeries.mk f := by
    have hexp : ((1 + PowerSeries.X) ^ 2 : PowerSeries ℤ) * PowerSeries.mk f
        = PowerSeries.mk f + PowerSeries.X * PowerSeries.mk f + PowerSeries.X * PowerSeries.mk f
          + PowerSeries.X * (PowerSeries.X * PowerSeries.mk f) := by ring
    rw [hexp]
    ext t
    rcases t with _ | _ | t
    · simp [hf, E4]
    · simp [hf, E4, PowerSeries.coeff_succ_X_mul]
      decide
    · simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hf, E4_eq]
      rw [show 3 + (t + 1 + 1) = t + 2 + 3 by ring, show 3 + (t + 1) = t + 2 + 2 by ring,
        show 3 + t = t + 2 + 1 by ring]
      ring
  rw [hmk, mul_assoc]
  have := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℤ) (d := 3)
  rw [show (3 + 1 : ℕ) = 4 by rfl] at this
  rw [hf, this, mul_one]


/-! ## Non-vacuity: each main theorem at concrete numbers -/

example : (1 / 3 : ℝ) * (1 - 1 / 3) ^ (2 : ℝ) ≤ (1 / (2 + 1)) * (2 / (2 + 1)) ^ (2 : ℝ) :=
  mul_one_sub_rpow_le (by norm_num) (by norm_num) (by norm_num)

example : 2 * (1 - 2 / ((5 : ℕ) : ℝ)) ^ ((((5 : ℕ) : ℝ) - 2) / 2) < 1 :=
  two_mul_rpow_lt_one 5 le_rfl

example : ((6 : ℕ) : ℝ) * (1 / 3) * (1 - 1 / 3) ^ ((((6 : ℕ) : ℝ) - 2) / 2) < 1 :=
  lt_of_le_of_lt (rank_two_bound 6 (by norm_num) (by norm_num) (by norm_num)).1
    (rank_two_bound 6 (by norm_num) (y := 1 / 3) (by norm_num) (by norm_num)).2

example : (F2 7 3).im = 0 := F2_im 7 3

example : F2 6 (Real.tan ((2 : ℕ) * π / (6 : ℕ)) ^ 2) =
    (((-1 : ℝ) ^ 2 * Real.cos ((2 : ℕ) * π / (6 : ℕ)) ^ 6 *
      (1 + (-1) ^ 2 * (6 : ℕ) * Real.sin ((2 : ℕ) * π / (6 : ℕ)) ^ 2 *
        Real.cos ((2 : ℕ) * π / (6 : ℕ)) ^ (6 - 2)) : ℝ) : ℂ) :=
  F2_closed_form 6 2 (by norm_num) (by norm_num)

example : gridRadius 7 2 2 = Real.tan ((2 : ℕ) * π / (7 : ℕ)) :=
  (F2_closed_form_grid 7 2 (by norm_num) (by rw [gridD_two])).1

example : gridD 4 2 - 1 = 1 ∧ F2 4 (gridPoint 4 2 1) = 0 := rank_two_exception

open ComplexOrder in
example : 0 < (-1 : ℂ) ^ 3 * F2 8 (gridPoint 8 2 3) :=
  rank_two_grid_sign 8 3 (by norm_num) (by norm_num) (by rw [gridD_two])

example : 0 < ((-1 : ℂ) ^ 2 * F2 7 (gridPoint 7 2 2)).re :=
  (rank_two_grid_sign_re_im 7 2 (by norm_num) (by norm_num) (by rw [gridD_two])).1

example : E4 5 = ((5 + 3).choose 3 : ℤ) + 2 * ((5 + 2).choose 3 : ℤ) + ((5 + 1).choose 3 : ℤ) :=
  E4_eq 5

#print axioms mul_one_sub_rpow_le
#print axioms two_mul_rpow_lt_one
#print axioms two_mul_rpow_four
#print axioms rank_two_bound
#print axioms F2_im
#print axioms sq_eq_neg_iff
#print axioms gridRadius_two
#print axioms gridD_two
#print axioms F2_closed_form
#print axioms F2_closed_form_grid
#print axioms F2_sign
#print axioms rank_two_grid_sign
#print axioms rank_two_grid_sign_re_im
#print axioms rank_two_exception
#print axioms E4_values
#print axioms E4_eq
#print axioms E4_series

end Hypersimplex
