import Mathlib

/-!
# The Todd polynomial identity

This file formalizes PROOF-6.md, lines 148
to 151: the coefficients of the Todd polynomial `T`, the Taylor polynomial at `0` of
`exp(n J(w)) = e^{-k w} w^n / (1 - e^{-w})^n`, are `T_p = (d_P - p)! [X^(d_P - p)] F / d_P!` with
`d_P = n - 1` and `F(X) = ∏_{i=1}^{n-1} (X + i - k)`.

What is proved, in plain words.

1. Formal power series over `ℚ`. `ex c` is `e^{c w}` (the rescaled exponential series).
   `U = (1 - e^{-w})/w` has coefficients `(-1)^m/(m+1)!`, constant coefficient `1`, and
   `w U = 1 - e^{-w}` (`X_mul_U`). `A = U⁻¹` is `w/(1 - e^{-w})`: `A (1 - e^{-w}) = w`
   (`A_mul_one_sub`). The differential identity `A² e^{-w} = A - w A'` (`A_sq_mul_ex`).
2. `L_n(x) = [w^(n-1)] (e^{x w} A^n)` for rational `x` (`L`). It is the value at `x` of a
   polynomial of degree at most `n - 1` (`L_isPoly`). `L_1 = 1` (`L_one`); for `n ≥ 2`,
   `L_n(x) - L_n(x-1) = L_(n-1)(x)` (`L_sub`) and `L_n(-1) = 0` (`L_neg_one`); hence
   `L_n(x) = ∏_{m=1}^{n-1} (x + m)/(n-1)! = C(x + n - 1, n - 1)` (`L_eq_prod`, and `Lpoly_eq` as an
   identity of polynomials).
3. The Todd identity. For `n ≥ 1`, every integer `k` and `p ≤ n - 1`,
   `[w^p] (e^{-k w} A^n) = (n-1-p)! [X^(n-1-p)] F / (n-1)!` (`todd_int`; `todd` for natural `k`
   with `F k n = ∏_{i=1}^{n-1} (X + i - k)`). The formal residue behind it:
   `[w^(n-1)] (e^{(x-k) w} A^n) = F(x)/(n-1)!` (`residue_eq_F`). Also `T_0 = 1` (`Tcoef_zero`) and,
   for `1 ≤ k ≤ n - 1`, `T_(n-1) = 0` (`Tcoef_top`), so `T` is also the Taylor polynomial through
   degree `n - 1`.
4. The analytic link. `g(w) = e^{-k w} w^n / (1 - e^{-w})^n` with `g(0) = 1` (`gC`) is analytic on
   the disk `|w| < 2π` (`analyticOnNhd_gC`). Its Taylor coefficients at `0` are the coefficients of
   (3), for every `p`: `g^{(p)}(0)/p! = [w^p](e^{-k w} A^n)` (`iteratedDeriv_gC`), its power series at
   `0` is this one (`hasFPowerSeriesAt_gC`), and the series converges to `g` on the whole disk
   (`hasFPowerSeriesOnBall_gC`, `hasSum_gC`). For real `v ≠ 0`,
   `g(v) = e^{(n/2 - k) v} (v/(2 sinh(v/2)))^n` (`gC_real`), and `g(v)` is a positive real for every
   real `v` (`gC_real_pos`). On the disk `g = exp(n J)` with
   `J(v) = (1/2 - k/n) v + log(v/(2 sinh(v/2)))`, written as in `PoleSum.Jfun` (`exp_nJ_eq_gC`).

Downstream use: `ContourIdentity.contour_identity` takes an arbitrary coefficient sequence
`T : ℕ → ℂ`; the Todd polynomial is `T p = (Tcoef k n p : ℂ)`, and `todd` gives its closed form.
-/

namespace Hypersimplex.Todd

open Finset
open scoped Nat

noncomputable section

/-! ## (1) The series `U`, `A = U⁻¹` and the differential identity -/

/-- `e^{c w}` as a power series over `ℚ`: the exponential series rescaled by `c`. -/
def ex (c : ℚ) : PowerSeries ℚ := PowerSeries.rescale c (PowerSeries.exp ℚ)

theorem coeff_ex (c : ℚ) (m : ℕ) : PowerSeries.coeff m (ex c) = c ^ m / (m ! : ℚ) := by
  simp [ex, PowerSeries.coeff_rescale, div_eq_mul_inv]

theorem constantCoeff_ex (c : ℚ) : PowerSeries.constantCoeff (ex c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ex]; simp

/-- `e^{a w} e^{b w} = e^{(a+b) w}`. -/
theorem ex_mul_ex (a b : ℚ) : ex a * ex b = ex (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

/-- `(e^{c w})' = c e^{c w}`. -/
theorem derivative_ex (c : ℚ) :
    PowerSeries.derivative ℚ (ex c) = PowerSeries.C c * ex c := by
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_ex, coeff_ex,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `U = (1 - e^{-w})/w`, defined by its coefficients `(-1)^m/(m+1)!`. -/
def U : PowerSeries ℚ := PowerSeries.mk fun m => (-1 : ℚ) ^ m / ((m + 1)! : ℚ)

theorem coeff_U (m : ℕ) : PowerSeries.coeff m U = (-1 : ℚ) ^ m / ((m + 1)! : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- **(1)** `U` has constant coefficient `1`. -/
theorem constantCoeff_U : PowerSeries.constantCoeff U = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_U]; simp

/-- **(1)** `w U = 1 - e^{-w}`. -/
theorem X_mul_U : PowerSeries.X * U = 1 - ex (-1) := by
  ext m
  rcases m with _ | m
  · simp [constantCoeff_ex]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_U, map_sub, coeff_ex, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, if_false, pow_succ]
    ring

/-- `A = U⁻¹`, the series of `w/(1 - e^{-w})`. -/
def A : PowerSeries ℚ := U⁻¹

theorem U_mul_A : U * A = 1 :=
  PowerSeries.mul_inv_cancel U (by rw [constantCoeff_U]; exact one_ne_zero)

theorem constantCoeff_A : PowerSeries.constantCoeff A = 1 := by
  rw [A, PowerSeries.constantCoeff_inv, constantCoeff_U, inv_one]

/-- **(1)** `A (1 - e^{-w}) = w`, i.e. `A = w/(1 - e^{-w})` formally. -/
theorem A_mul_one_sub : A * (1 - ex (-1)) = PowerSeries.X := by
  rw [← X_mul_U, mul_comm PowerSeries.X U, ← mul_assoc, mul_comm A U, U_mul_A, one_mul]

/-- **(1)** The differential identity `A² e^{-w} = A - w A'`: differentiate
`A (1 - e^{-w}) = w` and multiply by `A`. -/
theorem A_sq_mul_ex : A ^ 2 * ex (-1) = A - PowerSeries.X * PowerSeries.derivative ℚ A := by
  have h := congrArg (PowerSeries.derivative ℚ) A_mul_one_sub
  rw [Derivation.leibniz, map_sub, derivative_ex, PowerSeries.derivative_X,
    Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have h2 := A_mul_one_sub
  have hC : (PowerSeries.C (-1 : ℚ)) = -1 := by simp
  rw [hC] at h
  linear_combination A * h - (PowerSeries.derivative ℚ A) * h2

/-- A check of `A`: its coefficient of `w` is `1/2` (`w/(1 - e^{-w}) = 1 + w/2 + …`). -/
theorem coeff_A_one : PowerSeries.coeff 1 A = 1 / 2 := by
  have h := congrArg (PowerSeries.coeff 1) U_mul_A
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    PowerSeries.coeff_one, one_ne_zero, if_false, coeff_U,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_A] at h
  norm_num at h
  linarith

/-- (1) instantiated at the coefficient of `w`: both sides of `A² e^{-w} = A - w A'` give `0`. -/
example : PowerSeries.coeff 1 (A ^ 2 * ex (-1)) = 0 := by
  rw [A_sq_mul_ex, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    coeff_A_one]
  norm_num

/-! ## (2) `L_n(x) = [w^(n-1)] (e^{x w} A^n) = C(x + n - 1, n - 1)` -/

/-- `L_n(x) = [w^(n-1)] (e^{x w} A^n)`, for rational `x`. -/
def L (n : ℕ) (x : ℚ) : ℚ := PowerSeries.coeff (n - 1) (ex x * A ^ n)

/-- The polynomial in `x` whose value at `x` is `[w^m] (e^{x w} Y)`. -/
def Lp (m : ℕ) (Y : PowerSeries ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (m + 1),
    Polynomial.C (PowerSeries.coeff (m - i) Y / (i ! : ℚ)) * Polynomial.X ^ i

/-- `[w^m] (e^{x w} Y) = Σ_{i ≤ m} x^i/i! [w^(m-i)] Y` is a polynomial in `x`. -/
theorem coeff_ex_mul (x : ℚ) (Y : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (ex x * Y) = (Lp m Y).eval x := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Lp,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_ex, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem Lp_natDegree_le (m : ℕ) (Y : PowerSeries ℚ) : (Lp m Y).natDegree ≤ m := by
  unfold Lp
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [mem_range] at hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_Lp (m : ℕ) (Y : PowerSeries ℚ) {j : ℕ} (hj : j ≤ m) :
    (Lp m Y).coeff j = PowerSeries.coeff (m - j) Y / (j ! : ℚ) := by
  unfold Lp
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  rw [if_pos (by rw [mem_range]; omega)]

theorem L_eq_eval (n : ℕ) (x : ℚ) : L n x = (Lp (n - 1) (A ^ n)).eval x :=
  coeff_ex_mul x _ _

/-- **(2)** `L_n` is a polynomial in `x` of degree at most `n - 1`. -/
theorem L_isPoly (n : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n - 1 ∧ ∀ x : ℚ, L n x = P.eval x :=
  ⟨Lp (n - 1) (A ^ n), Lp_natDegree_le _ _, L_eq_eval n⟩

/-- **(2a)** `L_1(x) = 1`. -/
theorem L_one (x : ℚ) : L 1 x = 1 := by
  simp [L, constantCoeff_ex, constantCoeff_A]

/-- **(2b)** The difference equation `L_n(x) - L_n(x-1) = L_(n-1)(x)` for `n ≥ 2`, from
`e^{x w} - e^{(x-1) w} = e^{x w} (1 - e^{-w})` and `A^n (1 - e^{-w}) = w A^(n-1)`. -/
theorem L_sub {n : ℕ} (hn : 2 ≤ n) (x : ℚ) : L n x - L n (x - 1) = L (n - 1) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : ex x * A ^ (m + 2) - ex (x - 1) * A ^ (m + 2) =
      PowerSeries.X * (ex x * A ^ (m + 1)) := by
    have h1 : ex (x - 1) = ex x * ex (-1) := by rw [ex_mul_ex, sub_eq_add_neg]
    rw [h1, ← A_mul_one_sub]
    ring
  show PowerSeries.coeff (m + 1) (ex x * A ^ (m + 2)) -
      PowerSeries.coeff (m + 1) (ex (x - 1) * A ^ (m + 2)) =
      PowerSeries.coeff m (ex x * A ^ (m + 1))
  rw [← map_sub, key, PowerSeries.coeff_succ_X_mul]

/-- **(2c)** `L_n(-1) = 0` for `n ≥ 2`, from `A^n e^{-w} = A^(n-1) - w (A^(n-1))'/(n-1)`. -/
theorem L_neg_one {n : ℕ} (hn : 2 ≤ n) : L n (-1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have key : ex (-1) * A ^ (m + 2) =
      A ^ (m + 1) - PowerSeries.X * (A ^ m * PowerSeries.derivative ℚ A) := by
    calc ex (-1) * A ^ (m + 2) = A ^ m * (A ^ 2 * ex (-1)) := by ring
    _ = _ := by rw [A_sq_mul_ex]; ring
  have hc : PowerSeries.coeff m (A ^ m * PowerSeries.derivative ℚ A) =
      PowerSeries.coeff (m + 1) (A ^ (m + 1)) := by
    have h1 := congrArg (PowerSeries.coeff m) (PowerSeries.derivative_pow A (m + 1))
    rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul] at h1
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm
    push_cast at h1
    linear_combination -h1
  show PowerSeries.coeff (m + 1) _ = 0
  rw [key, map_sub, PowerSeries.coeff_succ_X_mul, hc, sub_self]

/-- The right side of (2d), `∏_{i<m} (x + i + 1) / m!`, indexed by `m = n - 1`. -/
def Bv (m : ℕ) (x : ℚ) : ℚ := (∏ i ∈ range m, (x + ((i : ℚ) + 1))) / (m ! : ℚ)

theorem Bv_sub (m : ℕ) (x : ℚ) : Bv (m + 1) x - Bv (m + 1) (x - 1) = Bv m x := by
  simp only [Bv]
  rw [prod_range_succ, prod_range_succ' (fun i : ℕ => x - 1 + ((i : ℚ) + 1))]
  have h : ∏ i ∈ range m, (x - 1 + (((i + 1 : ℕ) : ℚ) + 1)) =
      ∏ i ∈ range m, (x + ((i : ℚ) + 1)) :=
    prod_congr rfl fun i _ => by push_cast; ring
  rw [h, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem Bv_neg_one (m : ℕ) : Bv (m + 1) (-1) = 0 := by
  simp [Bv, prod_range_succ']

/-- (2d) by induction on `n = m + 1`: the difference `L_n - B_n` is a polynomial with
`P(x) = P(x-1)` for all `x` and `P(-1) = 0`, so it vanishes at every `t - 1`, `t ∈ ℕ`,
infinitely many points, and is zero. -/
theorem L_succ_eq_Bv (m : ℕ) : ∀ x : ℚ, L (m + 1) x = Bv m x := by
  induction m with
  | zero => intro x; rw [L_one]; simp [Bv]
  | succ m ih =>
    set P : Polynomial ℚ := Lp (m + 1) (A ^ (m + 1 + 1)) -
      Polynomial.C (1 / ((m + 1)! : ℚ)) *
        ∏ i ∈ range (m + 1), (Polynomial.X + Polynomial.C ((i : ℚ) + 1)) with hPdef
    have hP : ∀ x, P.eval x = L (m + 1 + 1) x - Bv (m + 1) x := by
      intro x
      rw [hPdef, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod, L_eq_eval]
      simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Bv]
      rw [Nat.add_sub_cancel]
      ring
    have hstep : ∀ x, P.eval x = P.eval (x - 1) := by
      intro x
      rw [hP, hP]
      have h1 := L_sub (n := m + 1 + 1) (by omega) x
      have h2 := Bv_sub m x
      rw [Nat.add_sub_cancel, ih] at h1
      linarith
    have hroot : ∀ t : ℕ, P.eval ((t : ℚ) - 1) = 0 := by
      intro t
      induction t with
      | zero =>
        rw [hP]
        simp only [Nat.cast_zero, zero_sub]
        rw [L_neg_one (by omega), Bv_neg_one, sub_zero]
      | succ t iht =>
        rw [hstep]
        push_cast
        rw [show (t : ℚ) + 1 - 1 - 1 = (t : ℚ) - 1 by ring]
        exact iht
    have hP0 : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.Infinite.mono (s := Set.range (fun t : ℕ => (t : ℚ) - 1))
      · rintro _ ⟨t, rfl⟩
        exact hroot t
      · exact Set.infinite_range_of_injective (fun a b h => by simpa using h)
    intro x
    have := hP x
    rw [hP0, Polynomial.eval_zero] at this
    linarith

theorem prod_Icc_eq_prod_range (f : ℕ → ℚ) (m : ℕ) :
    ∏ i ∈ Icc 1 m, f i = ∏ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- **(2d)** `L_n(x) = C(x + n - 1, n - 1) = ∏_{m=1}^{n-1} (x + m) / (n-1)!` for every rational
`x` and every `n ≥ 1`. -/
theorem L_eq_prod {n : ℕ} (hn : 1 ≤ n) (x : ℚ) :
    L n x = (∏ m ∈ Icc 1 (n - 1), (x + m)) / ((n - 1)! : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [L_succ_eq_Bv, Nat.add_sub_cancel, Bv, prod_Icc_eq_prod_range]
  push_cast
  rfl

/-- **(2d)** as an identity of polynomials in `x`: the polynomial `L_n` equals
`∏_{m=1}^{n-1} (X + m) / (n-1)!`. -/
theorem Lpoly_eq {n : ℕ} (hn : 1 ≤ n) :
    Lp (n - 1) (A ^ n) = Polynomial.C (1 / ((n - 1)! : ℚ)) *
      ∏ m ∈ Icc 1 (n - 1), (Polynomial.X + (m : Polynomial ℚ)) := by
  apply Polynomial.funext
  intro x
  rw [← L_eq_eval, L_eq_prod hn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  ring

/-- (2a) at `x = 5`. -/
example : L 1 5 = 1 := L_one 5

/-- (2b) at `n = 3`, `x = 2`. -/
example : L 3 2 - L 3 1 = L 2 2 := by
  have h := L_sub (n := 3) (by norm_num) 2
  norm_num at h
  exact h

/-- (2c) at `n = 2`. -/
example : L 2 (-1) = 0 := L_neg_one (by norm_num)

/-- (2d) at `n = 3`, `x = 1/2`: `L_3(1/2) = (3/2)(5/2)/2! = 15/8`. -/
example : L 3 (1 / 2) = 15 / 8 := by
  rw [L_eq_prod (by norm_num)]
  rw [show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) from rfl]
  norm_num [Nat.factorial]

/-- (2d) at `n = 3`, `x = 2`: `L_3(2) = C(4, 2) = 6`. -/
example : L 3 2 = (Nat.choose 4 2 : ℚ) := by
  rw [L_eq_prod (by norm_num)]
  rw [show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) from rfl]
  norm_num [Nat.factorial, Nat.choose]

/-! ## (3) The Todd identity -/

/-- `F(X) = ∏_{i=1}^{n-1} (X + i - k)` over `ℚ`, for a natural `k` (the project's `k`). -/
def F (k n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Icc 1 (n - 1), (Polynomial.X + (i : Polynomial ℚ) - (k : Polynomial ℚ))

/-- `F(X) = ∏_{i=1}^{n-1} (X + i - k)` over `ℚ`, for an integer `k`. -/
def Fz (k : ℤ) (n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Icc 1 (n - 1), (Polynomial.X + (i : Polynomial ℚ) - (k : Polynomial ℚ))

theorem F_eq_Fz (k n : ℕ) : F k n = Fz k n := by
  simp only [F, Fz, Int.cast_natCast]

theorem Fz_eval (k : ℤ) (n : ℕ) (x : ℚ) :
    (Fz k n).eval x = ∏ i ∈ Icc 1 (n - 1), (x + i - k) := by
  simp [Fz, Polynomial.eval_prod]

/-- The coefficient `T_p = [w^p] (e^{-k w} A^n)` of the Taylor series of
`exp(n J(w)) = e^{-k w} (w/(1 - e^{-w}))^n` at `0`. -/
def Tcoef (k : ℤ) (n p : ℕ) : ℚ := PowerSeries.coeff p (ex (-(k : ℚ)) * A ^ n)

/-- **(3)** The formal residue: `[w^(n-1)] (e^{(x-k) w} A^n) = F(x)/(n-1)!`. This is the
coefficient of `w^{-1}` in `e^{(x-k) w}/(1 - e^{-w})^n`, i.e. the residue of line 149. -/
theorem residue_eq_F {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (x : ℚ) :
    PowerSeries.coeff (n - 1) (ex (x - k) * A ^ n) = (Fz k n).eval x / ((n - 1)! : ℚ) := by
  rw [show PowerSeries.coeff (n - 1) (ex (x - k) * A ^ n) = L n (x - k) from rfl,
    L_eq_prod hn, Fz_eval]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- **(3) The Todd identity**, for an integer `k`: for `n ≥ 1` and `p ≤ n - 1`,
`[w^p] (e^{-k w} A^n) = (n-1-p)! [X^(n-1-p)] F / (n-1)!`. -/
theorem todd_int {n : ℕ} (hn : 1 ≤ n) (k : ℤ) {p : ℕ} (hp : p ≤ n - 1) :
    PowerSeries.coeff p (ex (-(k : ℚ)) * A ^ n) =
      ((n - 1 - p)! : ℚ) * (Fz k n).coeff (n - 1 - p) / ((n - 1)! : ℚ) := by
  set Y := ex (-(k : ℚ)) * A ^ n with hY
  have hfun : Lp (n - 1) Y = Polynomial.C (1 / ((n - 1)! : ℚ)) * Fz k n := by
    apply Polynomial.funext
    intro x
    rw [← coeff_ex_mul, hY, ← mul_assoc, ex_mul_ex, ← sub_eq_add_neg, residue_eq_F hn,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hc := congrArg (fun P => Polynomial.coeff P (n - 1 - p)) hfun
  rw [coeff_Lp _ _ (by omega), Polynomial.coeff_C_mul, show n - 1 - (n - 1 - p) = p by omega] at hc
  have hf : ((n - 1 - p)! : ℚ) ≠ 0 := by positivity
  field_simp at hc ⊢
  linear_combination hc

/-- **(3) The Todd identity** for a natural `k`, with `F k n = ∏_{i=1}^{n-1} (X + i - k)`:
`T_p = (d_P - p)! [X^(d_P - p)] F / d_P!` with `d_P = n - 1` (PROOF-6 line 151). -/
theorem todd {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℕ} (hp : p ≤ n - 1) :
    Tcoef k n p = ((n - 1 - p)! : ℚ) * (F k n).coeff (n - 1 - p) / ((n - 1)! : ℚ) := by
  rw [Tcoef, F_eq_Fz]
  exact todd_int hn k hp

/-- `T_0 = 1`: the value of `exp(n J)` at `0`. -/
theorem Tcoef_zero (k : ℤ) (n : ℕ) : Tcoef k n 0 = 1 := by
  rw [Tcoef, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_ex,
    constantCoeff_A, one_pow, one_mul]

/-- `T_(n-1) = 0` for `1 ≤ k ≤ n - 1`: the factor `i = k` of `F` is `X`, so `[X^0] F = 0`. -/
theorem Tcoef_top {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : Tcoef k n (n - 1) = 0 := by
  rw [todd (by omega) k le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, F_eq_Fz,
    Fz_eval]
  have h0 : ∏ i ∈ Icc 1 (n - 1), ((0 : ℚ) + i - ((k : ℤ) : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := k) (by rw [Finset.mem_Icc]; omega) (by push_cast; ring)
  rw [h0, mul_zero, zero_div]

theorem F_one_three : F 1 3 = Polynomial.X ^ 2 + Polynomial.X := by
  rw [F, show Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) from rfl,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

/-- (3) at `n = 3`, `k = 1`, `p = 1`: `[w] (e^{-w} (w/(1-e^{-w}))^3) = 1! · [X] (X² + X) / 2! = 1/2`. -/
theorem Tcoef_one_three : Tcoef 1 3 1 = 1 / 2 := by
  have h := todd (n := 3) (by norm_num) 1 (p := 1) (by norm_num)
  rw [Nat.cast_one] at h
  rw [h, F_one_three]
  norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.factorial]

/-- (3), integer form, at `n = 3`, `k = -1`, `p = 0`. -/
example : PowerSeries.coeff 0 (ex (-((-1 : ℤ) : ℚ)) * A ^ 3) =
    ((3 - 1 - 0)! : ℚ) * (Fz (-1) 3).coeff (3 - 1 - 0) / ((3 - 1)! : ℚ) :=
  todd_int (by norm_num) (-1) (by norm_num)

/-- `T_(n-1) = 0` at `(k, n) = (2, 5)`. -/
example : Tcoef 2 5 4 = 0 := Tcoef_top (n := 5) (k := 2) (by norm_num) (by norm_num)

/-! ## (4) The analytic link: `g(w) = e^{-k w} w^n/(1 - e^{-w})^n` on the disk `|w| < 2π` -/

open Complex in
/-- `u(w) = (1 - e^{-w})/w` with `u(0) = 1`: the `dslope` of `w ↦ 1 - e^{-w}` at `0`. -/
def uC : ℂ → ℂ := dslope (fun w : ℂ => 1 - Complex.exp (-w)) 0

theorem uC_of_ne {w : ℂ} (hw : w ≠ 0) : uC w = (1 - Complex.exp (-w)) / w := by
  rw [uC, dslope_of_ne _ hw, slope_def_field]
  simp

theorem hasDerivAt_one_sub_exp_neg (w : ℂ) :
    HasDerivAt (fun w : ℂ => 1 - Complex.exp (-w)) (Complex.exp (-w)) w := by
  have h := ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).const_sub 1
  simpa using h

theorem uC_zero : uC 0 = 1 := by
  rw [uC, dslope_same, (hasDerivAt_one_sub_exp_neg 0).deriv]
  simp

theorem differentiable_uC : Differentiable ℂ uC := by
  have h : DifferentiableOn ℂ (fun w : ℂ => 1 - Complex.exp (-w)) Set.univ :=
    fun w _ => (hasDerivAt_one_sub_exp_neg w).differentiableAt.differentiableWithinAt
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr h

theorem analyticAt_uC (w : ℂ) : AnalyticAt ℂ uC w := differentiable_uC.analyticAt w

theorem uC_mul_self (w : ℂ) : uC w * w = 1 - Complex.exp (-w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [uC_of_ne hw]; field_simp

theorem uC_ne_zero {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) : uC w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [uC_zero]; exact one_ne_zero
  · rw [uC_of_ne hw0]
    refine div_ne_zero ?_ hw0
    intro h
    have h1 : Complex.exp (-w) = 1 := by linear_combination -h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hw0
      simpa using hm
    have hnorm : ‖w‖ = |(m : ℝ)| * (2 * Real.pi) := by
      have : w = -((m : ℂ) * (2 * Real.pi * Complex.I)) := by linear_combination -hm
      rw [this, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    have : 2 * Real.pi ≤ ‖w‖ := by
      rw [hnorm]; nlinarith [Real.pi_pos]
    linarith

/-- The function `g(w) = e^{-k w} w^n / (1 - e^{-w})^n`, with value `1` at `w = 0`. -/
def gC (k : ℤ) (n : ℕ) (w : ℂ) : ℂ :=
  if w = 0 then 1 else Complex.exp (-(k : ℂ) * w) * w ^ n / (1 - Complex.exp (-w)) ^ n

theorem gC_eq (k : ℤ) (n : ℕ) (w : ℂ) :
    gC k n w = Complex.exp (-(k : ℂ) * w) * (uC w ^ n)⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [gC, uC_zero]
  · rw [gC, if_neg hw, uC_of_ne hw, div_pow, inv_div, mul_div_assoc]

theorem analyticAt_gC (k : ℤ) (n : ℕ) {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) :
    AnalyticAt ℂ (gC k n) w := by
  have he : (gC k n) = fun w => Complex.exp (-(k : ℂ) * w) * (uC w ^ n)⁻¹ :=
    funext (gC_eq k n)
  rw [he]
  refine AnalyticAt.mul (by fun_prop) ?_
  exact ((analyticAt_uC w).pow n).inv (pow_ne_zero n (uC_ne_zero hw))

/-- **(4a)** `g` is analytic on the disk `|w| < 2π`. -/
theorem analyticOnNhd_gC (k : ℤ) (n : ℕ) :
    AnalyticOnNhd ℂ (gC k n) (Metric.ball 0 (2 * Real.pi)) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact analyticAt_gC k n hw

/-- The formal Taylor series at `0` of a complex function, `∑_j f^{(j)}(0)/j! X^j`. -/
def taylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => iteratedDeriv j f 0 / (j ! : ℂ)

theorem coeff_taylor (f : ℂ → ℂ) (j : ℕ) :
    PowerSeries.coeff j (taylor f) = iteratedDeriv j f 0 / (j ! : ℂ) :=
  PowerSeries.coeff_mk _ _

theorem taylor_mul {f h : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    taylor (f * h) = taylor f * taylor h := by
  ext p
  rw [coeff_taylor, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    iteratedDeriv_mul hf.contDiffAt hh.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [coeff_taylor, coeff_taylor, Nat.cast_choose ℂ (by omega : i ≤ p)]
  have h1 : (i ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((p - i)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (p - i)).ne'
  have h3 : (p ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  field_simp

theorem taylor_congr {f h : ℂ → ℂ} (hfh : f =ᶠ[nhds 0] h) : taylor f = taylor h := by
  ext j
  rw [coeff_taylor, coeff_taylor, hfh.iteratedDeriv_eq]

theorem taylor_exp (c : ℂ) :
    taylor (fun w => Complex.exp (c * w)) = PowerSeries.mk fun j => c ^ j / (j ! : ℂ) := by
  ext j
  rw [coeff_taylor, PowerSeries.coeff_mk, iteratedDeriv_cexp_const_mul]
  simp

theorem taylor_id : taylor (fun w => w) = PowerSeries.X := by
  ext j
  rw [coeff_taylor, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

/-- The rational power series `s` read in `ℂ⟦X⟧`. -/
def toC (s : PowerSeries ℚ) : PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ) s

theorem coeff_toC (s : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.coeff j (toC s) = ((PowerSeries.coeff j s : ℚ) : ℂ) := by
  simp [toC, PowerSeries.coeff_map]

theorem taylor_uC : taylor uC = toC U := by
  have hm : taylor (uC * fun w => w) = taylor uC * PowerSeries.X := by
    rw [taylor_mul (analyticAt_uC 0) (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w) 0), taylor_id]
  have he : (uC * fun w => w) = fun w => 1 - Complex.exp (-w) := by
    funext w; exact uC_mul_self w
  rw [he] at hm
  ext j
  have h := congrArg (PowerSeries.coeff (j + 1)) hm
  rw [PowerSeries.coeff_succ_mul_X, coeff_taylor,
    iteratedDeriv_const_sub (Nat.succ_pos j), iteratedDeriv_neg] at h
  have hexp : (fun w : ℂ => Complex.exp (-w)) = fun w => Complex.exp ((-1) * w) := by
    funext w; ring_nf
  rw [hexp, iteratedDeriv_cexp_const_mul] at h
  rw [← h, coeff_toC, coeff_U]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  push_cast
  rw [pow_succ]
  ring

theorem taylor_uC_pow (n : ℕ) : taylor (uC ^ n) = toC (U ^ n) := by
  induction n with
  | zero =>
    ext j
    rw [pow_zero, pow_zero, coeff_taylor, coeff_toC]
    have : (1 : ℂ → ℂ) = fun _ => (1 : ℂ) := rfl
    rw [this, iteratedDeriv_const, PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  | succ n ih =>
    rw [pow_succ, taylor_mul ((analyticAt_uC 0).pow n) (analyticAt_uC 0), ih, taylor_uC, pow_succ,
      toC, toC, toC, map_mul]

theorem taylor_gC (k : ℤ) (n : ℕ) : taylor (gC k n) = toC (ex (-(k : ℚ)) * A ^ n) := by
  have hev : (gC k n * uC ^ n) =ᶠ[nhds 0] fun w => Complex.exp (-(k : ℂ) * w) := by
    have hb : Metric.ball (0 : ℂ) (2 * Real.pi) ∈ nhds (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hb] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Pi.mul_apply, Pi.pow_apply, gC_eq, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (uC_ne_zero hw)),
      mul_one]
  have h1 := taylor_congr hev
  rw [taylor_mul (analyticAt_gC k n (by simp [Real.pi_pos])) ((analyticAt_uC 0).pow n),
    taylor_uC_pow, taylor_exp] at h1
  have hex : (PowerSeries.mk fun j => (-(k : ℂ)) ^ j / (j ! : ℂ)) = toC (ex (-(k : ℚ))) := by
    ext j
    rw [PowerSeries.coeff_mk, coeff_toC, coeff_ex]
    push_cast
    ring
  rw [hex] at h1
  have hUA : toC (U ^ n) * toC (A ^ n) = 1 := by
    rw [toC, toC, ← map_mul, ← mul_pow, U_mul_A, one_pow, map_one]
  calc taylor (gC k n) = taylor (gC k n) * (toC (U ^ n) * toC (A ^ n)) := by rw [hUA, mul_one]
  _ = toC (ex (-(k : ℚ))) * toC (A ^ n) := by rw [← mul_assoc, h1]
  _ = toC (ex (-(k : ℚ)) * A ^ n) := by rw [toC, toC, toC, map_mul]

/-- **(4b)** The Taylor coefficients of `g` at `0`, by iterated derivatives. -/
theorem iteratedDeriv_gC (k : ℤ) (n p : ℕ) :
    iteratedDeriv p (gC k n) 0 / (p ! : ℂ) = (Tcoef k n p : ℂ) := by
  rw [← coeff_taylor, taylor_gC, coeff_toC, Tcoef]

/-- **(4b)** The power series of `g` at `0` has the coefficients `[w^p](e^{-k w} A^n)`. -/
theorem hasFPowerSeriesAt_gC (k : ℤ) (n : ℕ) :
    HasFPowerSeriesAt (gC k n)
      (FormalMultilinearSeries.ofScalars ℂ fun p => (Tcoef k n p : ℂ)) 0 := by
  have h := (analyticAt_gC k n (w := 0) (by simp [Real.pi_pos])).hasFPowerSeriesAt
  have hc : (fun p => iteratedDeriv p (gC k n) 0 / (p ! : ℂ)) = fun p => (Tcoef k n p : ℂ) :=
    funext (iteratedDeriv_gC k n)
  rwa [hc] at h


/-- **(4b)** On every disk `|w| < R` with `R < 2π`, `g` is the sum of this power series. -/
theorem hasFPowerSeriesOnBall_gC (k : ℤ) (n : ℕ) {R : NNReal} (hR0 : 0 < R)
    (hR : (R : ℝ) < 2 * Real.pi) :
    HasFPowerSeriesOnBall (gC k n)
      (FormalMultilinearSeries.ofScalars ℂ fun p => (Tcoef k n p : ℂ)) 0 R := by
  have hd : DifferentiableOn ℂ (gC k n) (Metric.closedBall 0 R) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact (analyticAt_gC k n (by linarith)).differentiableAt.differentiableWithinAt
  have h := hd.hasFPowerSeriesOnBall hR0
  have heq := h.hasFPowerSeriesAt.eq_formalMultilinearSeries (hasFPowerSeriesAt_gC k n)
  rwa [heq] at h

/-- **(4b)** For every `|w| < 2π`, `g(w) = ∑_p [w^p](e^{-k w} A^n) w^p`. -/
theorem hasSum_gC (k : ℤ) (n : ℕ) {w : ℂ} (hw : ‖w‖ < 2 * Real.pi) :
    HasSum (fun p => (Tcoef k n p : ℂ) * w ^ p) (gC k n w) := by
  obtain ⟨R, hwR, hR⟩ := exists_between hw
  have hR0' : 0 ≤ R := (norm_nonneg w).trans hwR.le
  set R' : NNReal := ⟨R, hR0'⟩ with hR'
  have hR0 : (0 : NNReal) < R' := by
    change (0 : ℝ) < R
    exact (norm_nonneg w).trans_lt hwR
  have h := hasFPowerSeriesOnBall_gC k n hR0 hR
  have hmem : w ∈ Metric.eball (0 : ℂ) (R' : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm]
    exact hwR
  have := h.hasSum hmem
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

/-- **(4c)** For real `v ≠ 0`, `g(v) = e^{(n/2 - k) v} (v / (2 sinh (v/2)))^n`. -/
theorem gC_real (k : ℤ) (n : ℕ) {v : ℝ} (hv : v ≠ 0) :
    gC k n v = ((Real.exp ((n / 2 - k) * v) * (v / (2 * Real.sinh (v / 2))) ^ n : ℝ) : ℂ) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hu : 1 - Real.exp (-v) ≠ 0 := by
    intro h
    have h1 : Real.exp (-v) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h1
    exact hv (by linarith)
  have hs : 2 * Real.sinh (v / 2) = Real.exp (v / 2) * (1 - Real.exp (-v)) := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show v / 2 + -v = -(v / 2) by ring]
    ring
  have he : Real.exp ((n / 2 - k) * v) = Real.exp (-(k : ℝ) * v) * Real.exp (v / 2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hreal : Real.exp ((n / 2 - k) * v) * (v / (2 * Real.sinh (v / 2))) ^ n =
      Real.exp (-(k : ℝ) * v) * v ^ n / (1 - Real.exp (-v)) ^ n := by
    rw [hs, he, div_pow, mul_pow]
    have : Real.exp (v / 2) ≠ 0 := Real.exp_ne_zero _
    field_simp
  rw [hreal, gC, if_neg hv']
  push_cast
  ring

/-- **(4c)** For every real `v`, `g(v)` is a positive real number. -/
theorem gC_real_pos (k : ℤ) (n : ℕ) (v : ℝ) : ∃ r : ℝ, 0 < r ∧ gC k n v = r := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_pos, by simp [gC]⟩
  · refine ⟨_, ?_, gC_real k n hv⟩
    have hq : 0 < v / (2 * Real.sinh (v / 2)) := by
      rcases lt_or_gt_of_ne hv with h | h
      · have := Real.sinh_neg_iff.mpr (by linarith : v / 2 < 0)
        exact div_pos_of_neg_of_neg h (by linarith)
      · have := Real.sinh_pos_iff.mpr (by linarith : 0 < v / 2)
        exact div_pos h (by linarith)
    positivity

/-- **(4d)** `g = exp(n J)` on the disk `|w| < 2π`, with `J(v) = (1/2 - k/n) v + log (v / (2 sinh (v/2)))`
(principal logarithm, written as in `PoleSum.Jfun`); the value does not depend on the branch. -/
theorem exp_nJ_eq_gC (k : ℤ) {n : ℕ} (hn : 1 ≤ n) {v : ℂ} (hv : ‖v‖ < 2 * Real.pi) :
    Complex.exp (n * ((1 / 2 - (k : ℂ) / n) * v + Complex.log (v / (2 * Complex.sinh (v / 2))))) =
      gC k n v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [gC]
  have hu : 1 - Complex.exp (-v) ≠ 0 := by
    have h := uC_ne_zero hv
    rw [uC_of_ne hv0] at h
    exact (div_ne_zero_iff.mp h).1
  have hsinh : 2 * Complex.sinh (v / 2) = Complex.exp (v / 2) * (1 - Complex.exp (-v)) := by
    rw [Complex.two_sinh, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have hw : v / (2 * Complex.sinh (v / 2)) ≠ 0 := by
    rw [hsinh]
    exact div_ne_zero hv0 (mul_ne_zero (Complex.exp_ne_zero _) hu)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlin : (n : ℂ) * ((1 / 2 - (k : ℂ) / n) * v) = n * (v / 2) + -(k : ℂ) * v := by
    field_simp
    ring
  rw [mul_add, Complex.exp_add, Complex.exp_nat_mul (Complex.log _) n, Complex.exp_log hw, hlin,
    Complex.exp_add, Complex.exp_nat_mul, hsinh, gC, if_neg hv0]
  have he : Complex.exp (v / 2) ≠ 0 := Complex.exp_ne_zero _
  rw [div_pow, mul_pow]
  field_simp

/-- (4a) at `(k, n) = (1, 3)` and `w = 1`. -/
example : AnalyticAt ℂ (gC 1 3) 1 :=
  analyticOnNhd_gC 1 3 1 (by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    linarith [Real.pi_gt_three])

/-- (3) and (4b) together at `(k, n) = (1, 3)`: the derivative at `0` of
`e^{-w} w^3/(1 - e^{-w})^3` is `1/2`. -/
example : iteratedDeriv 1 (gC 1 3) 0 = 1 / 2 := by
  have h := iteratedDeriv_gC 1 3 1
  rw [Tcoef_one_three, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [h]
  push_cast
  ring

/-- (4b) at `(k, n) = (2, 5)`. -/
example : HasFPowerSeriesAt (gC 2 5)
    (FormalMultilinearSeries.ofScalars ℂ fun p => (Tcoef 2 5 p : ℂ)) 0 :=
  hasFPowerSeriesAt_gC 2 5

/-- (4b) at `(k, n) = (1, 3)` and `w = 1`, inside the disk. -/
example : HasSum (fun p => (Tcoef 1 3 p : ℂ) * (1 : ℂ) ^ p) (gC 1 3 1) :=
  hasSum_gC 1 3 (by rw [norm_one]; linarith [Real.pi_gt_three])

/-- (4c) at `(k, n) = (2, 5)` and `v = 1`. -/
example : ∃ r : ℝ, 0 < r ∧ gC 2 5 ((1 : ℝ) : ℂ) = r := gC_real_pos 2 5 1

/-- (4c), the closed form, at `(k, n) = (2, 5)` and `v = -3`. -/
example : gC 2 5 ((-3 : ℝ) : ℂ) =
    ((Real.exp ((5 / 2 - 2) * (-3)) * ((-3) / (2 * Real.sinh ((-3) / 2))) ^ 5 : ℝ) : ℂ) := by
  have h := gC_real 2 5 (v := -3) (by norm_num)
  push_cast at h ⊢
  exact h

/-- (4d) at `(k, n) = (3, 7)` and `v = 1`. -/
example : Complex.exp ((7 : ℕ) * ((1 / 2 - ((3 : ℤ) : ℂ) / (7 : ℕ)) * 1 +
    Complex.log (1 / (2 * Complex.sinh (1 / 2))))) = gC 3 7 1 :=
  exp_nJ_eq_gC 3 (by norm_num) (by rw [norm_one]; linarith [Real.pi_gt_three])

end

/-!
## Not in this file

Nothing the unit asked for is left unproved. Two related statements are outside it:
- the residue of line 149 as a complex contour integral; the file uses its formal-series form
  `residue_eq_F` (the coefficient of `w^{-1}`, i.e. `[w^(n-1)] (e^{(x-k) w} A^n)`);
- `exp(n · PoleSum.Jfun k n v) = gC k n v` with `PoleSum.Jfun` itself (this file imports Mathlib only);
  `exp_nJ_eq_gC` states it with the body of `PoleSum.Jfun` written out, so the bridge is an unfolding.
-/

#print axioms X_mul_U
#print axioms constantCoeff_U
#print axioms A_mul_one_sub
#print axioms A_sq_mul_ex
#print axioms coeff_A_one
#print axioms L_isPoly
#print axioms L_one
#print axioms L_sub
#print axioms L_neg_one
#print axioms L_eq_prod
#print axioms Lpoly_eq
#print axioms residue_eq_F
#print axioms todd_int
#print axioms todd
#print axioms Tcoef_zero
#print axioms Tcoef_top
#print axioms Tcoef_one_three
#print axioms analyticOnNhd_gC
#print axioms iteratedDeriv_gC
#print axioms hasFPowerSeriesAt_gC
#print axioms hasFPowerSeriesOnBall_gC
#print axioms hasSum_gC
#print axioms gC_real
#print axioms gC_real_pos
#print axioms exp_nJ_eq_gC

end Hypersimplex.Todd
