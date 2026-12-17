import Hypersimplex.PolePoly
import Hypersimplex.Todd
import Hypersimplex.MIdentity

/-!
# The Todd bridge: the polynomial inside `M` is the Taylor polynomial of `exp(n J)`

PROOF-6.md, chapter 1, lines 148 to 151, as used on lines 161 to 175 and in chapters 6 and 7.

Two files define the Todd coefficients independently. `PolePoly.Tcoef k n p` is the closed residue
form of line 151, `(n-1-p)! [X^(n-1-p)] F / (n-1)!` with `F = PolePoly.Fpoly k n`, and
`PolePoly.Tpoly k n w = Σ_{p ≤ n-2} PolePoly.Tcoef k n p · w^p` is the polynomial inside
`MIdentity.M`. `Todd.Tcoef k n p` is the formal Taylor coefficient `[w^p] (e^{-k w} A^n)` with
`A = w/(1 - e^{-w})`, and `Todd.gC k n` is the analytic function `e^{-k w} w^n/(1 - e^{-w})^n`
(value `1` at `0`) on the disk `|w| < 2π`. This file joins them.

What the file proves, in plain words.

* (1) `Fpoly_eq_F`: `PolePoly.Fpoly k n = Todd.F k n` in `ℚ[X]`; both are `∏_{i=1}^{n-1} (X + i - k)`,
  with the constant written `C(i - k)` in one file and `↑i - ↑k` in the other. `Fpoly_eq_Fz` is the
  same with `Todd`'s integer form `Todd.Fz (k : ℤ) n`.
* (2) `Tcoef_eq`: for `n ≥ 1` and `p ≤ n - 1`, `PolePoly.Tcoef k n p = Todd.Tcoef (k : ℤ) n p`
  (from `Todd.todd` and (1)). `Tcoef_eq_coeff` writes the right side as the power-series coefficient
  `[w^p] (e^{-k w} A^n)` itself; `Tcoef_eq_iteratedDeriv` and `Tcoef_eq_iteratedDeriv_expJ` write it
  as `g^(p)(0)/p!`, both for `g = Todd.gC k n` and for `g(v) = exp(n · PoleSum.Jfun k n v)`.
* (3) `Tpoly_eq_taylor`, `Tpoly_eq_taylor_expJ`, `Tpoly_eq_partialSum`, `Tpoly_eq_coeff`:
  `PolePoly.Tpoly k n w = Σ_{p < n-1} c_p w^p`, where `c_p` is the `p`-th Taylor coefficient at `0`
  of `exp(n J)`: written as `iteratedDeriv p g 0 / p!` (for `g = Todd.gC k n`, and for
  `g = exp(n · PoleSum.Jfun k n ·)` itself), as the partial sum of order `n - 1` of ANY formal power
  series of `Todd.gC k n` at `0`, and with the coefficients `pf.coeff p` of any such series. So `T`
  is the Taylor polynomial of `exp(n J)` through degree `n - 2`. No hypothesis on `k` or `n`: an index
  `p < n - 1` forces `n ≥ 2`.
* (5) `EJ_eq_gC`: `((MIdentity.EJ k n v : ℝ) : ℂ) = Todd.gC (k : ℤ) n (v : ℂ)` for every real `v`
  (`EJ_eq_re_gC` is the real-part form). `EJ_eq_exp_Jfun`: for `n ≥ 1`, `EJ k n v = exp(n J(v))`
  with `J = PoleSum.Jfun` for every real `v`, `v = 0` included.
* (4) `hasSum_tail`, `gC_eq_Tpoly_add_tail`: for complex `ζ` with `|ζ| < 2π`, the series
  `Σ_{q ≥ 0} T_{q+n-1} ζ^{q+n-1}` (with `T_p = Todd.Tcoef k n p`, the Taylor coefficients by
  `Todd.iteratedDeriv_gC`) converges, and `g(ζ) = T(ζ) + Σ_{q ≥ 0} T_{q+n-1} ζ^{q+n-1}` with
  `T = PolePoly.Tpoly k n`. `hasSum_tail_expJ`, `expJ_eq_Tpoly_add_tail`: the same with
  `exp(n · PoleSum.Jfun k n ζ)` on the left, for `n ≥ 1` (via `Todd.exp_nJ_eq_gC`).
* (6) `M_eq_taylor` and `taylor_M_pos_iff_signG`: for ANY function `T : ℂ → ℂ` that is the Taylor
  polynomial of `exp(n J)` through degree `n - 2`, `MIdentity.M` equals the expression of
  lines 174-175 written with that `T`; and at a grid node (`3 ≤ k`, `2k ≤ n`, `1 ≤ j < n - ⌈n/k⌉`)
  and for every `σ` in the pole gap, that expression is positive if and only if `Ownership.SignG`.
  (From (3) and `MIdentity.M_pos_iff_signG'`.)

Hypotheses: (1), (3), (5) (the `ℂ` form), and the `gC` forms of (4) need none. (2) takes `n ≥ 1`
and `p ≤ n - 1` (for `p > n - 1` the closed form has `n - 1 - p = 0` in natural subtraction and
means nothing). The `exp(n J)` forms take `n ≥ 1` (`J` contains `k/n`). (6) takes exactly the
hypotheses of `MIdentity.M_pos_iff_signG`. No hypothesis was added beyond these.

The namespaces `PolePoly` and `Todd` share the names `Tcoef` and `F`-like polynomials, so neither
is opened: every name is qualified.
-/

open Complex Polynomial Finset
open scoped Nat

namespace Hypersimplex.ToddBridge

open Hypersimplex

/-! ## (1) The two polynomials `F` -/

/-- **(1)** `PolePoly.Fpoly k n = Todd.F k n` as polynomials over `ℚ`: both are
`∏_{i=1}^{n-1} (X + i - k)`. -/
theorem Fpoly_eq_F (k n : ℕ) : PolePoly.Fpoly k n = Todd.F k n := by
  unfold PolePoly.Fpoly Todd.F
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [sub_eq_add_neg, add_assoc]

/-- **(1)**, against `Todd`'s integer form: `PolePoly.Fpoly k n = Todd.Fz (k : ℤ) n`. -/
theorem Fpoly_eq_Fz (k n : ℕ) : PolePoly.Fpoly k n = Todd.Fz (k : ℤ) n := by
  rw [Fpoly_eq_F, Todd.F_eq_Fz]

/-! ## (2) The bridge between the two `Tcoef` -/

/-- **(2) The bridge.** For `n ≥ 1` and `p ≤ n - 1`, the closed residue form of line 151 equals the
formal Taylor coefficient: `PolePoly.Tcoef k n p = Todd.Tcoef (k : ℤ) n p`. -/
theorem Tcoef_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℕ} (hp : p ≤ n - 1) :
    PolePoly.Tcoef k n p = Todd.Tcoef (k : ℤ) n p := by
  rw [Todd.todd hn k hp, PolePoly.Tcoef, Fpoly_eq_F]

/-- **(2)**, the right side written out: `PolePoly.Tcoef k n p = [w^p] (e^{-k w} A^n)`. -/
theorem Tcoef_eq_coeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℕ} (hp : p ≤ n - 1) :
    PolePoly.Tcoef k n p = PowerSeries.coeff p (Todd.ex (-(k : ℚ)) * Todd.A ^ n) := by
  rw [Tcoef_eq hn k hp, Todd.Tcoef, Int.cast_natCast]

/-- **(2)**, analytic form: `PolePoly.Tcoef k n p = g^(p)(0)/p!` for `g = Todd.gC k n`. -/
theorem Tcoef_eq_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℕ} (hp : p ≤ n - 1) :
    ((PolePoly.Tcoef k n p : ℚ) : ℂ) = iteratedDeriv p (Todd.gC k n) 0 / (p ! : ℂ) := by
  rw [Todd.iteratedDeriv_gC, Tcoef_eq hn k hp]

/-- `exp(n · PoleSum.Jfun k n v) = Todd.gC k n v` on the disk `|v| < 2π`, for `n ≥ 1`
(`Todd.exp_nJ_eq_gC` with the body of `PoleSum.Jfun` folded). -/
theorem exp_Jfun_eq_gC (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {v : ℂ} (hv : ‖v‖ < 2 * Real.pi) :
    Complex.exp (n * PoleSum.Jfun k n v) = Todd.gC k n v := by
  have h := Todd.exp_nJ_eq_gC (k : ℤ) hn hv
  simpa [PoleSum.Jfun] using h

/-- The Taylor coefficients at `0` of `v ↦ exp(n · PoleSum.Jfun k n v)` are `Todd.Tcoef`, for every
`p` (the function agrees with `Todd.gC k n` on a neighbourhood of `0`). -/
theorem iteratedDeriv_expJfun (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) =
      (Todd.Tcoef k n p : ℂ) := by
  have hev : (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) =ᶠ[nhds 0] Todd.gC k n := by
    have hb : Metric.ball (0 : ℂ) (2 * Real.pi) ∈ nhds (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hb] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact exp_Jfun_eq_gC k hn hw
  rw [hev.iteratedDeriv_eq, Todd.iteratedDeriv_gC]

/-- **(2)**, analytic form with `exp(n J)` itself: `PolePoly.Tcoef k n p = g^(p)(0)/p!` for
`g(v) = exp(n · PoleSum.Jfun k n v)`. -/
theorem Tcoef_eq_iteratedDeriv_expJ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {p : ℕ} (hp : p ≤ n - 1) :
    ((PolePoly.Tcoef k n p : ℚ) : ℂ) =
      iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) := by
  rw [iteratedDeriv_expJfun k hn p, Tcoef_eq hn k hp]

/-! ## (3) `PolePoly.Tpoly` is the Taylor polynomial of `exp(n J)` through degree `n - 2` -/

/-- `PolePoly.Tpoly k n w = Σ_{p < n-1} [w^p](e^{-k w} A^n) w^p`. No hypothesis. -/
theorem Tpoly_eq_sum_todd (k n : ℕ) (w : ℂ) :
    PolePoly.Tpoly k n w = ∑ p ∈ range (n - 1), (Todd.Tcoef k n p : ℂ) * w ^ p := by
  unfold PolePoly.Tpoly
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [Tcoef_eq (by omega) k (by omega)]

/-- **(3) Taylor polynomial.** `PolePoly.Tpoly k n w = Σ_{p < n-1} g^(p)(0)/p! · w^p` with
`g = Todd.gC k n = e^{-k w} w^n/(1 - e^{-w})^n`. No hypothesis. -/
theorem Tpoly_eq_taylor (k n : ℕ) (w : ℂ) :
    PolePoly.Tpoly k n w =
      ∑ p ∈ range (n - 1), iteratedDeriv p (Todd.gC k n) 0 / (p ! : ℂ) * w ^ p := by
  rw [Tpoly_eq_sum_todd]
  refine sum_congr rfl fun p _ => ?_
  rw [Todd.iteratedDeriv_gC]

/-- **(3) Taylor polynomial of `exp(n J)`.** `PolePoly.Tpoly k n w = Σ_{p < n-1} g^(p)(0)/p! · w^p`
with `g(v) = exp(n · PoleSum.Jfun k n v)`. No hypothesis. -/
theorem Tpoly_eq_taylor_expJ (k n : ℕ) (w : ℂ) :
    PolePoly.Tpoly k n w = ∑ p ∈ range (n - 1),
      iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) * w ^ p := by
  rw [Tpoly_eq_sum_todd]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [iteratedDeriv_expJfun k (by omega) p]

/-- **(3)**, power-series form: for ANY formal power series `pf` of `Todd.gC k n` at `0`,
`PolePoly.Tpoly k n` is its partial sum of order `n - 1` (the terms of degree `≤ n - 2`). -/
theorem Tpoly_eq_partialSum (k n : ℕ) {pf : FormalMultilinearSeries ℂ ℂ ℂ}
    (hpf : HasFPowerSeriesAt (Todd.gC k n) pf 0) (w : ℂ) :
    PolePoly.Tpoly k n w = pf.partialSum (n - 1) w := by
  rw [hpf.eq_formalMultilinearSeries (Todd.hasFPowerSeriesAt_gC k n), Tpoly_eq_sum_todd,
    FormalMultilinearSeries.partialSum]
  refine sum_congr rfl fun p _ => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- **(3)**, with the coefficients of any power series `pf` of `Todd.gC k n` at `0`:
`PolePoly.Tpoly k n w = Σ_{p < n-1} pf.coeff p · w^p`. -/
theorem Tpoly_eq_coeff (k n : ℕ) {pf : FormalMultilinearSeries ℂ ℂ ℂ}
    (hpf : HasFPowerSeriesAt (Todd.gC k n) pf 0) (w : ℂ) :
    PolePoly.Tpoly k n w = ∑ p ∈ range (n - 1), pf.coeff p * w ^ p := by
  rw [Tpoly_eq_partialSum k n hpf, FormalMultilinearSeries.partialSum]
  refine sum_congr rfl fun p _ => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- **(3)**, the specific series of `Todd.hasFPowerSeriesAt_gC`. -/
theorem Tpoly_eq_partialSum_todd (k n : ℕ) (w : ℂ) :
    PolePoly.Tpoly k n w =
      (FormalMultilinearSeries.ofScalars ℂ fun p => (Todd.Tcoef k n p : ℂ)).partialSum (n - 1) w :=
  Tpoly_eq_partialSum k n (Todd.hasFPowerSeriesAt_gC k n) w

/-! ## (5) `MIdentity.EJ` is `Todd.gC` on the real line -/

/-- **(5)** `((EJ k n v : ℝ) : ℂ) = Todd.gC k n v` for every real `v`: both are
`exp((n/2 - k) v) (v / (2 sinh(v/2)))^n` for `v ≠ 0` and `1` at `v = 0`. -/
theorem EJ_eq_gC (k n : ℕ) (v : ℝ) :
    ((MIdentity.EJ k n v : ℝ) : ℂ) = Todd.gC (k : ℤ) n (v : ℂ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [MIdentity.EJ, Todd.gC]
  · rw [MIdentity.EJ, if_neg hv, Todd.gC_real (k : ℤ) n hv]
    push_cast
    ring_nf

/-- **(5)**, real form: `EJ k n v = Re (Todd.gC k n v)`. -/
theorem EJ_eq_re_gC (k n : ℕ) (v : ℝ) :
    MIdentity.EJ k n v = (Todd.gC (k : ℤ) n (v : ℂ)).re := by
  rw [← EJ_eq_gC, Complex.ofReal_re]

/-- **(5)** with `J` itself: for `n ≥ 1` and every real `v` (`v = 0` included),
`EJ k n v = exp(n · PoleSum.Jfun k n v)`. -/
theorem EJ_eq_exp_Jfun (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    ((MIdentity.EJ k n v : ℝ) : ℂ) = Complex.exp (n * PoleSum.Jfun k n v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [MIdentity.EJ, PoleSum.Jfun]
  · exact MIdentity.EJ_eq_exp_nJ (by omega) hv

/-! ## (4) The tail form used by the contour chapters -/

/-- **(4)** For `|ζ| < 2π`: the tail `Σ_{q ≥ 0} T_{q+n-1} ζ^{q+n-1}` converges to
`g(ζ) - T(ζ)`, with `T_p = Todd.Tcoef k n p`, `g = Todd.gC k n` and `T = PolePoly.Tpoly k n`. -/
theorem hasSum_tail (k n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ < 2 * Real.pi) :
    HasSum (fun q : ℕ => (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1)))
      (Todd.gC k n ζ - PolePoly.Tpoly k n ζ) := by
  rw [Tpoly_eq_sum_todd]
  exact (hasSum_nat_add_iff' (n - 1)).mpr (Todd.hasSum_gC k n hζ)

/-- **(4) The tail form.** For `|ζ| < 2π`: the tail series converges and
`g(ζ) = T(ζ) + Σ_{q ≥ 0} T_{q+n-1} ζ^{q+n-1}`. -/
theorem gC_eq_Tpoly_add_tail (k n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ < 2 * Real.pi) :
    Summable (fun q : ℕ => (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1))) ∧
    Todd.gC k n ζ = PolePoly.Tpoly k n ζ +
      ∑' q : ℕ, (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1)) := by
  have h := hasSum_tail k n hζ
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  ring

/-- **(4)** with `exp(n J(ζ))` on the left (`n ≥ 1`, `|ζ| < 2π`), `HasSum` form. -/
theorem hasSum_tail_expJ (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ < 2 * Real.pi) :
    HasSum (fun q : ℕ => (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1)))
      (Complex.exp (n * PoleSum.Jfun k n ζ) - PolePoly.Tpoly k n ζ) := by
  rw [exp_Jfun_eq_gC k hn hζ]
  exact hasSum_tail k n hζ

/-- **(4) The tail form with `exp(n J)`.** For `n ≥ 1` and `|ζ| < 2π`:
`exp(n J(ζ)) = T(ζ) + Σ_{q ≥ 0} T_{q+n-1} ζ^{q+n-1}`, the series converging. -/
theorem expJ_eq_Tpoly_add_tail (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ < 2 * Real.pi) :
    Summable (fun q : ℕ => (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1))) ∧
    Complex.exp (n * PoleSum.Jfun k n ζ) = PolePoly.Tpoly k n ζ +
      ∑' q : ℕ, (Todd.Tcoef k n (q + (n - 1)) : ℂ) * ζ ^ (q + (n - 1)) := by
  rw [exp_Jfun_eq_gC k hn hζ]
  exact gC_eq_Tpoly_add_tail k n hζ

/-! ## (6) `M` read with `T` the Taylor polynomial of `exp(n J)` -/

/-- **(6)** For ANY `T : ℂ → ℂ` that is the Taylor polynomial of `exp(n J)` through degree `n - 2`,
`MIdentity.M` is the expression of lines 174-175 written with that `T`. -/
theorem M_eq_taylor (k n : ℕ) (a σ : ℝ) (j : ℕ) (T : ℂ → ℂ)
    (hT : ∀ w, T w = ∑ p ∈ range (n - 1),
      iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) * w ^ p) :
    MIdentity.M k n a σ j =
      (-1 : ℝ) ^ (j + 1) * (Real.sqrt (MIdentity.Asum k n σ) / 2) *
        (∑' h : ℕ, ((MIdentity.R0 a : ℂ) / PoleSum.zpole a h) ^ n *
          ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) /
              ContourIdentity.kernel n k (σ : ℂ) *
            T (PoleSum.zpole a h * ((σ : ℂ) + y * I) / n) *
            ((MIdentity.EJ k n (a * σ / n) : ℂ))⁻¹).re := by
  have hTe : T = PolePoly.Tpoly k n :=
    funext fun w => (hT w).trans (Tpoly_eq_taylor_expJ k n w).symm
  subst hTe
  rfl

/-- **(6)** With `T` the Taylor polynomial of `exp(n J)` through degree `n - 2`, at a grid node
`a = aGrid k n j` (`3 ≤ k`, `2k ≤ n`, `1 ≤ j < n - ⌈n/k⌉`) and for every `σ` in the pole gap:
`0 < M` (lines 174-175, written with this `T`) if and only if `SignG k n j`. -/
theorem taylor_M_pos_iff_signG {k n j : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (T : ℂ → ℂ)
    (hT : ∀ w, T w = ∑ p ∈ range (n - 1),
      iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) * w ^ p) :
    0 < (-1 : ℝ) ^ (j + 1) * (Real.sqrt (MIdentity.Asum k n σ) / 2) *
        (∑' h : ℕ, ((MIdentity.R0 (PoleSum.aGrid k n j) : ℂ) /
            PoleSum.zpole (PoleSum.aGrid k n j) h) ^ n *
          ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) /
              ContourIdentity.kernel n k (σ : ℂ) *
            T (PoleSum.zpole (PoleSum.aGrid k n j) h * ((σ : ℂ) + y * I) / n) *
            ((MIdentity.EJ k n (PoleSum.aGrid k n j * σ / n) : ℂ))⁻¹).re ↔
      Ownership.SignG k n j := by
  rw [← M_eq_taylor k n _ σ j T hT]
  exact MIdentity.M_pos_iff_signG' (by omega) (by omega) hj hjD hσl hσr

/-! ## The theorems at concrete numbers -/

-- (1) At `(k, n) = (2, 4)`: `Todd.F 2 4 = X^3 - X`, transported from `PolePoly.Fpoly_two_four`.
example : Todd.F 2 4 = X ^ 3 - X := by
  rw [← Fpoly_eq_F]
  exact PolePoly.Fpoly_two_four

example : PolePoly.Fpoly 3 7 = Todd.Fz 3 7 := Fpoly_eq_Fz 3 7

-- (2) At `(k, n, p) = (2, 4, 2)`: the formal Taylor coefficient `[w^2] (e^{-2w} A^4) = -1/6`,
-- computed from the closed form (`F = X^3 - X`); and at `(1, 3, 1)`: `PolePoly.Tcoef 1 3 1 = 1/2`,
-- computed from `Todd.Tcoef_one_three`.
theorem Tcoef_two_four_two : Todd.Tcoef 2 4 2 = -1 / 6 := by
  have h := Tcoef_eq (n := 4) (by norm_num) 2 (p := 2) (by norm_num)
  rw [Nat.cast_ofNat] at h
  rw [← h, PolePoly.Tcoef, PolePoly.Fpoly_two_four]
  simp [coeff_X, Nat.factorial]

example : PolePoly.Tcoef 1 3 1 = 1 / 2 := by
  rw [Tcoef_eq (by norm_num) 1 (by norm_num), Nat.cast_one]
  exact Todd.Tcoef_one_three

example : PolePoly.Tcoef 3 7 4 =
    PowerSeries.coeff 4 (Todd.ex (-((3 : ℕ) : ℚ)) * Todd.A ^ 7) :=
  Tcoef_eq_coeff (by norm_num) 3 (by norm_num)

-- (3) At `(k, n) = (2, 4)`: the second derivative at `0` of `e^{-2w} w^4/(1 - e^{-w})^4` is
-- `-1/3`, and `T(w) = 1 - w^2/6` is its Taylor polynomial through degree 2.
example : iteratedDeriv 2 (Todd.gC 2 4) 0 = -1 / 3 := by
  have h := Todd.iteratedDeriv_gC 2 4 2
  rw [Tcoef_two_four_two] at h
  have h2 : ((2 ! : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h
  push_cast at h
  linear_combination 2 * h

example (w : ℂ) : PolePoly.Tpoly 2 4 w = 1 - w ^ 2 / 6 := by
  have h1 : Todd.Tcoef 2 4 1 = 0 := by
    have h := Tcoef_eq (n := 4) (by norm_num) 2 (p := 1) (by norm_num)
    rw [Nat.cast_ofNat] at h
    rw [← h, PolePoly.Tcoef, PolePoly.Fpoly_two_four]
    simp [coeff_X]
  rw [Tpoly_eq_sum_todd, Nat.cast_ofNat, show 4 - 1 = 3 from rfl, sum_range_succ, sum_range_succ,
    sum_range_one, Todd.Tcoef_zero, h1, Tcoef_two_four_two]
  push_cast
  ring

example := Tpoly_eq_taylor_expJ 3 7 (1 + I)

example := Tpoly_eq_partialSum_todd 2 5 I

-- (5) At `(k, n) = (2, 5)`, `v = 1` and `v = 0`; and `EJ = exp(n J)` at `(3, 7)`, `v = -2`.
example := EJ_eq_gC 2 5 1

example : ((MIdentity.EJ 2 5 0 : ℝ) : ℂ) = Todd.gC 2 5 0 := by
  simpa using EJ_eq_gC 2 5 0

example := EJ_eq_exp_Jfun 3 (n := 7) (by norm_num) (-2)

-- (4) At `(k, n) = (3, 7)` and `ζ = i`, and at `(2, 4)`, `ζ = 6` (inside the disk `|ζ| < 2π`).
example := gC_eq_Tpoly_add_tail 3 7 (ζ := I) (by rw [Complex.norm_I]; linarith [Real.pi_gt_three])

example := expJ_eq_Tpoly_add_tail 2 (n := 4) (by norm_num) (ζ := 6)
  (by rw [Complex.norm_ofNat]; linarith [Real.pi_gt_three])

-- (6) At the check pair `(k, n) = (3, 6)`, node `j = 1`, `σ = 1`: the expression of lines 174-175
-- with `T` the Taylor polynomial of `exp(6 J)` through degree 4 is positive, since (G) holds at
-- `(3, 6)` (`Main.condG_three_six`).
example : 0 < (-1 : ℝ) ^ (1 + 1) * (Real.sqrt (MIdentity.Asum 3 6 1) / 2) *
    (∑' h : ℕ, ((MIdentity.R0 (PoleSum.aGrid 3 6 1) : ℂ) /
        PoleSum.zpole (PoleSum.aGrid 3 6 1) h) ^ 6 *
      ∫ y : ℝ, ContourIdentity.kernel 6 3 (((1 : ℝ) : ℂ) + y * I) /
          ContourIdentity.kernel 6 3 ((1 : ℝ) : ℂ) *
        (fun w : ℂ => ∑ p ∈ range (6 - 1), iteratedDeriv p
            (fun v : ℂ => Complex.exp ((6 : ℕ) * PoleSum.Jfun 3 6 v)) 0 / (p ! : ℂ) * w ^ p)
          (PoleSum.zpole (PoleSum.aGrid 3 6 1) h * (((1 : ℝ) : ℂ) + y * I) / (6 : ℕ)) *
        ((MIdentity.EJ 3 6 (PoleSum.aGrid 3 6 1 * 1 / (6 : ℕ)) : ℂ))⁻¹).re :=
  (taylor_M_pos_iff_signG (k := 3) (n := 6) (j := 1) (σ := 1) (by norm_num) (by norm_num) le_rfl
    (by rw [Main.ceil_six_three]; norm_num) (by norm_num) (by norm_num) _ (fun _ => rfl)).mpr
    (Main.condG_three_six 1 le_rfl (by rw [Main.ceil_six_three]; norm_num))

end Hypersimplex.ToddBridge

#print axioms Hypersimplex.ToddBridge.Fpoly_eq_F
#print axioms Hypersimplex.ToddBridge.Fpoly_eq_Fz
#print axioms Hypersimplex.ToddBridge.Tcoef_eq
#print axioms Hypersimplex.ToddBridge.Tcoef_eq_coeff
#print axioms Hypersimplex.ToddBridge.Tcoef_eq_iteratedDeriv
#print axioms Hypersimplex.ToddBridge.exp_Jfun_eq_gC
#print axioms Hypersimplex.ToddBridge.iteratedDeriv_expJfun
#print axioms Hypersimplex.ToddBridge.Tcoef_eq_iteratedDeriv_expJ
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_sum_todd
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_taylor
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_taylor_expJ
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_partialSum
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_coeff
#print axioms Hypersimplex.ToddBridge.Tpoly_eq_partialSum_todd
#print axioms Hypersimplex.ToddBridge.EJ_eq_gC
#print axioms Hypersimplex.ToddBridge.EJ_eq_re_gC
#print axioms Hypersimplex.ToddBridge.EJ_eq_exp_Jfun
#print axioms Hypersimplex.ToddBridge.hasSum_tail
#print axioms Hypersimplex.ToddBridge.gC_eq_Tpoly_add_tail
#print axioms Hypersimplex.ToddBridge.hasSum_tail_expJ
#print axioms Hypersimplex.ToddBridge.expJ_eq_Tpoly_add_tail
#print axioms Hypersimplex.ToddBridge.M_eq_taylor
#print axioms Hypersimplex.ToddBridge.taylor_M_pos_iff_signG
#print axioms Hypersimplex.ToddBridge.Tcoef_two_four_two
