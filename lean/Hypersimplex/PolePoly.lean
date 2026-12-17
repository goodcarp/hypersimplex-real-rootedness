import Hypersimplex.PoleSum
import Hypersimplex.ContourIdentity

/-!
# The pole polynomial and the kernel integral

PROOF-6.md, chapter 1, section "Pole polynomial and its integral": lines 117 to 128 (the pole
polynomial `P(u) = E(u-1)`, its closed form, the coefficient formula of line 126 and the positivity
of `f_I(k)` on line 122), line 151 (the Todd coefficients in residue form) and lines 159 to 161
(`C_pole` as the integral of the rational kernel against the Todd polynomial).

Setting: naturals `n`, `k` with `1 ≤ k ≤ n - 1` (so `n ≥ 2`), `d_P = n - 1`, and
`F(X) = ∏_{i=1}^{n-1} (X + i - k)` (`Fpoly`, a monic rational polynomial of degree `n - 1`).

What the file proves, in plain words.

* (1) `Ppoly_eq_sum`: the pole polynomial `PoleSum.Ppoly k n = E(u - 1)` equals
  `Σ_{i<k} (-1)^i C(n,i) F((k-i) u) / (n-1)!` as a polynomial in `u` over `ℚ` (for `k ≤ n`).
  The route: `C(Y - k + n - 1, n - 1) = F(Y)/(n-1)!` as polynomials (`Fpoly_eq`, through
  Mathlib's `descPochhammer`), and `(k-i)(u-1) - i + n - 1 = (k-i)u - k + n - 1`.
  `Ppoly_eval_eq_sum` is the same identity evaluated at a rational `u`.
* (2) `Ppoly_coeff`: the coefficient formula of line 126,
  `[u^s]P = [X^s]F / (n-1)! · Σ_{i<k} (-1)^i C(n,i) (k-i)^s`, for every natural `s`.
* (3) `Tcoef k n p = (n-1-p)! [X^(n-1-p)]F / (n-1)!` (line 151, rational). `Tcoef_zero`: `T_0 = 1`
  (`F` is monic of degree `n - 1`: `Fpoly_monic`, `Fpoly_natDegree`). `Qpoly_eval_Tcoef`: for every
  complex `z`, `Q(z) = Σ_{p=0}^{n-2} T_p z^p Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1-p)`, with
  `Q = PoleSum.Qpoly k n`. Also `Fpoly_coeff_zero` (`F(0) = 0`, the factor `i = k` is `X`, line 128)
  and `Tcoef_last` (`T_(n-1) = 0`).
* (4) `kernel_integral`: for real `σ` in the pole gap `-n/(n-k) < σ < n/k` and every complex `z`,
  `y ↦ K(σ+iy) T(z(σ+iy)/n)` is integrable and
  `∫ K(σ+iy) T(z(σ+iy)/n) dy = (2π/(n-1)!) Q(z)`, where `K = ContourIdentity.kernel n k` and
  `T = Tpoly k n` is the Todd polynomial `Σ_{p=0}^{n-2} T_p w^p`. This is
  `ContourIdentity.contour_identity` with these `T_p`, plus `n/(i!(n-i)!) = C(n,i)/(n-1)!`
  (`n_mul_sum_eq`, for any exponent).
* (5) `fI_pos`: `f_I(k) > 0` for `1 ≤ k ≤ n - 1` (line 122). The route is the Eulerian
  recurrence: with `g(n,k) = Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1)` (`gsum`), `g_rec` proves
  `g(n+1,k) = k g(n,k) + (n+1-k) g(n,k-1)` for `n, k ≥ 1` directly from the alternating sum
  (Pascal's rule and `(i+1) C(n,i+1) = (n-i) C(n,i)`, term by term), and `gsum_props` inducts:
  for `n ≥ 1`, `g(n,k) = 0` for `k > n`, `g(n,k) ≥ 0` for `k ≤ n`, `g(n,k) > 0` for `1 ≤ k < n`.
  `fI_eq_gsum`: `f_I(k) = g(n,k)/(n-1)!`.
* (6) `Cpole_eq_integral`: `C_pole(z) = ∫ K(σ+iy) T(z(σ+iy)/n) dy / (2π f_I(k))`, line 161 as
  printed. `pole_sum_normalized'`, `pole_sum_normalized_real'` and `Cpole_zero'` are
  `PoleSum.pole_sum_normalized`, `PoleSum.pole_sum_normalized_real` and `PoleSum.Cpole_zero`
  without the hypothesis `f_I(k) ≠ 0`. `pole_sum_integral_real` substitutes the integral for
  `C_pole` in the pole sum (lines 135 and 161 together).
* Glue: `fI_eq_density` (`PoleSum.fI k n = ContourIdentity.density n k`, the two files' names for
  the same sum, in opposite argument order), `integral_kernel_fI` (`∫ K = 2π f_I(k)`) and
  `density_pos`.

Hypotheses: (1), (2) and the `Q` formula of (3) assume only `k ≤ n` (weaker than the unit's
`1 ≤ k ≤ n - 1`; it is needed, since for `q ≥ n` the natural subtraction in `EPoly` changes the
terms). `Tcoef_zero` needs no hypothesis. (4), (5), (6) take exactly `1 ≤ k ≤ n - 1` and, where a
line `σ` occurs, the pole gap. No conclusion is weakened. `Tcoef k n p` is defined for every `p`;
only `p ≤ n - 1` is meaningful, and `Tpoly` uses `p ≤ n - 2`.
-/

open Complex Polynomial Finset
open scoped Nat

namespace Hypersimplex.PolePoly

open Hypersimplex

/-! ## The polynomial `F` -/

/-- `F(X) = ∏_{i=1}^{n-1} (X + i - k)`, a rational polynomial. -/
noncomputable def Fpoly (k n : ℕ) : ℚ[X] := ∏ i ∈ Icc 1 (n - 1), (X + C ((i : ℚ) - k))

theorem descPochhammer_comp_X_add_C (m : ℕ) (c : ℚ) :
    (descPochhammer ℚ m).comp (X + C c) = ∏ r ∈ range m, (X + C (c - r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, mul_comp, ih, prod_range_succ]
    congr 1
    rw [sub_comp, X_comp, natCast_comp, C_sub, ← map_natCast C]
    ring

/-- `F(Y) = (n-1)! C(Y - k + n - 1, n - 1)` as polynomials: `F` is the falling factorial of length
`n - 1` at `Y + (n - 1) - k`. -/
theorem Fpoly_eq (k n : ℕ) :
    Fpoly k n = (descPochhammer ℚ (n - 1)).comp (X + C (((n - 1 : ℕ) : ℚ) - k)) := by
  rw [descPochhammer_comp_X_add_C, Fpoly]
  refine prod_nbij' (fun i => n - 1 - i) (fun r => n - 1 - r) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
  · intro r hr; simp only [mem_Icc, mem_range] at hr ⊢; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro r hr; simp only [mem_range] at hr; omega
  · intro i hi
    simp only [mem_Icc] at hi
    congr 2
    rw [Nat.cast_sub (by omega : i ≤ n - 1)]
    ring

theorem Fpoly_monic (k n : ℕ) : (Fpoly k n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem Fpoly_natDegree (k n : ℕ) : (Fpoly k n).natDegree = n - 1 := by
  rw [Fpoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

/-- `F` is monic of degree `n - 1`: its top coefficient is `1`. -/
theorem Fpoly_coeff_top (k n : ℕ) : (Fpoly k n).coeff (n - 1) = 1 := by
  have h := (Fpoly_monic k n).coeff_natDegree
  rwa [Fpoly_natDegree] at h

/-- Line 128: the factor `i = k` of `F` is `X`, so `F(0) = 0`. -/
theorem Fpoly_coeff_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : (Fpoly k n).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, Fpoly, eval_prod]
  refine prod_eq_zero (i := k) (mem_Icc.mpr ⟨hk, hkn⟩) ?_
  simp

/-! ## (1) The closed form of `P` -/

/-- **(1)** `P(u) = Σ_{i<k} (-1)^i C(n,i) F((k-i) u) / (n-1)!` as polynomials over `ℚ`. -/
theorem Ppoly_eq_sum {k n : ℕ} (hkn : k ≤ n) :
    PoleSum.Ppoly k n = ∑ i ∈ range k,
      C ((-1 : ℚ) ^ i * (n.choose i : ℚ) / ((n - 1)! : ℚ)) *
        (Fpoly k n).comp (C ((k : ℚ) - i) * X) := by
  rw [PoleSum.Ppoly, Numerator.EPoly, Polynomial.sum_comp]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  have hlin : (C (((k - q : ℕ) : ℚ)) * X + C (((n - 1 - q : ℕ) : ℚ))).comp (X - 1) =
      (X + C (((n - 1 : ℕ) : ℚ) - k)).comp (C ((k : ℚ) - q) * X) := by
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp, add_comp, X_comp, C_comp,
      Nat.cast_sub (by omega : q ≤ k), Nat.cast_sub (by omega : q ≤ n - 1)]
    simp only [C_sub]
    ring
  rw [Numerator.binomPoly, mul_comp, mul_comp, C_comp, C_comp, comp_assoc, hlin, Fpoly_eq,
    comp_assoc, ← mul_assoc, ← C_mul]
  rfl

/-- **(1)**, evaluated at a rational `u`. -/
theorem Ppoly_eval_eq_sum {k n : ℕ} (hkn : k ≤ n) (u : ℚ) :
    (PoleSum.Ppoly k n).eval u = ∑ i ∈ range k,
      (-1 : ℚ) ^ i * (n.choose i : ℚ) * (Fpoly k n).eval (((k : ℚ) - i) * u) / ((n - 1)! : ℚ) := by
  rw [Ppoly_eq_sum hkn, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_comp]
  simp only [eval_mul, eval_C, eval_X]
  ring

/-! ## (2) The coefficient formula (line 126) -/

/-- **(2)** `[u^s]P = [X^s]F / (n-1)! · Σ_{i<k} (-1)^i C(n,i) (k-i)^s` for every natural `s`. -/
theorem Ppoly_coeff {k n : ℕ} (hkn : k ≤ n) (s : ℕ) :
    (PoleSum.Ppoly k n).coeff s = (Fpoly k n).coeff s / ((n - 1)! : ℚ) *
      ∑ i ∈ range k, (-1 : ℚ) ^ i * (n.choose i : ℚ) * ((k : ℚ) - i) ^ s := by
  rw [Ppoly_eq_sum hkn, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  ring

/-! ## (3) The Todd coefficients and the pole polynomial `Q` -/

/-- The Todd coefficient of line 151: `T_p = (n-1-p)! [X^(n-1-p)]F / (n-1)!` (meaningful for
`p ≤ n - 1`). -/
noncomputable def Tcoef (k n p : ℕ) : ℚ :=
  ((n - 1 - p)! : ℚ) * (Fpoly k n).coeff (n - 1 - p) / ((n - 1)! : ℚ)

/-- **(3)** `T_0 = 1`. -/
theorem Tcoef_zero (k n : ℕ) : Tcoef k n 0 = 1 := by
  rw [Tcoef, Nat.sub_zero, Fpoly_coeff_top]
  have : ((n - 1)! : ℚ) ≠ 0 := by positivity
  field_simp

/-- `T_(n-1) = 0` (from `F(0) = 0`); the Todd polynomial stops at degree `n - 2`. -/
theorem Tcoef_last {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : Tcoef k n (n - 1) = 0 := by
  rw [Tcoef, Nat.sub_self, Fpoly_coeff_zero hk hkn]
  simp

/-- **(3)** `Q(z) = Σ_{p=0}^{n-2} T_p z^p Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1-p)` for every complex
`z`. -/
theorem Qpoly_eval_Tcoef {k n : ℕ} (hkn : k ≤ n) (z : ℂ) :
    (PoleSum.Qpoly k n).eval z = ∑ p ∈ range (n - 1), (Tcoef k n p : ℂ) * z ^ p *
      ((∑ i ∈ range k, (-1 : ℚ) ^ i * (n.choose i : ℚ) * ((k : ℚ) - i) ^ (n - 1 - p) : ℚ) : ℂ) := by
  rw [PoleSum.Qpoly_eval_text]
  refine sum_congr rfl fun p _ => ?_
  rw [PoleSum.pc, Ppoly_coeff hkn, Tcoef]
  push_cast
  ring

/-! ## (4) The kernel integral (line 161, unnormalized) -/

/-- `n / (i! (n-i)!) = C(n,i) / (n-1)!`, summed against any power. -/
theorem n_mul_sum_eq {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (e : ℕ) :
    (n : K) * ∑ i ∈ range k, (-1 : K) ^ i * ((k : K) - i) ^ e / ((i ! : K) * ((n - i)! : K)) =
      (∑ i ∈ range k, (-1 : K) ^ i * (n.choose i : K) * ((k : K) - i) ^ e) / ((n - 1)! : K) := by
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hin : i ≤ n := by omega
  have hc : (n.choose i : K) * (i ! : K) * ((n - i)! : K) = (n : K) * ((n - 1)! : K) := by
    have := Nat.choose_mul_factorial_mul_factorial hin
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0)] at this
    exact_mod_cast this
  have h1 : (i ! : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n - i)! : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : ((n - 1)! : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  linear_combination (-((k : K) - i) ^ e) * hc

/-- The Todd polynomial `T(w) = Σ_{p=0}^{n-2} T_p w^p`. -/
noncomputable def Tpoly (k n : ℕ) (w : ℂ) : ℂ := ∑ p ∈ range (n - 1), (Tcoef k n p : ℂ) * w ^ p

/-- **(4) The kernel integral.** For `σ` in the pole gap and every complex `z`,
`y ↦ K(σ+iy) T(z(σ+iy)/n)` is integrable and `∫ K(σ+iy) T(z(σ+iy)/n) dy = (2π/(n-1)!) Q(z)`. -/
theorem kernel_integral {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (z : ℂ) :
    MeasureTheory.Integrable (fun y : ℝ => ContourIdentity.kernel n k ((σ : ℂ) + y * I) *
      Tpoly k n (z * ((σ : ℂ) + y * I) / n)) ∧
    ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) * Tpoly k n (z * ((σ : ℂ) + y * I) / n) =
      2 * (Real.pi : ℂ) / ((n - 1)! : ℂ) * (PoleSum.Qpoly k n).eval z := by
  obtain ⟨h1, h2⟩ :=
    ContourIdentity.contour_identity hk hkn hσl hσr (fun p => (Tcoef k n p : ℂ)) z
  refine ⟨h1, ?_⟩
  simp only [Tpoly]
  rw [h2, Qpoly_eval_Tcoef (by omega), mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have key : (n : ℂ) * ((∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1 - p) /
      ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) : ℝ) : ℂ) =
      ((∑ i ∈ range k, (-1 : ℚ) ^ i * (n.choose i : ℚ) * ((k : ℚ) - i) ^ (n - 1 - p) : ℚ) : ℂ) /
        ((n - 1)! : ℂ) := by
    push_cast
    exact n_mul_sum_eq (K := ℂ) (by omega) (by omega) _
  calc 2 * (Real.pi : ℂ) * n * ((Tcoef k n p : ℂ) * z ^ p *
        ((∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1 - p) /
          ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) : ℝ) : ℂ))
      = 2 * (Real.pi : ℂ) * (Tcoef k n p : ℂ) * z ^ p * ((n : ℂ) *
        ((∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1 - p) /
          ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [key]; ring

/-! ## (5) Positivity of the central density (line 122) -/

/-- `g(n,k) = Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1)`, the Eulerian number `A(n-1, k-1)`. -/
noncomputable def gsum (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((k : ℝ) - i) ^ (n - 1)

/-- `(i+1) C(n'+1, i+1) = (n'+1-i) C(n'+1, i)` in `ℝ`, for every `i`. -/
theorem choose_rel (n' i : ℕ) :
    ((n' + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      ((n' + 1).choose i : ℝ) * ((n' : ℝ) + 1 - i) := by
  rcases le_or_gt i (n' + 1) with h | h
  · have h1 := Nat.choose_succ_right_eq (n' + 1) i
    have h2 : (((n' + 1).choose (i + 1) * (i + 1) : ℕ) : ℝ) =
        (((n' + 1).choose i * (n' + 1 - i) : ℕ) : ℝ) := by rw [h1]
    push_cast [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The Eulerian recurrence `g(n+1,k) = k g(n,k) + (n+1-k) g(n,k-1)`, here at `n = n'+1 ≥ 1`,
`k = m+1 ≥ 1`. -/
theorem gsum_succ_succ (n' m : ℕ) :
    gsum (n' + 1 + 1) (m + 1) =
      ((m : ℝ) + 1) * gsum (n' + 1) (m + 1) + ((n' : ℝ) + 1 - m) * gsum (n' + 1) m := by
  have hterm : ∀ i ∈ range m,
      (-1 : ℝ) ^ (i + 1) * ((n' + 1 + 1).choose (i + 1) : ℝ) *
        (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ (n' + 1) =
      ((m : ℝ) + 1) * ((-1 : ℝ) ^ (i + 1) * ((n' + 1).choose (i + 1) : ℝ) *
        (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ n') +
      ((n' : ℝ) + 1 - m) * ((-1 : ℝ) ^ i * ((n' + 1).choose i : ℝ) * ((m : ℝ) - i) ^ n') := by
    intro i _
    have hrel := choose_rel n' i
    have hpas : ((n' + 1 + 1).choose (i + 1) : ℝ) =
        ((n' + 1).choose i : ℝ) + ((n' + 1).choose (i + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (n' + 1) i
    rw [hpas]
    push_cast
    rw [show (m : ℝ) + 1 - (i + 1) = m - i by ring, pow_succ, pow_succ]
    linear_combination ((-1 : ℝ) ^ i * ((m : ℝ) - i) ^ n') * hrel
  unfold gsum
  rw [show n' + 1 + 1 - 1 = n' + 1 by omega, show n' + 1 - 1 = n' by omega,
    sum_range_succ' _ m, sum_range_succ' _ m, sum_congr rfl hterm, sum_add_distrib, ← mul_sum,
    ← mul_sum]
  simp only [Nat.choose_zero_right]
  push_cast
  ring

/-- **(5)** The recurrence in the unit's form: for `n ≥ 1` and `k ≥ 1`,
`g(n+1,k) = k g(n,k) + (n+1-k) g(n,k-1)`. -/
theorem g_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    gsum (n + 1) k = (k : ℝ) * gsum n k + ((n : ℝ) + 1 - k) * gsum n (k - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [gsum_succ_succ, Nat.add_sub_cancel]
  push_cast
  ring

theorem gsum_zero (n : ℕ) : gsum n 0 = 0 := by simp [gsum]

theorem gsum_one (n : ℕ) : gsum n 1 = 1 := by simp [gsum]

/-- **(5)** For `n = n' + 1 ≥ 1`: `g(n,k) = 0` for `k > n`, `g(n,k) ≥ 0` for `k ≤ n`, and
`g(n,k) > 0` for `1 ≤ k < n`. Induction on `n` through `gsum_succ_succ`. -/
theorem gsum_props (n' : ℕ) :
    (∀ k, n' + 1 < k → gsum (n' + 1) k = 0) ∧ (∀ k, k ≤ n' + 1 → 0 ≤ gsum (n' + 1) k) ∧
    (∀ k, 1 ≤ k → k < n' + 1 → 0 < gsum (n' + 1) k) := by
  induction n' with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk1 hk2 => by omega⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      unfold gsum
      rw [sum_range_succ', sum_range_succ']
      rw [sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp]
      simp
    · interval_cases k <;> simp [gsum]
  | succ n' ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    have hrec := gsum_succ_succ n'
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hrec, ha (m + 1) (by omega), ha m (by omega)]
      ring
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; rw [gsum_zero]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hrec]
      have h1 : 0 ≤ gsum (n' + 1) (m + 1) := by
        rcases Nat.lt_or_ge (n' + 1) (m + 1) with h | h
        · rw [ha _ h]
        · exact hb _ h
      have h2 : 0 ≤ gsum (n' + 1) m := hb _ (by omega)
      have h3 : (0 : ℝ) ≤ (n' : ℝ) + 1 - m := by
        have : (m : ℝ) ≤ n' + 1 := by exact_mod_cast (by omega : m ≤ n' + 1)
        linarith
      exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg h3 h2)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; rw [gsum_one]; norm_num
      rw [hrec]
      have h1 : 0 ≤ gsum (n' + 1) (m + 1) := hb _ (by omega)
      have h2 : 0 < gsum (n' + 1) m := hc _ hpos (by omega)
      have h3 : (0 : ℝ) < (n' : ℝ) + 1 - m := by
        have : (m : ℝ) < n' + 1 := by exact_mod_cast (by omega : m < n' + 1)
        linarith
      have h4 : 0 ≤ ((m : ℝ) + 1) * gsum (n' + 1) (m + 1) := mul_nonneg (by positivity) h1
      have h5 : 0 < ((n' : ℝ) + 1 - m) * gsum (n' + 1) m := mul_pos h3 h2
      linarith

/-- **(5)** `g(n,k) > 0` for `1 ≤ k ≤ n - 1`. -/
theorem gsum_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : 0 < gsum n k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact (gsum_props n').2.2 k hk (by omega)

theorem fI_eq_gsum (k n : ℕ) : PoleSum.fI k n = gsum n k / ((n - 1)! : ℝ) := by
  rw [PoleSum.fI, gsum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_sub hi.le]

/-- **(5)** `f_I(k) = Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1) / (n-1)! > 0` for `1 ≤ k ≤ n - 1`. -/
theorem fI_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : 0 < PoleSum.fI k n := by
  rw [fI_eq_gsum]
  exact div_pos (gsum_pos hk hkn) (by positivity)

/-- `PoleSum.fI k n` and `ContourIdentity.density n k` are the same number. -/
theorem fI_eq_density (k n : ℕ) : PoleSum.fI k n = ContourIdentity.density n k := by
  unfold PoleSum.fI ContourIdentity.density
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_sub hi.le]

theorem density_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    0 < ContourIdentity.density n k := by
  rw [← fI_eq_density]
  exact fI_pos hk hkn

/-- Line 157 with `PoleSum.fI`: `∫ K(σ+iy) dy = 2π f_I(k)`. -/
theorem integral_kernel_fI {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) =
      2 * (Real.pi : ℂ) * (PoleSum.fI k n : ℂ) := by
  rw [(ContourIdentity.integral_kernel hk hkn hσl hσr).2, fI_eq_density]
  push_cast
  ring

/-! ## (6) The normalized form (line 161 as printed) -/

/-- **(6)** `C_pole(z) = ∫ K(σ+iy) T(z(σ+iy)/n) dy / (2π f_I(k))` for every `σ` in the pole gap
and every complex `z`. -/
theorem Cpole_eq_integral {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (z : ℂ) :
    PoleSum.Cpole k n z =
      (∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) *
          Tpoly k n (z * ((σ : ℂ) + y * I) / n)) /
        (2 * (Real.pi : ℂ) * (PoleSum.fI k n : ℂ)) := by
  rw [(kernel_integral hk hkn hσl hσr z).2, PoleSum.Cpole]
  have hf : (PoleSum.fI k n : ℂ) ≠ 0 := by exact_mod_cast (fI_pos hk hkn).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfac : ((n - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- **(6)** `PoleSum.pole_sum_normalized` (`a > 0`) without the hypothesis `f_I(k) ≠ 0`. -/
theorem pole_sum_normalized' {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {a : ℝ} (ha : 0 < a) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n * ((n - 1)! : ℂ) *
        (PoleSum.fI k n : ℂ) * ∑' l : ℤ, PoleSum.Cpole k n (PoleSum.zpole a l) /
          PoleSum.zpole a l ^ n :=
  PoleSum.pole_sum_normalized hk hkn ha (fI_pos hk hkn).ne'

/-- **(6)** `PoleSum.pole_sum_normalized_real` (every real `a`) without the hypothesis
`f_I(k) ≠ 0`. -/
theorem pole_sum_normalized_real' {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n * ((n - 1)! : ℂ) *
        (PoleSum.fI k n : ℂ) * ∑' l : ℤ, PoleSum.Cpole k n (PoleSum.zpole a l) /
          PoleSum.zpole a l ^ n :=
  PoleSum.pole_sum_normalized_real hk hkn a (fI_pos hk hkn).ne'

/-- **(6)** `PoleSum.Cpole_zero` without the hypotheses `2 ≤ n` and `f_I(k) ≠ 0`. -/
theorem Cpole_zero' {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) : PoleSum.Cpole k n 0 = 1 :=
  PoleSum.Cpole_zero (by omega) (fI_pos hk hkn).ne'

/-- **(6)** Lines 135 and 161 together: for every real `a` and every `σ` in the pole gap,
`H(-e^(-a)) = -e^a (1+e^(-a))^n (n-1)! f_I(k) Σ_l [∫ K(σ+iy) T(z_l(σ+iy)/n) dy / (2π f_I(k))] / z_l^n`.
-/
theorem pole_sum_integral_real {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n * ((n - 1)! : ℂ) *
        (PoleSum.fI k n : ℂ) * ∑' l : ℤ,
          ((∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) *
              Tpoly k n (PoleSum.zpole a l * ((σ : ℂ) + y * I) / n)) /
            (2 * (Real.pi : ℂ) * (PoleSum.fI k n : ℂ))) / PoleSum.zpole a l ^ n := by
  rw [pole_sum_normalized_real' hk hkn a]
  congr 2
  funext l
  rw [Cpole_eq_integral hk hkn hσl hσr]

/-! ## The theorems at concrete numbers -/

/-- At `(k, n) = (2, 4)`: `F(X) = (X - 1) X (X + 1) = X^3 - X`. -/
theorem Fpoly_two_four : Fpoly 2 4 = X ^ 3 - X := by
  rw [Fpoly, show Icc 1 (4 - 1) = {1, 2, 3} by decide, prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  norm_num
  ring

-- (1) at `(k, n) = (3, 7)`, as a polynomial identity, and at `(2, 4)` evaluated:
-- `P(2) = E(1) = C(5,3) - 4 C(3,3) = 6`.
example := Ppoly_eq_sum (k := 3) (n := 7) (by norm_num)

example : (PoleSum.Ppoly 2 4).eval 2 = 6 := by
  rw [Ppoly_eval_eq_sum (by norm_num), Fpoly_two_four]
  simp [sum_range_succ]
  norm_num

-- (2) at `(k, n) = (2, 4)`, `s = 3`: `[u^3]P = (1/6)(2^3 - 4) = 2/3` (`P(u) = (2u^3 + u)/3`).
example : (PoleSum.Ppoly 2 4).coeff 3 = 2 / 3 := by
  rw [Ppoly_coeff (by norm_num), Fpoly_two_four]
  simp [sum_range_succ, coeff_X]
  norm_num

-- (3) `T_0 = 1`, and at `(k, n) = (2, 4)`: `T_2 = 1! [X^1]F / 3! = -1/6`; the `Q` formula.
example : Tcoef 5 11 0 = 1 := Tcoef_zero 5 11

example : Tcoef 2 4 2 = -1 / 6 := by
  rw [Tcoef, Fpoly_two_four]
  simp [coeff_X, Nat.factorial]

example : Tcoef 3 7 6 = 0 := Tcoef_last (by norm_num) (by norm_num)

example := Qpoly_eval_Tcoef (k := 3) (n := 7) (by norm_num) (1 + I)

-- (4) at `(k, n) = (2, 4)`, `σ = 1` (gap `(-2, 2)`), `z = i`; and at `(3, 7)`, `σ = -1`
-- (gap `(-7/4, 7/3)`).
example := kernel_integral (k := 2) (n := 4) (σ := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) I

example := kernel_integral (k := 3) (n := 7) (σ := -1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (2 - I)

-- (5) the recurrence at `(n, k) = (6, 3)`, `g(2,1) = 1`, and `f_I(3) > 0` at `n = 7`
-- (`= 151/360`, `PoleSum.fI_three_seven`).
example : gsum 7 3 = 3 * gsum 6 3 + 4 * gsum 6 2 := by
  rw [g_rec (by norm_num) (by norm_num)]
  norm_num

example : gsum 2 1 = 1 := gsum_one 2

example : 0 < PoleSum.fI 3 7 := fI_pos (by norm_num) (by norm_num)

example : 0 < PoleSum.fI 1 2 := fI_pos (by norm_num) (by norm_num)

example : 0 < PoleSum.fI 6 7 := fI_pos (by norm_num) (by norm_num)

-- (6) at `(k, n) = (3, 7)`, `σ = 1`, `z = 2 + i`; the pole sums at `a = 1` and `a = -2`;
-- `C_pole(0) = 1` at `(2, 5)`; the integral form at `a = 0`, `σ = 0`.
example := Cpole_eq_integral (k := 3) (n := 7) (σ := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (2 + I)

example := pole_sum_normalized' (k := 3) (n := 7) (by norm_num) (by norm_num) (a := 1) one_pos

example := pole_sum_normalized_real' (k := 2) (n := 5) (by norm_num) (by norm_num) (-2)

example : PoleSum.Cpole 2 5 0 = 1 := Cpole_zero' (by norm_num) (by norm_num)

example := pole_sum_integral_real (k := 3) (n := 7) (by norm_num) (by norm_num) 0 (σ := 0)
  (by norm_num) (by norm_num)

example := integral_kernel_fI (k := 2) (n := 4) (σ := -1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

end Hypersimplex.PolePoly

#print axioms Hypersimplex.PolePoly.Fpoly_eq
#print axioms Hypersimplex.PolePoly.Fpoly_coeff_top
#print axioms Hypersimplex.PolePoly.Fpoly_coeff_zero
#print axioms Hypersimplex.PolePoly.Ppoly_eq_sum
#print axioms Hypersimplex.PolePoly.Ppoly_eval_eq_sum
#print axioms Hypersimplex.PolePoly.Ppoly_coeff
#print axioms Hypersimplex.PolePoly.Tcoef_zero
#print axioms Hypersimplex.PolePoly.Tcoef_last
#print axioms Hypersimplex.PolePoly.Qpoly_eval_Tcoef
#print axioms Hypersimplex.PolePoly.n_mul_sum_eq
#print axioms Hypersimplex.PolePoly.kernel_integral
#print axioms Hypersimplex.PolePoly.gsum_succ_succ
#print axioms Hypersimplex.PolePoly.g_rec
#print axioms Hypersimplex.PolePoly.gsum_props
#print axioms Hypersimplex.PolePoly.gsum_pos
#print axioms Hypersimplex.PolePoly.fI_pos
#print axioms Hypersimplex.PolePoly.fI_eq_density
#print axioms Hypersimplex.PolePoly.density_pos
#print axioms Hypersimplex.PolePoly.integral_kernel_fI
#print axioms Hypersimplex.PolePoly.Cpole_eq_integral
#print axioms Hypersimplex.PolePoly.pole_sum_normalized'
#print axioms Hypersimplex.PolePoly.pole_sum_normalized_real'
#print axioms Hypersimplex.PolePoly.Cpole_zero'
#print axioms Hypersimplex.PolePoly.pole_sum_integral_real
#print axioms Hypersimplex.PolePoly.Fpoly_two_four
