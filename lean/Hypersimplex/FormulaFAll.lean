import Mathlib
import Hypersimplex.RootFilter
import Hypersimplex.Criterion
import Hypersimplex.GridSign

/-!
# Formula (F) for every positive `x`

This file proves formula (F) of `PROOF-6.md`, chapter 1, lines 50 to 60,
for every real `x > 0`, not only for `0 < x < 1`. Line 60 says "analytic continuation from 0<x<1
gives all negative arguments"; this file is that step. It is needed because the grid points
`x_j = r_j ^ k` equal `1` at a central tie and exceed `1` on the reversed half of the grid, where
the series `Σ_t E(t) (-x)^t` of `RootFilter.formulaF` diverges.

* `rootSum k n x` is the root expression of (F), written exactly as in `RootFilter.formulaF`:
  `Σ_{q<k} (-1)^q C(n,q)/(k-q) Σ_{v^(k-q) = -x} v^q/(1-v)^n`.
* `rootSum_eq` (main theorem): let `1 ≤ k ≤ n` and let `H` be a real polynomial with
  `Σ_t E(t)(-x)^t = H(-x)/(1+x)^n` for every `0 < x < 1`. Then
  `rootSum k n x = H(-x)/(1+x)^n` for every real `x > 0`. Corollaries: `rootSum_eq_S` (the same
  with `Criterion.S`), `rootSum_im_eq_zero` and `rootSum_isReal` (the root expression is real),
  `rootSum_one` (the tie `x = 1`), `rootSum_grid` (every grid point `x_j = r_j ^ k`).
* Priority items of the unit, proved on the way:
  (a) `nthRootsFinset_neg_pow`: for `l ≥ 1`, `l ∣ L` and `s > 0`, the solutions of `v^l = -s^L`
  are `s^(L/l) ζ` with `ζ^l = -1` (general form `nthRootsFinset_pow_mul`);
  (b) `rootSum_pow_eq`: if every `l ≤ k` divides `L`, then `rootSum k n (s^L)` equals the explicit
  expression `rootSumS k n L s`, a finite sum of terms `(s^(L/l) ζ)^q / (1 - s^(L/l) ζ)^n` with `ζ`
  running over the fixed finite set `{ζ : ζ^l = -1}`; its denominators never vanish for `s > 0`
  (`one_sub_ofReal_mul_ne_zero`).
* Example `(k, n) = (2, 4)`, `H = (1 + X)^2`: `tsum_two_four` proves the hypothesis of the main
  theorem for this `H` (from `RootFilter.formulaF` and the direct evaluation `rootSum_two_four`),
  and the main theorem then gives `rootSum 2 4 1 = 0` at the tie and `rootSum 2 4 3 = 1/64`.

Route. As suggested, substitute `x = s^L` with `L = k!`. Instead of clearing denominators and
counting the roots of a polynomial, the proof uses the identity theorem for real-analytic functions
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`): `s ↦ rootSumS k n L s` and
`s ↦ H(-s^L)/(1+s^L)^n` are analytic on `(0, ∞)` (rational functions whose denominators do not
vanish there), they agree on `(0, 1)` by `RootFilter.formulaF` and the hypothesis on `H`, and
`(0, ∞)` is connected. For `x > 0` put `s = x^(1/L) > 0`.
-/

namespace Hypersimplex.FormulaFAll

open Hypersimplex Polynomial Finset Filter Topology

/-- The root expression of formula (F) (PROOF-6 lines 53-54), written exactly as the left side of
`RootFilter.formulaF`:
`Σ_{q<k} (-1)^q C(n,q)/(k-q) Σ_{v^(k-q) = -x} v^q/(1-v)^n`. -/
noncomputable def rootSum (k n : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n

/-! ## (a) The roots of `v^l = -s^L` -/

/-- (a), general form: for `l ≥ 1` and `a ≠ 0`, the solutions of `v^l = a^l y` are `a ζ` with
`ζ^l = y`. -/
theorem nthRootsFinset_pow_mul {l : ℕ} (hl : 1 ≤ l) {a : ℂ} (ha : a ≠ 0) (y : ℂ) :
    nthRootsFinset l (a ^ l * y) = (nthRootsFinset l y).image (fun ζ => a * ζ) := by
  classical
  ext v
  simp only [mem_image, mem_nthRootsFinset (show 0 < l by omega)]
  constructor
  · intro hv
    refine ⟨v / a, ?_, ?_⟩
    · rw [div_pow, hv]; field_simp
    · field_simp
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mul_pow, hζ]

/-- (a) For `l ≥ 1`, `l ∣ L` and real `s > 0`: the solutions of `v^l = -s^L` are the numbers
`s^(L/l) ζ` with `ζ^l = -1`. -/
theorem nthRootsFinset_neg_pow {l L : ℕ} (hl : 1 ≤ l) (hlL : l ∣ L) {s : ℝ} (hs : 0 < s) :
    nthRootsFinset l (-((s ^ L : ℝ) : ℂ)) =
      (nthRootsFinset l (-1 : ℂ)).image (fun ζ => ((s ^ (L / l) : ℝ) : ℂ) * ζ) := by
  have ha : ((s ^ (L / l) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hs _).ne'
  rw [← nthRootsFinset_pow_mul hl ha]
  congr 1
  push_cast
  rw [← pow_mul, Nat.div_mul_cancel hlL]
  ring

/-- (a), summed: a sum over the solutions of `v^l = -s^L` is the sum over `ζ^l = -1` of the
values at `s^(L/l) ζ` (the map `ζ ↦ s^(L/l) ζ` is injective). -/
theorem sum_nthRootsFinset_neg_pow {l L : ℕ} (hl : 1 ≤ l) (hlL : l ∣ L) {s : ℝ} (hs : 0 < s)
    (f : ℂ → ℂ) :
    ∑ v ∈ nthRootsFinset l (-((s ^ L : ℝ) : ℂ)), f v =
      ∑ ζ ∈ nthRootsFinset l (-1 : ℂ), f (((s ^ (L / l) : ℝ) : ℂ) * ζ) := by
  classical
  rw [nthRootsFinset_neg_pow hl hlL hs, sum_image]
  intro a _ b _ hab
  exact mul_left_cancel₀ (by exact_mod_cast (pow_pos hs _).ne') hab

/-! ## (b) `s ↦ rootSum k n (s^L)` as an explicit rational expression in `s` -/

/-- The explicit expression in `s`: the roots of `v^(k-q) = -s^L` are written as
`s^(L/(k-q)) ζ` with `ζ` running over the fixed finite set `{ζ : ζ^(k-q) = -1}`. -/
noncomputable def rootSumS (k n L : ℕ) (s : ℝ) : ℂ :=
  ∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    ∑ ζ ∈ nthRootsFinset (k - q) (-1 : ℂ),
      ((s : ℂ) ^ (L / (k - q)) * ζ) ^ q / (1 - (s : ℂ) ^ (L / (k - q)) * ζ) ^ n

/-- (b) If every `1 ≤ l ≤ k` divides `L` (for example `L = k!`), then for `s > 0`,
`rootSum k n (s^L) = rootSumS k n L s`. -/
theorem rootSum_pow_eq {k n L : ℕ} (hL : ∀ l, 1 ≤ l → l ≤ k → l ∣ L) {s : ℝ} (hs : 0 < s) :
    rootSum k n (s ^ L) = rootSumS k n L s := by
  unfold rootSum rootSumS
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  congr 1
  rw [sum_nthRootsFinset_neg_pow (by omega) (hL _ (by omega) (by omega)) hs]
  push_cast
  rfl

/-- The denominators do not vanish: if `ζ^l = -1` and `t > 0` is real, then `1 - t ζ ≠ 0`
(otherwise `ζ = 1/t` would be a positive real with `ζ^l = -1`). -/
theorem one_sub_ofReal_mul_ne_zero {l : ℕ} {ζ : ℂ} (hζ : ζ ^ l = -1) {t : ℝ} (ht : 0 < t) :
    1 - (t : ℂ) * ζ ≠ 0 := by
  intro h
  have h1 : (t : ℂ) * ζ = 1 := by linear_combination -h
  have h2 : ((t : ℂ) * ζ) ^ l = 1 := by rw [h1, one_pow]
  rw [mul_pow, hζ] at h2
  have h3 : ((t ^ l : ℝ) : ℂ) = -1 := by push_cast; linear_combination -h2
  have h4 : t ^ l = -1 := by exact_mod_cast h3
  have := pow_pos ht l
  linarith

/-- The real-to-complex embedding is real-analytic. -/
theorem analyticAt_ofReal (s : ℝ) : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) s :=
  Complex.ofRealCLM.analyticAt s

/-- (b) The explicit expression is real-analytic on `(0, ∞)`: a rational function of `s` whose
denominators `(1 - s^(L/l) ζ)^n` do not vanish there. -/
theorem rootSumS_analyticOnNhd (k n L : ℕ) :
    AnalyticOnNhd ℝ (rootSumS k n L) (Set.Ioi 0) := by
  intro s hs
  have hs : 0 < s := hs
  unfold rootSumS
  apply Finset.analyticAt_fun_sum
  intro q hq
  rw [mem_range] at hq
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro ζ hζ
  rw [mem_nthRootsFinset (show 0 < k - q by omega)] at hζ
  have hof := analyticAt_ofReal s
  apply AnalyticAt.fun_div
  · fun_prop
  · fun_prop
  · apply pow_ne_zero
    have := one_sub_ofReal_mul_ne_zero hζ (pow_pos hs (L / (k - q)))
    push_cast at this
    exact this

/-- The right side of (F) after the substitution `x = s^L`. -/
noncomputable def rhsS (H : ℝ[X]) (n L : ℕ) (s : ℝ) : ℂ :=
  ((H.eval (-(s ^ L)) / (1 + s ^ L) ^ n : ℝ) : ℂ)

/-- The right side is real-analytic on `(0, ∞)`. -/
theorem rhsS_analyticOnNhd (H : ℝ[X]) (n L : ℕ) :
    AnalyticOnNhd ℝ (rhsS H n L) (Set.Ioi 0) := by
  intro s hs
  have hs : 0 < s := hs
  have hf : AnalyticAt ℝ (fun s : ℝ => -(s ^ L)) s := by fun_prop
  have h1 : AnalyticAt ℝ (fun s : ℝ => H.eval (-(s ^ L))) s :=
    AnalyticAt.comp (g := fun y : ℝ => H.eval y) (f := fun s : ℝ => -(s ^ L))
      (AnalyticOnNhd.eval_polynomial H (-(s ^ L)) (Set.mem_univ _)) hf
  have h2 : AnalyticAt ℝ (fun s : ℝ => H.eval (-(s ^ L)) / (1 + s ^ L) ^ n) s :=
    h1.fun_div (by fun_prop) (by positivity)
  exact (Complex.ofRealCLM.analyticAt _).comp h2

/-! ## (c) The main theorem: formula (F) for every `x > 0` -/

/-- **Formula (F) for every positive `x`** (PROOF-6 lines 50-60). Let `1 ≤ k ≤ n` and let `H` be a
real polynomial with `Σ_t E(t)(-x)^t = H(-x)/(1+x)^n` for every `0 < x < 1`. Then for every real
`x > 0` the root expression of (F) equals `H(-x)/(1+x)^n`. -/
theorem rootSum_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n)
    {x : ℝ} (hx : 0 < x) :
    rootSum k n x = ((H.eval (-x) / (1 + x) ^ n : ℝ) : ℂ) := by
  set L := k.factorial with hLdef
  have hL0 : L ≠ 0 := Nat.factorial_ne_zero k
  have hLdvd : ∀ l, 1 ≤ l → l ≤ k → l ∣ L := fun l h1 h2 => Nat.dvd_factorial h1 h2
  -- agreement on `(0, 1)`, from `RootFilter.formulaF` and the hypothesis on `H`
  have hagree : ∀ s : ℝ, 0 < s → s < 1 → rootSumS k n L s = rhsS H n L s := by
    intro s hs0 hs1
    rw [← rootSum_pow_eq hLdvd hs0]
    have hx0 : 0 < s ^ L := pow_pos hs0 L
    have hx1 : s ^ L < 1 := pow_lt_one₀ hs0.le hs1 hL0
    rw [rootSum, (formulaF hk hkn hx0 hx1).2, hH _ hx0 hx1]
    rfl
  -- identity theorem on the connected set `(0, ∞)`
  have hEq : Set.EqOn (rootSumS k n L) (rhsS H n L) (Set.Ioi 0) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (rootSumS_analyticOnNhd k n L)
      (rhsS_analyticOnNhd H n L) isPreconnected_Ioi (z₀ := 1 / 2) (by norm_num)
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    exact hagree s hs.1 hs.2
  -- back to `x` with `s = x^(1/L)`
  set s := x ^ ((L : ℝ)⁻¹) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx _
  have hsL : s ^ L = x := Real.rpow_inv_natCast_pow hx.le hL0
  have := hEq (show s ∈ Set.Ioi 0 from hs0)
  rw [← rootSum_pow_eq hLdvd hs0, hsL] at this
  rw [this, rhsS, hsL]

/-- The main theorem in the notation of `Criterion`: `rootSum k n x = S(x)` for every `x > 0`. -/
theorem rootSum_eq_S {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n)
    {x : ℝ} (hx : 0 < x) :
    rootSum k n x = ((Criterion.S H n x : ℝ) : ℂ) :=
  rootSum_eq hk hkn H hH hx

/-- The root expression of (F) is real for every `x > 0`: its imaginary part vanishes. -/
theorem rootSum_im_eq_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n)
    {x : ℝ} (hx : 0 < x) :
    (rootSum k n x).im = 0 := by
  rw [rootSum_eq hk hkn H hH hx]
  exact Complex.ofReal_im _

/-- The root expression of (F) is real for every `x > 0`: it is the cast of a real number. -/
theorem rootSum_isReal {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n)
    {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, rootSum k n x = r :=
  ⟨_, rootSum_eq hk hkn H hH hx⟩

/-- The tie `x = 1`: `rootSum k n 1 = H(-1)/2^n`. -/
theorem rootSum_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n) :
    rootSum k n 1 = ((H.eval (-1) / 2 ^ n : ℝ) : ℂ) := by
  rw [rootSum_eq hk hkn H hH one_pos]
  norm_num

/-- Every grid point: for `1 ≤ j` and `j k + n < n k` (the hypothesis of `GridSign.gridR_pos`),
the root expression at `x_j = r_j^k` equals `S(x_j)`. -/
theorem rootSum_grid {k n j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (H : ℝ[X])
    (hH : ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = H.eval (-x) / (1 + x) ^ n)
    (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    rootSum k n (gridR k n j ^ k) = ((Criterion.S H n (gridR k n j ^ k) : ℝ) : ℂ) :=
  rootSum_eq_S hk hkn H hH (pow_pos (gridR_pos hj hjk) k)

/-! ## The example `(k, n) = (2, 4)`, `H = (1 + X)^2` -/

/-- The two square roots of `-1`. -/
theorem nthRootsFinset_two_neg_one : nthRootsFinset 2 (-1 : ℂ) = {Complex.I, -Complex.I} := by
  ext v
  rw [mem_nthRootsFinset (by norm_num), mem_insert, mem_singleton,
    show (-1 : ℂ) = Complex.I ^ 2 by rw [Complex.I_sq]]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- The only solution of `v^1 = y` is `y`. -/
theorem nthRootsFinset_one_eq (y : ℂ) : nthRootsFinset 1 y = {y} := by
  ext v
  rw [mem_nthRootsFinset (by norm_num), mem_singleton, pow_one]

/-- Direct evaluation at `(k, n) = (2, 4)`: for `x > 0` the roots are `± i √x` and `-x`, and
`rootSum 2 4 x = (1-x)^2/(1+x)^4`. -/
theorem rootSum_two_four {x : ℝ} (hx : 0 < x) :
    rootSum 2 4 x = (((1 - x) ^ 2 / (1 + x) ^ 4 : ℝ) : ℂ) := by
  set w : ℝ := Real.sqrt x with hwdef
  have hw : 0 < w := Real.sqrt_pos.2 hx
  have hwx : w ^ 2 = x := Real.sq_sqrt hx.le
  set a : ℂ := (w : ℂ) * Complex.I with hadef
  have hroots : nthRootsFinset 2 (-(x : ℂ)) = {a, -a} := by
    rw [show (-(x : ℂ)) = (w : ℂ) ^ 2 * (-1) by rw [← hwx]; push_cast; ring,
      nthRootsFinset_pow_mul (by norm_num) (by exact_mod_cast hw.ne'), nthRootsFinset_two_neg_one]
    simp [hadef]
  have hane : a ≠ -a := by
    intro h
    have : a = 0 := by linear_combination h / 2
    rw [hadef] at this
    simp [hw.ne'] at this
  have h1 : 1 - a ≠ 0 := one_sub_ofReal_mul_ne_zero (l := 2) Complex.I_sq hw
  have h2 : 1 + a ≠ 0 := by
    have := one_sub_ofReal_mul_ne_zero (l := 2) (ζ := -Complex.I) (by rw [neg_sq, Complex.I_sq]) hw
    intro h
    apply this
    rw [hadef] at h
    linear_combination h
  have hxa : (x : ℂ) = -a ^ 2 := by
    rw [hadef, mul_pow, Complex.I_sq, ← hwx]; push_cast; ring
  rw [rootSum, sum_range_succ, sum_range_succ, sum_range_zero]
  norm_num
  rw [hroots, nthRootsFinset_one_eq, sum_pair hane, sum_singleton,
    hxa, show (1 : ℂ) - -a = 1 + a by ring, show (1 : ℂ) - - -a ^ 2 = (1 - a) * (1 + a) by ring,
    show (1 : ℂ) + -a ^ 2 = (1 - a) * (1 + a) by ring]
  field_simp
  ring

/-- The hypothesis of the main theorem holds at `(k, n) = (2, 4)` with `H = (1 + X)^2`:
`Σ_t E(t)(-x)^t = (1-x)^2/(1+x)^4` for `0 < x < 1` (from `RootFilter.formulaF` and
`rootSum_two_four`). -/
theorem tsum_two_four {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' t : ℕ, (E 2 4 t : ℝ) * (-x) ^ t = ((1 + X) ^ 2 : ℝ[X]).eval (-x) / (1 + x) ^ 4 := by
  have h := (formulaF (k := 2) (n := 4) (by norm_num) (by norm_num) hx0 hx1).2
  have h2 := rootSum_two_four hx0
  rw [rootSum] at h2
  rw [h2] at h
  have h3 : ((1 - x) ^ 2 / (1 + x) ^ 4 : ℝ) = ∑' t : ℕ, (E 2 4 t : ℝ) * (-x) ^ t := by
    exact_mod_cast h
  rw [← h3]
  simp only [eval_pow, eval_add, eval_one, eval_X]
  ring

/-! ## Each main theorem at concrete numbers -/

/-- (a) at `l = 2`, `L = 6`, `s = 3`: the square roots of `-3^6` are `3^3 ζ` with `ζ^2 = -1`. -/
example : nthRootsFinset 2 (-(((3 : ℝ) ^ 6 : ℝ) : ℂ)) =
    (nthRootsFinset 2 (-1 : ℂ)).image (fun ζ => (((3 : ℝ) ^ (6 / 2) : ℝ) : ℂ) * ζ) :=
  nthRootsFinset_neg_pow (by norm_num) (by norm_num) (by norm_num)

/-- (b) at `k = 2`, `n = 4`, `L = 2`, `s = 1/2`. -/
example : rootSum 2 4 ((1 / 2 : ℝ) ^ 2) = rootSumS 2 4 2 (1 / 2) :=
  rootSum_pow_eq (fun l h1 h2 => by interval_cases l <;> norm_num) (by norm_num)

/-- Main theorem at `(k, n) = (2, 4)`, `H = (1 + X)^2`, at the tie `x = 1`: `rootSum 2 4 1 = 0`. -/
example : rootSum 2 4 1 = 0 := by
  rw [rootSum_eq (by norm_num) (by norm_num) ((1 + X) ^ 2) (fun x h0 h1 => tsum_two_four h0 h1)
    one_pos]
  norm_num

/-- Main theorem at `(k, n) = (2, 4)`, `H = (1 + X)^2`, beyond the disk: `rootSum 2 4 3 = 1/64`. -/
example : rootSum 2 4 3 = 1 / 64 := by
  rw [rootSum_eq (by norm_num) (by norm_num) ((1 + X) ^ 2) (fun x h0 h1 => tsum_two_four h0 h1)
    (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- `rootSum_eq_S` at `(2, 4)`, `x = 2`. -/
example : rootSum 2 4 2 = ((Criterion.S ((1 + X) ^ 2) 4 2 : ℝ) : ℂ) :=
  rootSum_eq_S (by norm_num) (by norm_num) _ (fun x h0 h1 => tsum_two_four h0 h1) (by norm_num)

/-- `rootSum_im_eq_zero` at `(2, 4)`, `x = 5`. -/
example : (rootSum 2 4 5).im = 0 :=
  rootSum_im_eq_zero (by norm_num) (by norm_num) ((1 + X) ^ 2)
    (fun x h0 h1 => tsum_two_four h0 h1) (by norm_num)

/-- `rootSum_isReal` at `(2, 4)`, `x = 7`. -/
example : ∃ r : ℝ, rootSum 2 4 7 = r :=
  rootSum_isReal (by norm_num) (by norm_num) ((1 + X) ^ 2)
    (fun x h0 h1 => tsum_two_four h0 h1) (by norm_num)

/-- `rootSum_one` at `(2, 4)`: `rootSum 2 4 1 = H(-1)/2^4` with `H = (1 + X)^2`. -/
example : rootSum 2 4 1 = ((((1 + X) ^ 2 : ℝ[X]).eval (-1) / 2 ^ 4 : ℝ) : ℂ) :=
  rootSum_one (by norm_num) (by norm_num) _ (fun x h0 h1 => tsum_two_four h0 h1)

/-- `rootSum_grid` at `(k, n, j) = (2, 4, 1)` (here `x_1 = r_1^2 = 1`, the tie). -/
example : rootSum 2 4 (gridR 2 4 1 ^ 2) =
    ((Criterion.S ((1 + X) ^ 2) 4 (gridR 2 4 1 ^ 2) : ℝ) : ℂ) :=
  rootSum_grid (by norm_num) (by norm_num) _ (fun x h0 h1 => tsum_two_four h0 h1) le_rfl
    (by norm_num)

/-- The two analyticity statements at concrete numbers. -/
example : AnalyticOnNhd ℝ (rootSumS 3 7 6) (Set.Ioi 0) := rootSumS_analyticOnNhd 3 7 6

example : AnalyticOnNhd ℝ (rhsS ((1 + X) ^ 2) 4 2) (Set.Ioi 0) := rhsS_analyticOnNhd _ 4 2

end Hypersimplex.FormulaFAll

#print axioms Hypersimplex.FormulaFAll.nthRootsFinset_pow_mul
#print axioms Hypersimplex.FormulaFAll.nthRootsFinset_neg_pow
#print axioms Hypersimplex.FormulaFAll.sum_nthRootsFinset_neg_pow
#print axioms Hypersimplex.FormulaFAll.rootSum_pow_eq
#print axioms Hypersimplex.FormulaFAll.one_sub_ofReal_mul_ne_zero
#print axioms Hypersimplex.FormulaFAll.rootSumS_analyticOnNhd
#print axioms Hypersimplex.FormulaFAll.rhsS_analyticOnNhd
#print axioms Hypersimplex.FormulaFAll.rootSum_eq
#print axioms Hypersimplex.FormulaFAll.rootSum_eq_S
#print axioms Hypersimplex.FormulaFAll.rootSum_im_eq_zero
#print axioms Hypersimplex.FormulaFAll.rootSum_isReal
#print axioms Hypersimplex.FormulaFAll.rootSum_one
#print axioms Hypersimplex.FormulaFAll.rootSum_grid
#print axioms Hypersimplex.FormulaFAll.rootSum_two_four
#print axioms Hypersimplex.FormulaFAll.tsum_two_four
