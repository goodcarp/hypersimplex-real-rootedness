import Mathlib
import Hypersimplex.RootFilter
import Hypersimplex.FormulaFAll
import Hypersimplex.GridSign
import Hypersimplex.Reversal
import Hypersimplex.Assembly
import Hypersimplex.Main
import Hypersimplex.Ownership

/-!
# The signed-section identities of chapter 5

This file proves the exact algebra of chapter 5 of `PROOF-6.md`
("Signed binomial section differences"), lines 837 to 861, and the step from the chapter's normalized signed sum to the sign condition (G) at a grid
node. No analytic estimate and no interval certificate is formalized here: only
the identities between the chapter's quantities and the sign condition.

Setting: naturals `k`, `n`, a real `w`, and `x = exp(-k w)`. Wave `h` has the parameter
`ξ_h = w + i(2h+1)π/k` (`xi`). Section `q < k` of formula (F) has the `k - q` roots
`v_(q,h) = exp(-(k w + i(2h+1)π)/(k-q)) = exp(-ξ_h/(1 - q/k))`, `h < k - q` (`vroot`).

* The roots (`nthRootsFinset_eq_image_root`): the solutions of `v^(k-q) = -x` are exactly the
  `k - q` distinct numbers `v_(q,h)`, `h < k - q`. (FormulaFAll and RootFilter sum over
  `nthRootsFinset (k-q) (-x)`; this file identifies that finset with the wave indexing.)
* (2) THE BINOMIAL RESUMMATION, lines 852 to 861 (`binomial_resummation`): for every
  `F : ℕ → ℂ`, every `n` and every `p ≠ 1`,
  `Σ_{q≤n} C(n,q)(-p)^q F(q) = (1-p)^n Σ_{ord≤n} C(n,ord)(-p/(1-p))^ord Δ^ord F(0)`, with
  `Δ` Mathlib's forward difference `fwdDiff 1`. The form `binomial_resummation_all` holds for
  every `p` (including `p = 1`, `binomial_resummation_one`).
* (1) THE QUOTIENT, lines 837 to 846 (`section_quotient`, forward, `η = 1`; and
  `section_quotient_rev`, reversed, `η = c - 1`): with `f(z) = z/(1 - e^{-z})`, `f(0) = 1`
  (`fS`) and `y = q/k`, the term `(1/(k-q)) v^q/(1-v)^n` of section `q`, wave `h`, is the zero
  section term `T0_h = (1/k)/(1 - e^{-ξ_h})^n` times
  `G_h(q) = (1-y)^(n-1) exp(-k ξ_h y/(1-y)) (f(ξ_h/(1-y))/f(ξ_h))^n`, which is `exp(L_s(y))`
  written without logarithms. The reversed form does the same for `(1/(k-q)) v^(n-q)/(1-v)^n`.
* (3) THE REGROUPING BY WAVE (`regroup_by_wave`, `regroup_by_wave_padded`,
  `S_regroup_by_wave`, reversed `regroup_by_wave_rev`): the root expression of (F) at
  `x = e^{-kw}` equals `Σ_{h<k} T0_h Σ_{q<k-h} C(n,q)(-1)^q G_h(q)`, and also
  `Σ_{h<k} T0_h Σ_{q≤n} C(n,q)(-1)^q Gpad_h(q)` with `Gpad_h(q) = 0` for `q ≥ k - h`.
* (4) THE COMBINED FORM (`combined_form`): for any `p_h ∉ {0, 1}`, with
  `F_h(q) = Gpad_h(q)/p_h^q`, `S = Σ_{h<k} T0_h (1-p_h)^n Σ_{ord≤n} C(n,ord)(-p_h/(1-p_h))^ord
  Δ^ord F_h(0)`. The chapter pads at `⌊k/4⌋` instead of `k - h`; `wave_cut_resummation` is the
  same identity for one wave cut at any `Q` (the chapter's `Q = ⌊k/4⌋ + 1`), and
  `rootSum_split_cut` splits (F) into the cut waves plus the large sections `Q ≤ q < k - h`.
* (5) CONJUGATE WAVES, lines 847 to 851 (`conj_root`, `conjugate_waves`, `terminal_im`,
  `sign_margin`, reversed `conjugate_waves_rev`, `sign_margin_rev`): in section `q` the root of
  index `k-q-1-h` is the complex conjugate of the root of index `h`. So the root expression is
  `2 Re Σ_h W_h` plus the real terminal roots, with `W_h` the sum of wave `h` over the sections
  where it is a genuine conjugate pair (`2h+1 < k-q`). "Only `h = 0` uses its sign":
  `σ Re S ≥ 2σ Re W_0 - |σ|(2 Σ_{h≥1} ‖W_h‖ + Σ ‖terminal‖)` for every real `σ`.
* The bridges to (G) at a grid node, `x_j = r_j^k` forward (`w = -log r_j`, `wNode`) and
  `r_j^{-k}` reversed (`w = log r_j`, `wRev`): the zero-section term of wave 0 is real with sign
  `(-1)^j` forward (`T0_wNode`) and `(-1)^(n+j)` reversed (`T0R_wRev`). `signG_of_wave_margin`
  (and `_rev`) turn the margin form of (5) into `Ownership.SignG`, and `Ms_pos_iff_signG` (and
  `Ms_rev_pos_iff_signG`) prove that the normalized signed sum
  `M_s = Re(e^{-i arg T00} Σ_s)/(2|T00| |1 - p_0|^n)` is positive at a
  node exactly when `SignG` holds there, in both orientations, for every `p_0 ≠ 1`.

Every identity holds for every real `w` (the chapter uses `w ≥ 0`), because the denominators never
vanish: `v_(q,h)^(k-q) = -e^{-kw} < 0`, so `v_(q,h) ≠ 1`.
-/

namespace Hypersimplex.SignedBridge

open Finset Polynomial

/-! ## The wave parameter and the roots of section `q` -/

/-- The wave parameter `ξ_h = w + i(2h+1)π/k`. -/
noncomputable def xi (k : ℕ) (w : ℝ) (h : ℕ) : ℂ :=
  (w : ℂ) + (2 * (h : ℂ) + 1) * (Real.pi : ℂ) / (k : ℂ) * Complex.I

/-- The root `v_(q,h) = exp(-(k w + i(2h+1)π)/(k-q))` of section `q`, wave `h`. -/
noncomputable def vroot (k q : ℕ) (w : ℝ) (h : ℕ) : ℂ :=
  Complex.exp (-((k : ℂ) * (w : ℂ) + (2 * (h : ℂ) + 1) * (Real.pi : ℂ) * Complex.I) /
    ((k - q : ℕ) : ℂ))

/-- `f(z) = z/(1 - e^{-z})` with `f(0) = 1`. -/
noncomputable def fS (z : ℂ) : ℂ := if z = 0 then 1 else z / (1 - Complex.exp (-z))

theorem k_mul_xi {k : ℕ} (hk : k ≠ 0) (w : ℝ) (h : ℕ) :
    (k : ℂ) * xi k w h = (k : ℂ) * (w : ℂ) + (2 * (h : ℂ) + 1) * (Real.pi : ℂ) * Complex.I := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  unfold xi
  field_simp

/-- `v_(q,h) = exp(-ξ_h/(1 - q/k))`. -/
theorem root_eq {k q : ℕ} (hq : q < k) (w : ℝ) (h : ℕ) :
    vroot k q w h = Complex.exp (-(xi k w h / (1 - (q : ℂ) / k))) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkq : (k : ℂ) - q ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ q by omega)
  unfold vroot
  congr 1
  rw [← k_mul_xi (show k ≠ 0 by omega), Nat.cast_sub hq.le]
  field_simp

theorem exp_neg_pi_odd (h : ℕ) :
    Complex.exp (-((2 * (h : ℂ) + 1) * (Real.pi : ℂ) * Complex.I)) = -1 := by
  have e : -((2 * (h : ℂ) + 1) * (Real.pi : ℂ) * Complex.I) =
      ((2 * h + 1 : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by
    push_cast; ring
  rw [e, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [show ((-1 : ℂ))⁻¹ = -1 by norm_num]
  exact Odd.neg_one_pow ⟨h, rfl⟩

/-- `v_(q,h)^(k-q) = -x` with `x = exp(-k w)`. -/
theorem root_pow {k q : ℕ} (hq : q < k) (w : ℝ) (h : ℕ) :
    vroot k q w h ^ (k - q) = -((Real.exp (-(k * w)) : ℝ) : ℂ) := by
  have hl : ((k - q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k - q ≠ 0 by omega)
  unfold vroot
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hl, neg_add, Complex.exp_add, exp_neg_pi_odd]
  push_cast
  ring

/-- No root is `1`: `1^(k-q) = 1 ≠ -e^{-kw}`. -/
theorem root_ne_one {k q : ℕ} (hq : q < k) (w : ℝ) (h : ℕ) : vroot k q w h ≠ 1 := by
  intro h1
  have := root_pow hq w h
  rw [h1, one_pow] at this
  have h2 : ((Real.exp (-(k * w)) : ℝ) : ℂ) = -1 := by linear_combination this
  have h3 : Real.exp (-(k * w)) = -1 := by exact_mod_cast h2
  have := Real.exp_pos (-(k * w))
  linarith

/-- The roots of section `q` are pairwise distinct: `h ↦ v_(q,h)` is injective on `h < k - q`. -/
theorem root_injOn (k q : ℕ) (w : ℝ) :
    Set.InjOn (vroot k q w) (range (k - q) : Set ℕ) := by
  intro h1 hh1 h2 hh2 heq
  simp only [coe_range, Set.mem_Iio] at hh1 hh2
  have hl : ((k - q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k - q ≠ 0 by omega)
  unfold vroot at heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have key : ((h2 : ℂ) - h1) * (2 * Real.pi * Complex.I) =
      ((m : ℂ) * ((k - q : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    linear_combination (norm := skip) ((k - q : ℕ) : ℂ) * hm
    field_simp
    ring
  have key2 : ((h2 : ℂ) - h1) = (m : ℂ) * ((k - q : ℕ) : ℂ) :=
    mul_right_cancel₀ Complex.two_pi_I_ne_zero key
  have key3 : ((h2 : ℤ) - h1) = m * ((k - q : ℕ) : ℤ) := by exact_mod_cast key2
  have hdvd : ((k - q : ℕ) : ℤ) ∣ ((h2 : ℤ) - h1) := ⟨m, by rw [key3]; ring⟩
  have habs : |((h2 : ℤ) - h1)| < ((k - q : ℕ) : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- **The roots of section `q`.** For `q < k`, the solutions of `v^(k-q) = -x`, `x = e^{-kw}`, are
exactly the `k - q` numbers `v_(q,h)`, `h < k - q`. -/
theorem nthRootsFinset_eq_image_root {k q : ℕ} (hq : q < k) (w : ℝ) :
    nthRootsFinset (k - q) (-((Real.exp (-(k * w)) : ℝ) : ℂ)) =
      (range (k - q)).image (vroot k q w) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨h, -, rfl⟩ := mem_image.mp hv
    rw [mem_nthRootsFinset (by omega)]
    exact root_pow hq w h
  · have hy : (-((Real.exp (-(k * w)) : ℝ) : ℂ)) ≠ 0 := by
      rw [neg_ne_zero]; exact_mod_cast (Real.exp_pos _).ne'
    rw [card_image_of_injOn (root_injOn k q w), card_range,
      Hypersimplex.card_nthRootsFinset_of_ne_zero (by omega) hy]

/-- A sum over the roots of `v^(k-q) = -e^{-kw}` is the sum over `h < k - q` at `v_(q,h)`. -/
theorem sum_nthRoots_root {k q : ℕ} (hq : q < k) (w : ℝ) (f : ℂ → ℂ) :
    ∑ v ∈ nthRootsFinset (k - q) (-((Real.exp (-(k * w)) : ℝ) : ℂ)), f v =
      ∑ h ∈ range (k - q), f (vroot k q w h) := by
  classical
  rw [nthRootsFinset_eq_image_root hq w, sum_image]
  intro a ha b hb hab
  exact root_injOn k q w (by simpa using ha) (by simpa using hb) hab

theorem exp_neg_xi {k : ℕ} (hk : 0 < k) (w : ℝ) (h : ℕ) :
    Complex.exp (-xi k w h) = vroot k 0 w h := by
  rw [root_eq hk]; simp

theorem one_sub_exp_neg_xi_ne {k : ℕ} (hk : 0 < k) (w : ℝ) (h : ℕ) :
    1 - Complex.exp (-xi k w h) ≠ 0 := by
  rw [exp_neg_xi hk, sub_ne_zero]
  exact (root_ne_one hk w h).symm

theorem xi_ne_zero {k : ℕ} (hk : 0 < k) (w : ℝ) (h : ℕ) : xi k w h ≠ 0 := by
  intro h0
  have := one_sub_exp_neg_xi_ne hk w h
  rw [h0, neg_zero, Complex.exp_zero, sub_self] at this
  exact this rfl

theorem one_sub_y_ne {k q : ℕ} (hq : q < k) : (1 : ℂ) - (q : ℂ) / k ≠ 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkq : (k : ℂ) - q ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ q by omega)
  rw [one_sub_div hk']
  exact div_ne_zero hkq hk'

theorem fS_of_ne {z : ℂ} (hz : z ≠ 0) : fS z = z / (1 - Complex.exp (-z)) := by
  rw [fS, if_neg hz]

/-! ## (2) The binomial resummation (PROOF-6 lines 852 to 861) -/

/-- `Δ^ord F (0)`: the `ord`-th iterated forward difference `F(x+1) - F(x)` (Mathlib's
`fwdDiff 1`) of `F`, at `0`. -/
noncomputable def dF (F : ℕ → ℂ) (ord : ℕ) : ℂ := (fwdDiff (1 : ℕ))^[ord] F 0

/-- Newton's forward formula `F(q) = Σ_{ord ≤ q} C(q,ord) Δ^ord F(0)` (Mathlib's
`shift_eq_sum_fwdDiff_iter`). -/
theorem newton_expand (F : ℕ → ℂ) (q : ℕ) :
    F q = ∑ ord ∈ range (q + 1), (q.choose ord : ℂ) * dF F ord := by
  have := shift_eq_sum_fwdDiff_iter (1 : ℕ) F q 0
  simp only [zero_add, smul_eq_mul, mul_one] at this
  rw [this]
  refine sum_congr rfl fun ord _ => ?_
  rw [nsmul_eq_mul, dF]

theorem newton_expand_le (F : ℕ → ℂ) {q n : ℕ} (hq : q ≤ n) :
    F q = ∑ ord ∈ range (n + 1), (q.choose ord : ℂ) * dF F ord := by
  rw [newton_expand F q]
  apply sum_subset (range_subset_range.mpr (by omega))
  intro ord _ hord
  rw [mem_range, not_lt] at hord
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The inner sum after the interchange:
`Σ_{q≤n} C(n,q) C(q,ord) a^q = C(n,ord) a^ord (1+a)^(n-ord)`. -/
theorem sum_choose_mul_choose_pow {n ord : ℕ} (hord : ord ≤ n) (a : ℂ) :
    ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (q.choose ord : ℂ) * a ^ q =
      (n.choose ord : ℂ) * a ^ ord * (1 + a) ^ (n - ord) := by
  have hsplit : n + 1 = ord + (n - ord + 1) := by omega
  rw [hsplit, sum_range_add]
  have h0 : ∑ q ∈ range ord, (n.choose q : ℂ) * (q.choose ord : ℂ) * a ^ q = 0 := by
    apply sum_eq_zero
    intro q hq
    rw [mem_range] at hq
    rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, mul_zero, zero_mul]
  rw [h0, zero_add, add_comm (1 : ℂ) a, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hc : n.choose (ord + i) * (ord + i).choose ord = n.choose ord * (n - ord).choose i := by
    rw [Nat.choose_mul (by omega)]
    congr 2
    omega
  have hc' : (n.choose (ord + i) : ℂ) * ((ord + i).choose ord : ℂ) =
      (n.choose ord : ℂ) * ((n - ord).choose i : ℂ) := by exact_mod_cast hc
  rw [one_pow, mul_one, pow_add, hc']
  ring

/-- **(2), form valid for every `p`** (including `p = 1`):
`Σ_{q≤n} C(n,q)(-p)^q F(q) = Σ_{ord≤n} C(n,ord)(-p)^ord (1-p)^(n-ord) Δ^ord F(0)`. -/
theorem binomial_resummation_all (F : ℕ → ℂ) (n : ℕ) (p : ℂ) :
    ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-p) ^ q * F q =
      ∑ ord ∈ range (n + 1),
        (n.choose ord : ℂ) * (-p) ^ ord * (1 - p) ^ (n - ord) * dF F ord := by
  have h1 : ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-p) ^ q * F q =
      ∑ q ∈ range (n + 1), ∑ ord ∈ range (n + 1),
        (n.choose q : ℂ) * (q.choose ord : ℂ) * (-p) ^ q * dF F ord := by
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    rw [newton_expand_le F (show q ≤ n by omega), mul_sum]
    refine sum_congr rfl fun ord _ => ?_
    ring
  rw [h1, sum_comm]
  refine sum_congr rfl fun ord hord => ?_
  rw [mem_range] at hord
  rw [← sum_mul, sum_choose_mul_choose_pow (by omega), show (1 : ℂ) + -p = 1 - p by ring]

/-- **(2) THE BINOMIAL RESUMMATION** (PROOF-6 lines 855-856). For every `F : ℕ → ℂ`, every `n`
and every complex `p ≠ 1`:
`Σ_{q=0}^n C(n,q)(-p)^q F(q) = (1-p)^n Σ_{ord=0}^n C(n,ord)(-p/(1-p))^ord (Δ^ord F)(0)`. -/
theorem binomial_resummation (F : ℕ → ℂ) (n : ℕ) {p : ℂ} (hp : p ≠ 1) :
    ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-p) ^ q * F q =
      (1 - p) ^ n * ∑ ord ∈ range (n + 1),
        (n.choose ord : ℂ) * (-p / (1 - p)) ^ ord * dF F ord := by
  have h1p : (1 : ℂ) - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  rw [binomial_resummation_all, mul_sum]
  refine sum_congr rfl fun ord hord => ?_
  rw [mem_range] at hord
  have : (1 - p) ^ n = (1 - p) ^ ord * (1 - p) ^ (n - ord) := by
    rw [← pow_add]; congr 1; omega
  rw [this, div_pow]
  field_simp

/-- (2) at `p = 1`: `Σ_{q≤n} C(n,q)(-1)^q F(q) = (-1)^n Δ^n F(0)`. -/
theorem binomial_resummation_one (F : ℕ → ℂ) (n : ℕ) :
    ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-1) ^ q * F q = (-1) ^ n * dF F n := by
  rw [binomial_resummation_all, sum_range_succ, sum_eq_zero, zero_add]
  · simp
  · intro ord hord
    rw [mem_range] at hord
    rw [sub_self, zero_pow (by omega)]
    ring

/-! ## (1) The quotient of a section by the zero section of the same wave (lines 837-846) -/

/-- **(1) THE QUOTIENT, forward form (`η = 1`).** For `q < k`, `n ≥ 1`, every real `w` and every
wave `h`, with `y = q/k`:
`(1/(k-q)) v_(q,h)^q/(1-v_(q,h))^n = [(1/k)/(1 - e^{-ξ_h})^n] ·
(1-y)^(n-1) exp(-k ξ_h y/(1-y)) (f(ξ_h/(1-y))/f(ξ_h))^n`. -/
theorem section_quotient {k n q : ℕ} (hq : q < k) (hn : 1 ≤ n) (w : ℝ) (h : ℕ) :
    (1 / ((k - q : ℕ) : ℂ)) * vroot k q w h ^ q / (1 - vroot k q w h) ^ n =
      ((1 / (k : ℂ)) / (1 - Complex.exp (-xi k w h)) ^ n) *
        ((1 - (q : ℂ) / k) ^ (n - 1) *
          Complex.exp (-(k : ℂ) * xi k w h * ((q : ℂ) / k) / (1 - (q : ℂ) / k)) *
          (fS (xi k w h / (1 - (q : ℂ) / k)) / fS (xi k w h)) ^ n) := by
  have hk0 : 0 < k := by omega
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hy := one_sub_y_ne hq
  have hxi := xi_ne_zero hk0 w h
  have hE0 := one_sub_exp_neg_xi_ne hk0 w h
  set y : ℂ := (q : ℂ) / k with hydef
  set X := xi k w h with hXdef
  set z := X / (1 - y) with hzdef
  have hz : z ≠ 0 := div_ne_zero hxi hy
  have hroot : vroot k q w h = Complex.exp (-z) := root_eq hq w h
  have hE1 : 1 - Complex.exp (-z) ≠ 0 := by
    rw [← hroot, sub_ne_zero]; exact (root_ne_one hq w h).symm
  have hpow : Complex.exp (-z) ^ q = Complex.exp (-(k : ℂ) * X * y / (1 - y)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hzdef, hydef]
    field_simp
  rw [hroot, hpow, fS_of_ne hz, fS_of_ne hxi, Nat.cast_sub hq.le]
  generalize Complex.exp (-z) = E1 at hE1 ⊢
  generalize Complex.exp (-X) = E0 at hE0 ⊢
  generalize Complex.exp (-(k : ℂ) * X * y / (1 - y)) = P
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hkq' : (k : ℂ) - q = k * (1 - y) := by rw [hydef]; field_simp
  rw [hkq', hzdef]
  clear_value y X z
  generalize 1 - y = A at hy ⊢
  generalize 1 - E1 = B at hE1 ⊢
  generalize 1 - E0 = C at hE0 ⊢
  have hAm : A ^ m ≠ 0 := pow_ne_zero m hy
  have hBm : B ^ m ≠ 0 := pow_ne_zero m hE1
  field_simp
  rw [div_pow, mul_pow, pow_succ A m]
  field_simp

/-- The zero-section term of wave `h` in (F): `T0_h = (1/k)/(1 - e^{-ξ_h})^n`. -/
noncomputable def T0 (k n : ℕ) (w : ℝ) (h : ℕ) : ℂ :=
  (1 / (k : ℂ)) / (1 - Complex.exp (-xi k w h)) ^ n

/-- The section quotient `G_h(q) = exp(L_s(q/k))` (forward), without logarithms. -/
noncomputable def Gq (k n : ℕ) (w : ℝ) (h q : ℕ) : ℂ :=
  (1 - (q : ℂ) / k) ^ (n - 1) *
    Complex.exp (-(k : ℂ) * xi k w h * ((q : ℂ) / k) / (1 - (q : ℂ) / k)) *
    (fS (xi k w h / (1 - (q : ℂ) / k)) / fS (xi k w h)) ^ n

/-- `G_h` padded by zero: `G_h(q)` for `q < k - h` and `0` for `q ≥ k - h`. -/
noncomputable def Gpad (k n : ℕ) (w : ℝ) (h q : ℕ) : ℂ := if q < k - h then Gq k n w h q else 0

/-- The zero-section term of wave `h` in (R) (without the prefactor of (R)):
`T0R_h = (1/k) e^{-nξ_h}/(1 - e^{-ξ_h})^n`. -/
noncomputable def T0R (k n : ℕ) (w : ℝ) (h : ℕ) : ℂ :=
  (1 / (k : ℂ)) * Complex.exp (-xi k w h) ^ n / (1 - Complex.exp (-xi k w h)) ^ n

/-- The reversed section quotient (`η = c - 1`, `c = n/k`). -/
noncomputable def GqR (k n : ℕ) (w : ℝ) (h q : ℕ) : ℂ :=
  (1 - (q : ℂ) / k) ^ (n - 1) *
    Complex.exp (-((n : ℂ) / k - 1) * k * xi k w h * ((q : ℂ) / k) / (1 - (q : ℂ) / k)) *
    (fS (xi k w h / (1 - (q : ℂ) / k)) / fS (xi k w h)) ^ n

/-- **(1) THE QUOTIENT, reversed form (`η = c - 1`).** For `q < k`, `q ≤ n`, `n ≥ 1`, every
real `w` and every wave `h`, with `y = q/k` and `c = n/k`:
`(1/(k-q)) v_(q,h)^(n-q)/(1-v_(q,h))^n = [(1/k) e^{-nξ_h}/(1 - e^{-ξ_h})^n] ·
(1-y)^(n-1) exp(-(c-1) k ξ_h y/(1-y)) (f(ξ_h/(1-y))/f(ξ_h))^n`. -/
theorem section_quotient_rev {k n q : ℕ} (hq : q < k) (hqn : q ≤ n) (hn : 1 ≤ n) (w : ℝ)
    (h : ℕ) :
    (1 / ((k - q : ℕ) : ℂ)) * vroot k q w h ^ (n - q) / (1 - vroot k q w h) ^ n =
      T0R k n w h * GqR k n w h q := by
  unfold T0R GqR
  have hk0 : 0 < k := by omega
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hy := one_sub_y_ne hq
  have hxi := xi_ne_zero hk0 w h
  have hE0 := one_sub_exp_neg_xi_ne hk0 w h
  set y : ℂ := (q : ℂ) / k with hydef
  set X := xi k w h with hXdef
  set z := X / (1 - y) with hzdef
  have hz : z ≠ 0 := div_ne_zero hxi hy
  have hroot : vroot k q w h = Complex.exp (-z) := root_eq hq w h
  have hE1 : 1 - Complex.exp (-z) ≠ 0 := by
    rw [← hroot, sub_ne_zero]; exact (root_ne_one hq w h).symm
  have hpow : Complex.exp (-z) ^ (n - q) =
      Complex.exp (-X) ^ n * Complex.exp (-((n : ℂ) / k - 1) * k * X * y / (1 - y)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    rw [hzdef, hydef, Nat.cast_sub hqn]
    have hkq : (k : ℂ) - q ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (show k ≠ q by omega)
    have h1y : (1 : ℂ) - q / k = ((k : ℂ) - q) / k := by field_simp
    rw [h1y]
    field_simp
    ring
  rw [hroot, hpow, fS_of_ne hz, fS_of_ne hxi, Nat.cast_sub hq.le]
  generalize Complex.exp (-z) = E1 at hE1 ⊢
  generalize 1 - Complex.exp (-X) = C at hE0 ⊢
  generalize Complex.exp (-X) = E0
  generalize Complex.exp (-((n : ℂ) / k - 1) * k * X * y / (1 - y)) = P
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hkq' : (k : ℂ) - q = k * (1 - y) := by rw [hydef]; field_simp
  rw [hkq', hzdef]
  clear_value y X z
  generalize 1 - y = A at hy ⊢
  generalize 1 - E1 = B at hE1 ⊢
  have hAm : A ^ m ≠ 0 := pow_ne_zero m hy
  have hBm : B ^ m ≠ 0 := pow_ne_zero m hE1
  field_simp
  rw [div_pow, mul_pow, pow_succ A m]
  field_simp

/-! ## (3) The regrouping by wave -/

/-- The term of (F) at section `q`, wave `h`: `(-1)^q C(n,q)/(k-q) · v^q/(1-v)^n`. -/
noncomputable def termF (k n : ℕ) (w : ℝ) (q h : ℕ) : ℂ :=
  (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    (vroot k q w h ^ q / (1 - vroot k q w h) ^ n)

/-- The term of (R) at section `q`, wave `h`, without the prefactor `(-1)^(D+n) x^(-m)`:
`(-1)^q C(n,q)/(k-q) · v^(n-q)/(1-v)^n`. -/
noncomputable def termR (k n : ℕ) (w : ℝ) (q h : ℕ) : ℂ :=
  (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    (vroot k q w h ^ (n - q) / (1 - vroot k q w h) ^ n)

/-- The root expression of (F) (`FormulaFAll.rootSum`) at `x = e^{-kw}`, as the double sum over
sections `q < k` and roots `h < k - q`. -/
theorem rootSum_eq_sum_root (k n : ℕ) (w : ℝ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ q ∈ range k, ∑ h ∈ range (k - q), termF k n w q h := by
  unfold FormulaFAll.rootSum
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [sum_nthRoots_root hq w, mul_sum]
  rfl

/-- The sum of (R) (`Reversal.sumR`) at `x = e^{-kw}` as the same double sum. -/
theorem sumR_eq_sum_root (k n : ℕ) (w : ℝ) :
    Reversal.sumR k n (Real.exp (-(k * w))) =
      ∑ q ∈ range k, ∑ h ∈ range (k - q), termR k n w q h := by
  unfold Reversal.sumR
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [sum_nthRoots_root hq w, mul_sum]
  rfl

/-- Each term of (F) is its signed binomial times `T0_h · G_h(q)`. -/
theorem termF_eq {k n q : ℕ} (hq : q < k) (hn : 1 ≤ n) (w : ℝ) (h : ℕ) :
    termF k n w q h = (n.choose q : ℂ) * (-1) ^ q * (T0 k n w h * Gq k n w h q) := by
  have e : termF k n w q h = (n.choose q : ℂ) * (-1) ^ q *
      ((1 / ((k - q : ℕ) : ℂ)) * vroot k q w h ^ q / (1 - vroot k q w h) ^ n) := by
    unfold termF; ring
  rw [e, section_quotient hq hn w h]
  rfl

/-- The section-0 term of wave `h` is `T0_h`. -/
theorem termF_zero {k n : ℕ} (hk : 0 < k) (w : ℝ) (h : ℕ) : termF k n w 0 h = T0 k n w h := by
  rw [termF, T0, ← exp_neg_xi hk]
  simp [div_eq_mul_inv]

/-- Each term of (R) is its signed binomial times `T0R_h · GR_h(q)`. -/
theorem termR_eq {k n q : ℕ} (hq : q < k) (hkn : k ≤ n) (w : ℝ) (h : ℕ) :
    termR k n w q h = (n.choose q : ℂ) * (-1) ^ q * (T0R k n w h * GqR k n w h q) := by
  have e : termR k n w q h = (n.choose q : ℂ) * (-1) ^ q *
      ((1 / ((k - q : ℕ) : ℂ)) * vroot k q w h ^ (n - q) / (1 - vroot k q w h) ^ n) := by
    unfold termR; ring
  rw [e, section_quotient_rev hq (by omega) (by omega) w h]

/-- **(3) THE REGROUPING BY WAVE, inner sum over `q < k - h`.** For `n ≥ 1` and every real `w`,
`S(e^{-kw}) = Σ_{h<k} T0_h Σ_{q<k-h} C(n,q)(-1)^q G_h(q)`. The pairs `(q,h)` with `q < k`,
`h < k - q` are the pairs with `h < k`, `q < k - h`. -/
theorem regroup_by_wave {k n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, T0 k n w h *
        ∑ q ∈ range (k - h), (n.choose q : ℂ) * (-1) ^ q * Gq k n w h q := by
  rw [rootSum_eq_sum_root, sum_comm' (t' := range k) (s' := fun h => range (k - h))]
  · refine sum_congr rfl fun h hh => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hh hq
    rw [termF_eq (by omega) hn]
    ring
  · intro q h; simp only [mem_range]; omega

/-- **(3) THE REGROUPING BY WAVE, inner sum over `q = 0..n`** with the padded `G_h`
(`Gpad_h(q) = 0` for `q ≥ k - h`). No hypothesis relating `k` and `n` is needed: the sections
`q > n` carry `C(n,q) = 0`. -/
theorem regroup_by_wave_padded {k n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, T0 k n w h *
        ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-1) ^ q * Gpad k n w h q := by
  rw [regroup_by_wave hn w]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  calc ∑ q ∈ range (k - h), (n.choose q : ℂ) * (-1) ^ q * Gq k n w h q
      = ∑ q ∈ range (k - h), (n.choose q : ℂ) * (-1) ^ q * Gpad k n w h q := by
        refine sum_congr rfl fun q hq => ?_
        rw [mem_range] at hq
        rw [Gpad, if_pos hq]
    _ = ∑ q ∈ range (k - h + n + 1), (n.choose q : ℂ) * (-1) ^ q * Gpad k n w h q := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro q _ hq
        rw [mem_range] at hq
        rw [Gpad, if_neg hq, mul_zero]
    _ = ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-1) ^ q * Gpad k n w h q := by
        symm
        apply sum_subset (range_subset_range.mpr (by omega))
        intro q _ hq
        rw [mem_range, not_lt] at hq
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- `e^{-k w} = x` for `w = -log x / k`, so (3) covers every `x > 0`. -/
theorem exp_wOf {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : 0 < x) :
    Real.exp (-(k * (-Real.log x / k))) = x := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [show -((k : ℝ) * (-Real.log x / k)) = Real.log x by field_simp, Real.exp_log hx]

/-- **(3) in the notation `S(x) = H(-x)/(1+x)^n`** for the actual numerator `H` of the
hypersimplex (`Assembly.numH`), at every `x = e^{-kw} > 0`. -/
theorem S_regroup_by_wave {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (w : ℝ) :
    ((Criterion.S (Assembly.numH k n) n (Real.exp (-(k * w))) : ℝ) : ℂ) =
      ∑ h ∈ range k, T0 k n w h *
        ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-1) ^ q * Gpad k n w h q := by
  rw [← Assembly.rootSum_eq_S hk hkn (Real.exp_pos _)]
  exact regroup_by_wave_padded (by omega) w

/-- (3) for the reversed formula (R): for `k ≤ n` and every real `w`,
`Σ_(R)(e^{-kw}) = Σ_{h<k} T0R_h Σ_{q<k-h} C(n,q)(-1)^q GR_h(q)`. -/
theorem regroup_by_wave_rev {k n : ℕ} (hkn : k ≤ n) (w : ℝ) :
    Reversal.sumR k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, T0R k n w h *
        ∑ q ∈ range (k - h), (n.choose q : ℂ) * (-1) ^ q * GqR k n w h q := by
  rw [sumR_eq_sum_root, sum_comm' (t' := range k) (s' := fun h => range (k - h))]
  · refine sum_congr rfl fun h hh => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hh hq
    rw [termR_eq (by omega) hkn]
    ring
  · intro q h; simp only [mem_range]; omega

/-! ## (4) The combined form -/

/-- **(4) THE COMBINED FORM.** For `n ≥ 1`, every real `w` and every choice of complex numbers
`p_h ∉ {0, 1}` (one per wave `h < k`), with `F_h(q) = Gpad_h(q)/p_h^q`:
`S(e^{-kw}) = Σ_{h<k} T0_h (1-p_h)^n Σ_{ord=0}^n C(n,ord)(-p_h/(1-p_h))^ord (Δ^ord F_h)(0)`. -/
theorem combined_form {k n : ℕ} (hn : 1 ≤ n) (w : ℝ) (p : ℕ → ℂ)
    (hp1 : ∀ h < k, p h ≠ 1) (hp0 : ∀ h < k, p h ≠ 0) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, T0 k n w h * ((1 - p h) ^ n *
        ∑ ord ∈ range (n + 1), (n.choose ord : ℂ) * (-p h / (1 - p h)) ^ ord *
          dF (fun q => Gpad k n w h q / p h ^ q) ord) := by
  rw [regroup_by_wave_padded hn w]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  congr 1
  rw [← binomial_resummation _ n (hp1 h hh)]
  refine sum_congr rfl fun q _ => ?_
  have : p h ^ q ≠ 0 := pow_ne_zero _ (hp0 h hh)
  rw [neg_pow (p h)]
  field_simp

/-- The section quotient cut at `q < Q` (and at `q < k - h`), zero elsewhere. With
`Q = ⌊k/4⌋ + 1` this is the chapter's padded sequence `F_s^pad` before division by `p^q`. -/
noncomputable def Gcut (k n : ℕ) (w : ℝ) (Q h q : ℕ) : ℂ :=
  if q < Q ∧ q < k - h then Gq k n w h q else 0

/-- (F) in wave-major order: `S(e^{-kw}) = Σ_{h<k} Σ_{q<k-h} termF(q,h)`. -/
theorem rootSum_eq_sum_wave (k n : ℕ) (w : ℝ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, ∑ q ∈ range (k - h), termF k n w q h := by
  rw [rootSum_eq_sum_root, sum_comm' (t' := range k) (s' := fun h => range (k - h))]
  intro q h; simp only [mem_range]; omega

/-- (4) for one wave, cut at `Q`: for `n ≥ 1`,
every real `w`, every wave `h`, every cutoff `Q` and every `p ∉ {0, 1}`,
`Σ_{q < min(Q, k-h)} termF(q,h) = T0_h (1-p)^n Σ_{ord≤n} C(n,ord)(-p/(1-p))^ord Δ^ord F(0)`
with `F(q) = Gcut_h(q)/p^q`. -/
theorem wave_cut_resummation {k n : ℕ} (hn : 1 ≤ n) (w : ℝ) (Q h : ℕ) {p : ℂ} (hp1 : p ≠ 1)
    (hp0 : p ≠ 0) :
    ∑ q ∈ range (min Q (k - h)), termF k n w q h =
      T0 k n w h * ((1 - p) ^ n * ∑ ord ∈ range (n + 1), (n.choose ord : ℂ) *
        (-p / (1 - p)) ^ ord * dF (fun q => Gcut k n w Q h q / p ^ q) ord) := by
  rw [← binomial_resummation _ n hp1]
  have e1 : ∑ q ∈ range (min Q (k - h)), termF k n w q h =
      T0 k n w h * ∑ q ∈ range (min Q (k - h)), (n.choose q : ℂ) * (-1) ^ q * Gcut k n w Q h q := by
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    rw [termF_eq (by omega) hn, Gcut, if_pos ⟨by omega, by omega⟩]
    ring
  rw [e1]
  congr 1
  calc ∑ q ∈ range (min Q (k - h)), (n.choose q : ℂ) * (-1) ^ q * Gcut k n w Q h q
      = ∑ q ∈ range (min Q (k - h) + n + 1), (n.choose q : ℂ) * (-1) ^ q * Gcut k n w Q h q := by
        apply sum_subset (range_subset_range.mpr (by omega))
        intro q _ hq
        rw [mem_range] at hq
        rw [Gcut, if_neg (by omega), mul_zero]
    _ = ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-1) ^ q * Gcut k n w Q h q := by
        symm
        apply sum_subset (range_subset_range.mpr (by omega))
        intro q _ hq
        rw [mem_range, not_lt] at hq
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    _ = ∑ q ∈ range (n + 1), (n.choose q : ℂ) * (-p) ^ q * (Gcut k n w Q h q / p ^ q) := by
        refine sum_congr rfl fun q _ => ?_
        have : p ^ q ≠ 0 := pow_ne_zero _ hp0
        rw [neg_pow p]
        field_simp

/-- The split of (F) at a section cutoff `Q`: the sections `q < Q` of each wave (resummed by
`wave_cut_resummation`) plus the large sections `Q ≤ q < k - h`. -/
theorem rootSum_split_cut (k n : ℕ) (w : ℝ) (Q : ℕ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      ∑ h ∈ range k, ∑ q ∈ range (min Q (k - h)), termF k n w q h +
        ∑ h ∈ range k, ∑ q ∈ Ico Q (k - h), termF k n w q h := by
  rw [rootSum_eq_sum_wave, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hI : Ico Q (k - h) = Ico (min Q (k - h)) (k - h) := by
    ext q; simp only [mem_Ico]; omega
  rw [hI, sum_range_add_sum_Ico _ (min_le_right _ _)]

/-! ## (5) Conjugate waves -/

/-- In section `q`, the root of index `k-q-1-h` is the complex conjugate of the root of index
`h` (the integer waves `h` and `-h-1` of the chapter, `-h-1 ≡ k-q-1-h` mod `k-q`). -/
theorem conj_root {k q : ℕ} (hq : q < k) (w : ℝ) {h : ℕ} (hh : h < k - q) :
    vroot k q w (k - q - 1 - h) = (starRingEnd ℂ) (vroot k q w h) := by
  have hl : ((k - q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k - q ≠ 0 by omega)
  have hc : ((k - q - 1 - h : ℕ) : ℂ) = ((k - q : ℕ) : ℂ) - 1 - h := by
    have e : (k - q - 1 - h) + h + 1 = k - q := by omega
    have e' : ((k - q - 1 - h : ℕ) : ℂ) + h + 1 = ((k - q : ℕ) : ℂ) := by exact_mod_cast e
    linear_combination e'
  unfold vroot
  rw [← Complex.exp_conj]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-1, ?_⟩
  simp only [map_div₀, map_neg, map_add, map_mul, map_natCast, Complex.conj_ofReal,
    Complex.conj_I, map_one, map_ofNat]
  rw [hc]
  field_simp
  push_cast
  ring

theorem conj_termF {k n q : ℕ} (hq : q < k) (w : ℝ) {h : ℕ} (hh : h < k - q) :
    termF k n w q (k - q - 1 - h) = (starRingEnd ℂ) (termF k n w q h) := by
  rw [termF, termF, conj_root hq w hh]
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast, map_sub]

theorem conj_termR {k n q : ℕ} (hq : q < k) (w : ℝ) {h : ℕ} (hh : h < k - q) :
    termR k n w q (k - q - 1 - h) = (starRingEnd ℂ) (termR k n w q h) := by
  rw [termR, termR, conj_root hq w hh]
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast, map_sub]

/-- A finite sum whose terms come in conjugate pairs `t(ℓ-1-h) = conj t(h)` is twice the real part
of its first half, plus the middle (real) term when `ℓ` is odd. -/
theorem sum_range_conj_pair (ℓ : ℕ) (t : ℕ → ℂ)
    (ht : ∀ h < ℓ, t (ℓ - 1 - h) = (starRingEnd ℂ) (t h)) :
    ∑ h ∈ range ℓ, t h =
      (((2 : ℝ) * (∑ h ∈ range (ℓ / 2), t h).re : ℝ) : ℂ) +
        (if ℓ % 2 = 1 then t (ℓ / 2) else 0) := by
  rcases Nat.even_or_odd' ℓ with ⟨a, rfl | rfl⟩
  · have h2 : 2 * a / 2 = a := by omega
    have h3 : 2 * a % 2 = 0 := by omega
    rw [h2, h3, if_neg (by norm_num), add_zero, two_mul a, sum_range_add, ← Complex.add_conj,
      map_sum]
    congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hy
    have := ht y (by omega)
    rw [show a + (a - 1 - y) = a + a - 1 - y by omega, ← two_mul]
    exact this
  · have h2 : (2 * a + 1) / 2 = a := by omega
    have h3 : (2 * a + 1) % 2 = 1 := by omega
    rw [h2, h3, if_pos rfl, show 2 * a + 1 = a + (a + 1) by ring, sum_range_add,
      sum_range_succ', ← Complex.add_conj, map_sum, add_zero]
    have hS : ∑ y ∈ range a, t (a + (y + 1)) = ∑ y ∈ range a, (starRingEnd ℂ) (t y) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun y hy => ?_
      rw [mem_range] at hy
      have := ht y (by omega)
      rw [show a + (a - 1 - y + 1) = 2 * a + 1 - 1 - y by omega]
      exact this
    rw [hS]
    ring

/-- The conjugation symmetry of a double family `t q h` (section `q`, root `h < k - q`). -/
def ConjSymm (t : ℕ → ℕ → ℂ) (k : ℕ) : Prop :=
  ∀ q < k, ∀ h < k - q, t q (k - q - 1 - h) = (starRingEnd ℂ) (t q h)

/-- Wave `h` summed over the sections where it is a genuine pair of distinct conjugate roots
(`2h+1 < k-q`, i.e. `q < k - (2h+1)`). -/
noncomputable def waveSum (t : ℕ → ℕ → ℂ) (k h : ℕ) : ℂ :=
  ∑ q ∈ range (k - (2 * h + 1)), t q h

/-- The terminal (real) root of section `q`, present when `k - q` is odd: index `(k-q-1)/2`. -/
noncomputable def termSum (t : ℕ → ℕ → ℂ) (k q : ℕ) : ℂ :=
  if (k - q) % 2 = 1 then t q ((k - q) / 2) else 0

/-- The double sum of a conjugation-symmetric family is `2 Re Σ_h W_h + Σ_q terminal_q`. -/
theorem pair_decomp {t : ℕ → ℕ → ℂ} {k : ℕ} (ht : ConjSymm t k) :
    ∑ q ∈ range k, ∑ h ∈ range (k - q), t q h =
      (((2 : ℝ) * (∑ h ∈ range k, waveSum t k h).re : ℝ) : ℂ) +
        ∑ q ∈ range k, termSum t k q := by
  rw [sum_congr rfl (fun q hq =>
      sum_range_conj_pair (k - q) (t q) (fun h hh => ht q (mem_range.mp hq) h hh)),
    sum_add_distrib]
  congr 1
  have hswap : ∑ q ∈ range k, ∑ h ∈ range ((k - q) / 2), t q h =
      ∑ h ∈ range k, waveSum t k h := by
    rw [sum_comm' (t' := range k) (s' := fun h => range (k - (2 * h + 1)))]
    · rfl
    · intro q h; simp only [mem_range]; omega
  rw [← hswap, Complex.re_sum, mul_sum]
  push_cast
  rfl

/-- The terminal roots give real terms. -/
theorem termSum_im {t : ℕ → ℕ → ℂ} {k : ℕ} (ht : ConjSymm t k) {q : ℕ} (hq : q < k) :
    (termSum t k q).im = 0 := by
  unfold termSum
  split_ifs with hodd
  · rw [← Complex.conj_eq_iff_im]
    have := ht q hq ((k - q) / 2) (by omega)
    rw [show k - q - 1 - (k - q) / 2 = (k - q) / 2 by omega] at this
    exact this.symm
  · rfl

/-- "Only `h = 0` uses its sign": for every real `σ`,
`σ Re Σ ≥ 2σ Re W_0 - |σ| (2 Σ_{1≤h<k} ‖W_h‖ + Σ_q ‖terminal_q‖)`. -/
theorem pair_margin {t : ℕ → ℕ → ℂ} {k : ℕ} (ht : ConjSymm t k) (hk : 1 ≤ k) (σ : ℝ) :
    2 * σ * (waveSum t k 0).re -
        |σ| * (2 * ∑ h ∈ Ico 1 k, ‖waveSum t k h‖ + ∑ q ∈ range k, ‖termSum t k q‖) ≤
      σ * (∑ q ∈ range k, ∑ h ∈ range (k - q), t q h).re := by
  have hsplit : ∑ h ∈ range k, waveSum t k h = waveSum t k 0 + ∑ h ∈ Ico 1 k, waveSum t k h := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
  rw [pair_decomp ht, Complex.add_re, Complex.ofReal_re, Complex.re_sum _ (termSum t k), hsplit,
    Complex.add_re]
  set R := (∑ h ∈ Ico 1 k, waveSum t k h).re
  set T := ∑ q ∈ range k, (termSum t k q).re
  have hR : |R| ≤ ∑ h ∈ Ico 1 k, ‖waveSum t k h‖ :=
    (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
  have hT : |T| ≤ ∑ q ∈ range k, ‖termSum t k q‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => Complex.abs_re_le_norm _)
  have h1 : |σ * (2 * R + T)| ≤
      |σ| * (2 * ∑ h ∈ Ico 1 k, ‖waveSum t k h‖ + ∑ q ∈ range k, ‖termSum t k q‖) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg σ)
    calc |2 * R + T| ≤ |2 * R| + |T| := abs_add_le _ _
      _ = 2 * |R| + |T| := by rw [abs_mul, abs_two]
      _ ≤ _ := by linarith
  have h2 := neg_abs_le (σ * (2 * R + T))
  nlinarith

/-! ### Formula (F) -/

/-- Wave `h` of (F): `W_h = Σ_{q < k-(2h+1)} termF(q,h)`. -/
noncomputable def wave (k n : ℕ) (w : ℝ) (h : ℕ) : ℂ := waveSum (termF k n w) k h

/-- The terminal root term of section `q` of (F) (zero when `k - q` is even). -/
noncomputable def terminal (k n : ℕ) (w : ℝ) (q : ℕ) : ℂ := termSum (termF k n w) k q

theorem conjF (k n : ℕ) (w : ℝ) : ConjSymm (termF k n w) k :=
  fun _ hq _ hh => conj_termF hq w hh

/-- **(5) CONJUGATE WAVES, formula (F).** For every real `w`,
`S(e^{-kw}) = 2 Re Σ_{h<k} W_h + Σ_{q<k} terminal_q`, the terminal terms being real
(`terminal_im`). -/
theorem conjugate_waves (k n : ℕ) (w : ℝ) :
    FormulaFAll.rootSum k n (Real.exp (-(k * w))) =
      (((2 : ℝ) * (∑ h ∈ range k, wave k n w h).re : ℝ) : ℂ) +
        ∑ q ∈ range k, terminal k n w q := by
  rw [rootSum_eq_sum_root]
  exact pair_decomp (conjF k n w)

theorem terminal_im (k n : ℕ) (w : ℝ) {q : ℕ} (hq : q < k) : (terminal k n w q).im = 0 :=
  termSum_im (conjF k n w) hq

/-- Wave `h` of (F) factors through its zero-section term: `W_h = T0_h Σ_q C(n,q)(-1)^q G_h(q)`. -/
theorem wave_eq {k n : ℕ} (hn : 1 ≤ n) (w : ℝ) (h : ℕ) :
    wave k n w h = T0 k n w h *
      ∑ q ∈ range (k - (2 * h + 1)), (n.choose q : ℂ) * (-1) ^ q * Gq k n w h q := by
  rw [wave, waveSum, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [termF_eq (by omega) hn]
  ring

/-- **(5), the form the chapter uses ("only `h = 0` uses its sign"), formula (F).** -/
theorem sign_margin {k n : ℕ} (hk : 1 ≤ k) (w σ : ℝ) :
    2 * σ * (wave k n w 0).re -
        |σ| * (2 * ∑ h ∈ Ico 1 k, ‖wave k n w h‖ + ∑ q ∈ range k, ‖terminal k n w q‖) ≤
      σ * (FormulaFAll.rootSum k n (Real.exp (-(k * w)))).re := by
  rw [rootSum_eq_sum_root]
  exact pair_margin (conjF k n w) hk σ

theorem sign_of_margin {k n : ℕ} (hk : 1 ≤ k) (w σ : ℝ)
    (hm : |σ| * (2 * ∑ h ∈ Ico 1 k, ‖wave k n w h‖ + ∑ q ∈ range k, ‖terminal k n w q‖) <
      2 * σ * (wave k n w 0).re) :
    0 < σ * (FormulaFAll.rootSum k n (Real.exp (-(k * w)))).re := by
  have := sign_margin (n := n) hk w σ
  linarith

/-! ### Formula (R) -/

noncomputable def waveR (k n : ℕ) (w : ℝ) (h : ℕ) : ℂ := waveSum (termR k n w) k h

noncomputable def terminalR (k n : ℕ) (w : ℝ) (q : ℕ) : ℂ := termSum (termR k n w) k q

theorem conjR (k n : ℕ) (w : ℝ) : ConjSymm (termR k n w) k :=
  fun _ hq _ hh => conj_termR hq w hh

/-- **(5) CONJUGATE WAVES, formula (R).** -/
theorem conjugate_waves_rev (k n : ℕ) (w : ℝ) :
    Reversal.sumR k n (Real.exp (-(k * w))) =
      (((2 : ℝ) * (∑ h ∈ range k, waveR k n w h).re : ℝ) : ℂ) +
        ∑ q ∈ range k, terminalR k n w q := by
  rw [sumR_eq_sum_root]
  exact pair_decomp (conjR k n w)

theorem terminalR_im (k n : ℕ) (w : ℝ) {q : ℕ} (hq : q < k) : (terminalR k n w q).im = 0 :=
  termSum_im (conjR k n w) hq

theorem waveR_eq {k n : ℕ} (hkn : k ≤ n) (w : ℝ) (h : ℕ) :
    waveR k n w h = T0R k n w h *
      ∑ q ∈ range (k - (2 * h + 1)), (n.choose q : ℂ) * (-1) ^ q * GqR k n w h q := by
  rw [waveR, waveSum, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  rw [termR_eq (by omega) hkn]
  ring

/-- **(5), "only `h = 0` uses its sign", formula (R).** -/
theorem sign_margin_rev {k n : ℕ} (hk : 1 ≤ k) (w σ : ℝ) :
    2 * σ * (waveR k n w 0).re -
        |σ| * (2 * ∑ h ∈ Ico 1 k, ‖waveR k n w h‖ + ∑ q ∈ range k, ‖terminalR k n w q‖) ≤
      σ * (Reversal.sumR k n (Real.exp (-(k * w)))).re := by
  rw [sumR_eq_sum_root]
  exact pair_margin (conjR k n w) hk σ

/-! ## The bridges to (G) at a grid node -/

/-- The forward node parameter `w_j = -log r_j`, so that `e^{-k w_j} = r_j^k = x_j`. -/
noncomputable def wNode (k n j : ℕ) : ℝ := -Real.log (gridR k n j)

/-- The reversed node parameter `w_j = log r_j`, so that `e^{-k w_j} = r_j^{-k}`. -/
noncomputable def wRev (k n j : ℕ) : ℝ := Real.log (gridR k n j)

theorem exp_wNode {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    Real.exp (-(k * wNode k n j)) = gridR k n j ^ k := by
  rw [wNode, show -((k : ℝ) * -Real.log (gridR k n j)) = (k : ℝ) * Real.log (gridR k n j) by ring,
    Real.exp_nat_mul, Real.exp_log (gridR_pos hj hjk)]

theorem exp_wRev {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    Real.exp (-(k * wRev k n j)) = (gridR k n j)⁻¹ ^ k := by
  rw [wRev, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (gridR_pos hj hjk), inv_pow]

theorem exp_neg_xi_wNode {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    Complex.exp (-xi k (wNode k n j) 0) =
      (gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I)) := by
  have hr := gridR_pos hj hjk
  rw [xi, show -((wNode k n j : ℂ) + (2 * ((0 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) / (k : ℂ) * Complex.I) =
      -(wNode k n j : ℂ) + (-(((Real.pi / k : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
    Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, wNode, neg_neg, Real.exp_log hr]

theorem exp_neg_xi_wRev {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    Complex.exp (-xi k (wRev k n j) 0) =
      (((gridR k n j)⁻¹ : ℝ) : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I)) := by
  have hr := gridR_pos hj hjk
  rw [xi, show -((wRev k n j : ℂ) + (2 * ((0 : ℕ) : ℂ) + 1) * (Real.pi : ℂ) / (k : ℂ) * Complex.I) =
      -(wRev k n j : ℂ) + (-(((Real.pi / k : ℝ) : ℂ) * Complex.I)) by push_cast; ring,
    Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, wRev, Real.exp_neg, Real.exp_log hr]

/-- **The sign of wave 0, forward.** At a grid node (`1 ≤ j`, `jk + n < nk`), the zero-section
term of wave 0 of (F) at `x_j = r_j^k` is the real number `(-1)^j (1/k) B^n`,
`B = sin((j+c)π/n)/sin(π/k) > 0` (`GridSign.grid_ratio_pos`). -/
theorem T0_wNode {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    T0 k n (wNode k n j) 0 = (((-1) ^ j * ((1 / k) *
      (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n) : ℝ) : ℂ) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [T0, exp_neg_xi_wNode hj hjk, div_eq_mul_inv, gridR_eq_sineRatio hk hn,
    inv_pow_one_sub_ratio_mul_exp_neg h1 h2 h3 n j (grid_nphi hn j), grid_angle hk hn]
  push_cast
  ring

/-- **The sign of wave 0, reversed.** At a grid node, the zero-section term of wave 0 of (R) at
`r_j^{-k}` is the real number `(-1)^(n+j) (1/k) B^n` (`GridSign.grid_reversed_root`). -/
theorem T0R_wRev {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    T0R k n (wRev k n j) 0 = (((-1) ^ (n + j) * ((1 / k) *
      (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n) : ℝ) : ℂ) := by
  rw [T0R, exp_neg_xi_wRev hj hjk, mul_div_assoc, (grid_reversed_root hj hjk).2]
  push_cast
  ring

/-- (G) at a node, in the form of the root expression of (F) (`Main.node_sign_iff`). -/
theorem signG_iff_rootSum {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    Ownership.SignG k n j ↔ 0 < (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (gridR k n j ^ k)).re := by
  rw [Ownership.SignG, Main.hStar_eq_numerator (by omega) (by omega)]
  exact (Main.node_sign_iff hk hkn hj hjD).1.trans (Main.node_sign_iff hk hkn hj hjD).2

/-- (G) at a node, in the form of the sum of (R) at `r_j^{-k}`: `0 < (-1)^(n+j) Re Σ_(R)`
(through `Reversal.rhsF_one_div`). -/
theorem signG_iff_sumR {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    Ownership.SignG k n j ↔
      0 < (-1 : ℝ) ^ (n + j) * (Reversal.sumR k n ((gridR k n j)⁻¹ ^ k)).re := by
  have hjk := Assembly.node_hyp (by omega) hj hjD
  have hr := gridR_pos hj hjk
  have hy : 0 < (gridR k n j)⁻¹ ^ k := by positivity
  have e : FormulaFAll.rootSum k n (gridR k n j ^ k) =
      (-1) ^ n * Reversal.sumR k n ((gridR k n j)⁻¹ ^ k) := by
    have := Reversal.rhsF_one_div (by omega : k ≤ n) hy
    rw [show 1 / (gridR k n j)⁻¹ ^ k = gridR k n j ^ k by rw [inv_pow, one_div, inv_inv]] at this
    exact this
  rw [signG_iff_rootSum hk hkn hj hjD, e,
    show ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, pow_add]
  constructor <;> intro h <;>
    linarith [show (-1 : ℝ) ^ j * ((-1) ^ n * (Reversal.sumR k n ((gridR k n j)⁻¹ ^ k)).re) =
      (-1) ^ n * (-1) ^ j * (Reversal.sumR k n ((gridR k n j)⁻¹ ^ k)).re by ring]

/-- **Bridge, margin form, forward.** At a node `1 ≤ j < D` of a pair `2 ≤ k`, `2k ≤ n`: if
`2 Σ_{1≤h<k} ‖W_h‖ + Σ_q ‖terminal_q‖ < 2 (-1)^j Re W_0` for (F) at `x_j`, then (G) holds. -/
theorem signG_of_wave_margin {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊)
    (hm : 2 * ∑ h ∈ Ico 1 k, ‖wave k n (wNode k n j) h‖ +
        ∑ q ∈ range k, ‖terminal k n (wNode k n j) q‖ <
      2 * (-1 : ℝ) ^ j * (wave k n (wNode k n j) 0).re) :
    Ownership.SignG k n j := by
  have hjk := Assembly.node_hyp (by omega) hj hjD
  rw [signG_iff_rootSum hk hkn hj hjD, ← exp_wNode hj hjk]
  apply sign_of_margin (by omega)
  rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hm

/-- **Bridge, margin form, reversed.** The same with (R) at `r_j^{-k}` and the sign
`(-1)^(n+j)`. -/
theorem signG_of_wave_margin_rev {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊)
    (hm : 2 * ∑ h ∈ Ico 1 k, ‖waveR k n (wRev k n j) h‖ +
        ∑ q ∈ range k, ‖terminalR k n (wRev k n j) q‖ <
      2 * (-1 : ℝ) ^ (n + j) * (waveR k n (wRev k n j) 0).re) :
    Ownership.SignG k n j := by
  have hjk := Assembly.node_hyp (by omega) hj hjD
  rw [signG_iff_sumR hk hkn hj hjD, ← exp_wRev hj hjk]
  have := sign_margin_rev (n := n) (by omega : 1 ≤ k) (wRev k n j) ((-1 : ℝ) ^ (n + j))
  rw [abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
  linarith

/-- **Only wave 0 uses its sign, forward.** At a node, `(-1)^j Re W_0 = A · Re Σ_{q<k-1}
C(n,q)(-1)^q G_0(q)` with `A = (1/k) B^n > 0`: the sign of wave 0 is the sign of the real part of
its resummed section sum. -/
theorem wave_zero_sign {k n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (-1 : ℝ) ^ j * (wave k n (wNode k n j) 0).re =
      (1 / k) * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n *
        (∑ q ∈ range (k - 1), (n.choose q : ℂ) * (-1) ^ q * Gq k n (wNode k n j) 0 q).re := by
  rw [wave_eq hn, show k - (2 * 0 + 1) = k - 1 by norm_num, T0_wNode hj hjk,
    Complex.re_ofReal_mul]
  have h1 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination
    ((1 / (k : ℝ)) * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) /
      Real.sin (Real.pi / k)) ^ n *
      (∑ q ∈ range (k - 1), (n.choose q : ℂ) * (-1) ^ q * Gq k n (wNode k n j) 0 q).re) * h1

/-- **Only wave 0 uses its sign, reversed:** `(-1)^(n+j) Re W^R_0 = A · Re Σ_{q<k-1}
C(n,q)(-1)^q GR_0(q)`. -/
theorem waveR_zero_sign {k n j : ℕ} (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (-1 : ℝ) ^ (n + j) * (waveR k n (wRev k n j) 0).re =
      (1 / k) * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n *
        (∑ q ∈ range (k - 1), (n.choose q : ℂ) * (-1) ^ q * GqR k n (wRev k n j) 0 q).re := by
  rw [waveR_eq hkn, show k - (2 * 0 + 1) = k - 1 by norm_num, T0R_wRev hj hjk,
    Complex.re_ofReal_mul]
  have h1 : ((-1 : ℝ) ^ (n + j)) * (-1) ^ (n + j) = 1 := by rw [← mul_pow]; norm_num
  linear_combination
    ((1 / (k : ℝ)) * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) /
      Real.sin (Real.pi / k)) ^ n *
      (∑ q ∈ range (k - 1), (n.choose q : ℂ) * (-1) ^ q * GqR k n (wRev k n j) 0 q).re) * h1

/-! ## The normalized signed sum `M_s` -/

/-- `M_s = Re(e^{-i arg T00} Σ_s) / (2 |T00| |1 - p_0|^n)`. -/
noncomputable def Ms (T Sig p0 : ℂ) (n : ℕ) : ℝ :=
  (Complex.exp (-(Complex.arg T : ℂ) * Complex.I) * Sig).re / (2 * ‖T‖ * ‖1 - p0‖ ^ n)

/-- `e^{-i arg T} = |T|/T` for `T ≠ 0`. -/
theorem exp_neg_arg_mul_I {T : ℂ} (hT : T ≠ 0) :
    Complex.exp (-(Complex.arg T : ℂ) * Complex.I) = (‖T‖ : ℂ) / T := by
  have hn : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hT)
  have he : Complex.exp ((Complex.arg T : ℂ) * Complex.I) = T / ‖T‖ := by
    rw [eq_div_iff hn, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I T
  rw [neg_mul, Complex.exp_neg, he, inv_div]

/-- If `T00 = (-1)^e A` with `A > 0`, then `M_s = (-1)^e Re Σ_s / (2 A |1 - p_0|^n)`. -/
theorem Ms_of_signed {e : ℕ} {A : ℝ} (hA : 0 < A) (Sig p0 : ℂ) (n : ℕ) :
    Ms ((((-1) ^ e * A : ℝ) : ℂ)) Sig p0 n = (-1) ^ e * Sig.re / (2 * A * ‖1 - p0‖ ^ n) := by
  have hne : (((-1) ^ e * A : ℝ) : ℂ) ≠ 0 := by
    have : (-1 : ℝ) ^ e * A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.ne'
    exact_mod_cast this
  have hnorm : ‖(((-1) ^ e * A : ℝ) : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hA]
  have hsign : Complex.exp (-(Complex.arg ((((-1) ^ e * A : ℝ) : ℂ)) : ℂ) * Complex.I) =
      (((-1) ^ e : ℝ) : ℂ) := by
    rw [exp_neg_arg_mul_I hne, hnorm]
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    push_cast
    rw [div_eq_iff (by simpa using hne)]
    have h1 : ((-1 : ℂ) ^ e) * (-1) ^ e = 1 := by rw [← mul_pow]; simp
    linear_combination (-(A : ℂ)) * h1
  rw [Ms, hsign, hnorm, Complex.re_ofReal_mul]

/-- **Bridge `M_s > 0 ⟺ (G)`, forward half of the chapter's normalization.** At a node
`1 ≤ j < D` of a pair `2 ≤ k`, `2k ≤ n`, with `Σ_s` the root expression of (F) at `x_j = r_j^k`,
`T00` the zero-section term of wave 0 and any `p_0 ≠ 1`: `0 < M_s ↔ SignG k n j`. -/
theorem Ms_pos_iff_signG {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {p0 : ℂ} (hp0 : p0 ≠ 1) :
    0 < Ms (T0 k n (wNode k n j) 0) (FormulaFAll.rootSum k n (Real.exp (-(k * wNode k n j))))
        p0 n ↔ Ownership.SignG k n j := by
  have hjk := Assembly.node_hyp (by omega) hj hjD
  have hB := grid_ratio_pos hj hjk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : 0 < (1 / (k : ℝ)) *
      (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n := by
    positivity
  have hp : 0 < ‖1 - p0‖ ^ n := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp0))) n
  rw [T0_wNode hj hjk, Ms_of_signed hA, div_pos_iff_of_pos_right (by positivity),
    signG_iff_rootSum hk hkn hj hjD, exp_wNode hj hjk]

/-- **Bridge `M_s > 0 ⟺ (G)`, reversed.** The same with `Σ_s` the sum of (R) (without its
prefactor) at `r_j^{-k}` and `T00` the zero-section term of wave 0 of (R). -/
theorem Ms_rev_pos_iff_signG {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {p0 : ℂ} (hp0 : p0 ≠ 1) :
    0 < Ms (T0R k n (wRev k n j) 0) (Reversal.sumR k n (Real.exp (-(k * wRev k n j)))) p0 n ↔
      Ownership.SignG k n j := by
  have hjk := Assembly.node_hyp (by omega) hj hjD
  have hB := grid_ratio_pos hj hjk
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA : 0 < (1 / (k : ℝ)) *
      (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n := by
    positivity
  have hp : 0 < ‖1 - p0‖ ^ n := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp0))) n
  rw [T0R_wRev hj hjk, Ms_of_signed hA, div_pos_iff_of_pos_right (by positivity),
    signG_iff_sumR hk hkn hj hjD, exp_wRev hj hjk]

/-- **Owner form.** If every node of a domain (inside `2 ≤ k`, `2k ≤ n`, `1 ≤ j < D`) has a
`p_0 ≠ 1` with `M_s > 0` in the forward or the reversed normalization, then `SignG` holds on the
domain. This is the statement a chapter-5 zone owner supplies. -/
theorem signG_of_Ms_pos {Dom : ℕ → ℕ → ℕ → Prop}
    (hdom : ∀ k n j, Dom k n j → 2 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ j ∧ j < n - ⌈(n : ℝ) / k⌉₊)
    (hM : ∀ k n j, Dom k n j → ∃ p0 : ℂ, p0 ≠ 1 ∧
      (0 < Ms (T0 k n (wNode k n j) 0)
          (FormulaFAll.rootSum k n (Real.exp (-(k * wNode k n j)))) p0 n ∨
        0 < Ms (T0R k n (wRev k n j) 0)
          (Reversal.sumR k n (Real.exp (-(k * wRev k n j)))) p0 n)) :
    ∀ k n j, Dom k n j → Ownership.SignG k n j := by
  intro k n j hD
  obtain ⟨hk, hkn, hj, hjD⟩ := hdom k n j hD
  obtain ⟨p0, hp0, hF | hR⟩ := hM k n j hD
  · exact (Ms_pos_iff_signG hk hkn hj hjD hp0).mp hF
  · exact (Ms_rev_pos_iff_signG hk hkn hj hjD hp0).mp hR

/-! ## Non-vacuity: each main theorem at concrete numbers -/

section Examples

-- (2) The forward differences of `F(q) = q` at `0` are `0, 1, 0`.
example : dF (fun q => (q : ℂ)) 0 = 0 ∧ dF (fun q => (q : ℂ)) 1 = 1 ∧
    dF (fun q => (q : ℂ)) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [dF, fwdDiff, Function.iterate_succ_apply']

-- (2) at `n = 2`, `p = 3`, `F(q) = q`: the right side `(1-3)^2 (2 · (3/2) · 1) = 12` equals the
-- left side `0 - 6 + 18 = 12`.
example : (1 - (3 : ℂ)) ^ 2 * ∑ ord ∈ range (2 + 1),
      ((2 : ℕ).choose ord : ℂ) * (-(3 : ℂ) / (1 - 3)) ^ ord * dF (fun q => (q : ℂ)) ord = 12 := by
  rw [← binomial_resummation (fun q => (q : ℂ)) 2 (by norm_num : (3 : ℂ) ≠ 1)]
  simp [sum_range_succ]
  norm_num

-- (2) at `p = 1`, `n = 3`.
example (F : ℕ → ℂ) :
    ∑ q ∈ range (3 + 1), ((3 : ℕ).choose q : ℂ) * (-1) ^ q * F q = (-1) ^ 3 * dF F 3 :=
  binomial_resummation_one F 3

-- The roots: section `q = 1` of `k = 3` at `w = 0` has exactly `2` roots `v_(1,0), v_(1,1)`.
example : #(nthRootsFinset (3 - 1) (-((Real.exp (-((3 : ℕ) * (0 : ℝ))) : ℝ) : ℂ))) = 2 := by
  rw [nthRootsFinset_eq_image_root (by norm_num : 1 < 3), card_image_of_injOn (root_injOn 3 1 0),
    card_range]

-- (1) forward at `(k, n, q, h) = (3, 7, 1, 0)`, `w = 1/2`; reversed at `(3, 7, 2, 1)`, `w = -1`.
example := section_quotient (k := 3) (n := 7) (q := 1) (by norm_num) (by norm_num) (1 / 2) 0
example := section_quotient_rev (k := 3) (n := 7) (q := 2) (by norm_num) (by norm_num)
  (by norm_num) (-1) 1

-- (3) at `(k, n) = (3, 7)`, `w = 1/2`, in the `S(x) = H(-x)/(1+x)^n` form for the actual
-- numerator, and for (R) at `w = -1`.
example := S_regroup_by_wave (k := 3) (n := 7) (by norm_num) (by norm_num) (1 / 2)
example := regroup_by_wave (k := 3) (n := 7) (by norm_num) (1 / 2)
example := regroup_by_wave_rev (k := 3) (n := 7) (by norm_num) (-1)

-- (4) at `(k, n) = (3, 7)`, `w = 1/2`, with `p_h = 1/2` for every wave.
example := combined_form (k := 3) (n := 7) (by norm_num) (1 / 2) (fun _ => (1 / 2 : ℂ))
  (fun _ _ => by norm_num) (fun _ _ => by norm_num)

-- (4) for one wave cut at the chapter's `Q = ⌊k/4⌋ + 1`, at `(k, n) = (8, 20)`, wave `h = 0`,
-- `p = 1/2`, `w = 1/10`; and the split of (F) at the same cutoff.
example := wave_cut_resummation (k := 8) (n := 20) (by norm_num) (1 / 10) (8 / 4 + 1) 0
  (p := 1 / 2) (by norm_num) (by norm_num)
example := rootSum_split_cut 8 20 (1 / 10) (8 / 4 + 1)

-- (5) at `(k, n) = (4, 9)`, `w = 1`: the conjugate-wave form, and the terminal root of section
-- `q = 1` (`k - q = 3` odd) is real.
example := conjugate_waves 4 9 1
example : (terminal 4 9 1 1).im = 0 := terminal_im 4 9 1 (by norm_num)
example := sign_margin (k := 4) (n := 9) (by norm_num) 1 (-1)
example := conjugate_waves_rev 4 9 1

-- The margin bridge, met at the node `(k, n, j) = (2, 6, 1)`: `x_1 = r_1^2 = tan²(π/6) = 1/3`,
-- wave 0 is the zero-section term `-(1/2)(√3/2)^6 = -27/128`, wave 1 is empty, and the only
-- terminal root is `v = -1/3` (section 1), of term `729/2048`. The margin is
-- `729/2048 < 27/64 = 2 (-1)^1 Re W_0`.

lemma ceil_six_two : ⌈((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

lemma gridR_two_six_one_sq : gridR 2 6 1 ^ 2 = 1 / 3 := by
  rw [(rank_two_pair (n := 6) (j := 1) le_rfl (by norm_num)).1,
    show ((1 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring,
    Real.tan_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma B_two_six_one :
    Real.sin ((((1 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * Real.pi / ((6 : ℕ) : ℝ)) /
      Real.sin (Real.pi / ((2 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
  rw [show (((1 : ℕ) : ℝ) + ((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * Real.pi / ((6 : ℕ) : ℝ) =
      Real.pi / 6 + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two, Real.cos_pi_div_six,
    show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by norm_num, Real.sin_pi_div_two, div_one]

lemma wave_two_six_zero : (wave 2 6 (wNode 2 6 1) 0).re = -(1 / 2 * (27 / 64)) := by
  have hjk : 1 * 2 + 6 < 6 * 2 := by norm_num
  have e : wave 2 6 (wNode 2 6 1) 0 = T0 2 6 (wNode 2 6 1) 0 := by
    rw [wave, waveSum, show 2 - (2 * 0 + 1) = 1 by norm_num, sum_range_one,
      termF_zero (by norm_num)]
  have h3 : Real.sqrt 3 ^ 6 = 27 := by
    rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e, T0_wNode le_rfl hjk, Complex.ofReal_re, B_two_six_one, div_pow, h3]
  norm_num

lemma wave_two_six_one : wave 2 6 (wNode 2 6 1) 1 = 0 := by
  rw [wave, waveSum, show 2 - (2 * 1 + 1) = 0 by norm_num, sum_range_zero]

lemma vroot_two_one : vroot 2 1 (wNode 2 6 1) 0 = -(1 / 3 : ℂ) := by
  have hjk : 1 * 2 + 6 < 6 * 2 := by norm_num
  have := root_pow (k := 2) (q := 1) (by norm_num) (wNode 2 6 1) 0
  rw [exp_wNode (k := 2) (n := 6) (j := 1) le_rfl hjk, gridR_two_six_one_sq] at this
  simpa using this

lemma terminal_two_six_zero : terminal 2 6 (wNode 2 6 1) 0 = 0 := by
  rw [terminal, termSum, if_neg (by norm_num)]

lemma terminal_two_six_one : terminal 2 6 (wNode 2 6 1) 1 = ((729 / 2048 : ℝ) : ℂ) := by
  rw [terminal, termSum, if_pos (by norm_num), show (2 - 1) / 2 = 0 by norm_num, termF,
    vroot_two_one]
  push_cast
  norm_num

theorem margin_two_six :
    2 * ∑ h ∈ Ico 1 2, ‖wave 2 6 (wNode 2 6 1) h‖ +
        ∑ q ∈ range 2, ‖terminal 2 6 (wNode 2 6 1) q‖ <
      2 * (-1 : ℝ) ^ 1 * (wave 2 6 (wNode 2 6 1) 0).re := by
  rw [show Ico 1 2 = {1} by decide, sum_singleton, wave_two_six_one, sum_range_succ,
    sum_range_one, terminal_two_six_zero, terminal_two_six_one, wave_two_six_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 729 / 2048)]
  norm_num

-- `signG_of_wave_margin` with every hypothesis discharged, at `(2, 6, 1)`.
example : Ownership.SignG 2 6 1 :=
  signG_of_wave_margin (by norm_num) (by norm_num) le_rfl (by rw [ceil_six_two]; norm_num)
    margin_two_six

-- The sign of wave 0 at the same node: `(-1)^1 Re W_0 = 27/128 > 0`.
example : 0 < (-1 : ℝ) ^ 1 * (wave 2 6 (wNode 2 6 1) 0).re := by
  rw [wave_two_six_zero]; norm_num

-- `M_s > 0` at the forward node `(3, 6, 1)` (with `p_0 = 0`) and at the reversed node `(3, 6, 3)`,
-- from (G) at `(3, 6)` (`Main.condG_three_six`): the bridges are not vacuous in either direction.
example : 0 < Ms (T0 3 6 (wNode 3 6 1) 0)
    (FormulaFAll.rootSum 3 6 (Real.exp (-(((3 : ℕ) : ℝ) * wNode 3 6 1)))) 0 6 :=
  (Ms_pos_iff_signG (k := 3) (n := 6) (j := 1) (by norm_num) (by norm_num) le_rfl
    (by rw [Main.ceil_six_three]; norm_num) (by norm_num)).mpr
    (Main.condG_three_six 1 le_rfl (by rw [Main.ceil_six_three]; norm_num))

example : 0 < Ms (T0R 3 6 (wRev 3 6 3) 0)
    (Reversal.sumR 3 6 (Real.exp (-(((3 : ℕ) : ℝ) * wRev 3 6 3)))) 0 6 :=
  (Ms_rev_pos_iff_signG (k := 3) (n := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Main.ceil_six_three]; norm_num) (by norm_num)).mpr
    (Main.condG_three_six 3 (by norm_num) (by rw [Main.ceil_six_three]; norm_num))

-- The owner form on the one-node domain `{(3, 6, 1)}`.
example : Ownership.SignG 3 6 1 := by
  refine signG_of_Ms_pos (Dom := fun k n j => k = 3 ∧ n = 6 ∧ j = 1) ?_ ?_ 3 6 1 ⟨rfl, rfl, rfl⟩
  · rintro k n j ⟨rfl, rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, le_rfl, by rw [Main.ceil_six_three]; norm_num⟩
  · rintro k n j ⟨rfl, rfl, rfl⟩
    exact ⟨0, by norm_num, Or.inl ((Ms_pos_iff_signG (k := 3) (n := 6) (j := 1) (by norm_num)
      (by norm_num) le_rfl (by rw [Main.ceil_six_three]; norm_num) (by norm_num)).mpr
      (Main.condG_three_six 1 le_rfl (by rw [Main.ceil_six_three]; norm_num)))⟩

-- `signG_iff_sumR` at the reversed node `(3, 6, 3)`.
example : 0 < (-1 : ℝ) ^ (6 + 3) * (Reversal.sumR 3 6 ((gridR 3 6 3)⁻¹ ^ 3)).re :=
  (signG_iff_sumR (by norm_num) (by norm_num) (by norm_num)
    (by rw [Main.ceil_six_three]; norm_num)).mp
    (Main.condG_three_six 3 (by norm_num) (by rw [Main.ceil_six_three]; norm_num))

end Examples

end Hypersimplex.SignedBridge

/-! ## Not proved

Nothing the unit asked for is left unproved: (1) forward and reversed, (2) for `p ≠ 1` and for
every `p`, (3) in both readings (inner sum over `q < k - h`, and over `q ≤ n` padded, which needs no
hypothesis on `n` versus `k`), (4) with `p_h ∉ {0, 1}`, and (5) with the margin form and the bridges
to `Ownership.SignG` are all compiled above. Outside the unit, and not attempted: the analytic
choice `p = exp(L_s'(0)/k)` with `L_s` written with the analytic branch of `J_s` (the identities
here hold for every `p ∉ {0,1}`, so they hold for that one), and every analytic bound of the chapter.
-/

#print axioms Hypersimplex.SignedBridge.nthRootsFinset_eq_image_root
#print axioms Hypersimplex.SignedBridge.root_injOn
#print axioms Hypersimplex.SignedBridge.root_pow
#print axioms Hypersimplex.SignedBridge.root_ne_one
#print axioms Hypersimplex.SignedBridge.conj_root
#print axioms Hypersimplex.SignedBridge.binomial_resummation
#print axioms Hypersimplex.SignedBridge.binomial_resummation_all
#print axioms Hypersimplex.SignedBridge.binomial_resummation_one
#print axioms Hypersimplex.SignedBridge.section_quotient
#print axioms Hypersimplex.SignedBridge.section_quotient_rev
#print axioms Hypersimplex.SignedBridge.rootSum_eq_sum_root
#print axioms Hypersimplex.SignedBridge.sumR_eq_sum_root
#print axioms Hypersimplex.SignedBridge.termF_eq
#print axioms Hypersimplex.SignedBridge.termR_eq
#print axioms Hypersimplex.SignedBridge.regroup_by_wave
#print axioms Hypersimplex.SignedBridge.regroup_by_wave_padded
#print axioms Hypersimplex.SignedBridge.S_regroup_by_wave
#print axioms Hypersimplex.SignedBridge.regroup_by_wave_rev
#print axioms Hypersimplex.SignedBridge.exp_wOf
#print axioms Hypersimplex.SignedBridge.combined_form
#print axioms Hypersimplex.SignedBridge.wave_cut_resummation
#print axioms Hypersimplex.SignedBridge.rootSum_split_cut
#print axioms Hypersimplex.SignedBridge.pair_decomp
#print axioms Hypersimplex.SignedBridge.termSum_im
#print axioms Hypersimplex.SignedBridge.pair_margin
#print axioms Hypersimplex.SignedBridge.conjugate_waves
#print axioms Hypersimplex.SignedBridge.terminal_im
#print axioms Hypersimplex.SignedBridge.wave_eq
#print axioms Hypersimplex.SignedBridge.sign_margin
#print axioms Hypersimplex.SignedBridge.sign_of_margin
#print axioms Hypersimplex.SignedBridge.conjugate_waves_rev
#print axioms Hypersimplex.SignedBridge.terminalR_im
#print axioms Hypersimplex.SignedBridge.waveR_eq
#print axioms Hypersimplex.SignedBridge.sign_margin_rev
#print axioms Hypersimplex.SignedBridge.T0_wNode
#print axioms Hypersimplex.SignedBridge.T0R_wRev
#print axioms Hypersimplex.SignedBridge.signG_iff_rootSum
#print axioms Hypersimplex.SignedBridge.signG_iff_sumR
#print axioms Hypersimplex.SignedBridge.signG_of_wave_margin
#print axioms Hypersimplex.SignedBridge.signG_of_wave_margin_rev
#print axioms Hypersimplex.SignedBridge.wave_zero_sign
#print axioms Hypersimplex.SignedBridge.waveR_zero_sign
#print axioms Hypersimplex.SignedBridge.Ms_of_signed
#print axioms Hypersimplex.SignedBridge.Ms_pos_iff_signG
#print axioms Hypersimplex.SignedBridge.Ms_rev_pos_iff_signG
#print axioms Hypersimplex.SignedBridge.signG_of_Ms_pos
#print axioms Hypersimplex.SignedBridge.margin_two_six
