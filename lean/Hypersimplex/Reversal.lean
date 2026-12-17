import Mathlib
import Hypersimplex.Criterion
import Hypersimplex.GridSign
import Hypersimplex.Curvature

/-!
# The reversed orientation

This file proves the exact facts behind the reversed orientation of chapter 1 of
`PROOF-6.md` (lines 50, 61 to 68 and 90 to 97), and the small facts
about `D = n - ⌈n/k⌉` used with the reductions of chapter 10 (lines 1745 to 1759).

Notation: `S(x) = H(-x)/(1+x)^n` is `Criterion.S H n x`, and `Srev(x) = Hrev(-x)/(1+x)^n` is
`Criterion.S H.reverse n x`, where `Hrev = H.reverse` is the reciprocal polynomial
`X^D H(1/X)` with `D = natDegree H`.

* Part (1), lines 50 and 61 to 63. `Hrev(y) = y^D H(1/y)` for `y ≠ 0`; `natDegree Hrev = D` when
  `H(0) ≠ 0`; and for every `x > 0`, `Srev(x) = (-1)^D x^D / x^n · S(1/x)`, the first equality
  of (R) (also in the forms `x^(D-n)` with an integer power, and `(x^(n-D))⁻¹` when `D ≤ n`).
* Part (2), lines 94 to 96. The sign bridge: for `x > 0` and `j ≤ D`,
  `0 < (-1)^(D-j) Srev(1/x) ↔ 0 < (-1)^j S(x)`.
* Part (3), lines 64 to 68. For `v ≠ 0, 1` and `q ≤ n`,
  `(1/v)^q / (1 - 1/v)^n = (-1)^n v^(n-q) / (1-v)^n`; `v ↦ 1/v` maps the solutions of
  `v^l = -x` bijectively onto the solutions of `v^l = -1/x`; hence the root sums of (F) at `1/x`
  are `(-1)^n` times the root sums of (R) at `x`. As a consequence (not asked by the unit), the
  whole right side of (F) at `1/x` is `(-1)^n` times the sum in (R) at `x`, and (R) holds at `x`
  whenever (F) holds at `1/x` (`formulaR_of_formulaF`).
* Part (4), lines 69 to 73 and 90 to 93. The grid on the reversed half. For
  `1 ≤ j ≤ D - 1` with `c = n/k`, `m = ⌈c⌉₊`, `D = n - m`: (a) `j + c < n`, so the denominator of
  `r_j` is positive and `r_j > 0`; (b) either `2jk + n ≤ nk` (forward half, `r_j ≤ 1`), or else
  `u = n - c - j` satisfies `u ≥ 1`, `2u + c < n`, and
  `1 / r_j = sin(uπ/n)/sin((u+c)π/n)`; (c) `u ≥ m + 1 - c`, and `u = 1` exactly when `k ∣ n` and
  `j = D - 1`. Parts (b)'s identity and (c) hold at every node, not only on the reversed half.
  Also (line 93): `1/r_j` is the `Curvature.sineRatio`
  at `u`, and `Curvature.logRadius` at `u` equals `log r_j`.
* Part (5). For `k ≥ 2` and `n ≥ 4`, `D ≥ 2`; for `0 < k < n`, `m ≥ 2`; under `k ≥ 2`, `n ≥ 2k`:
  `n ≥ 4`, `m ≥ 2`, `D ≥ 2`, the node `j = 1` exists (`1 ≤ D - 1`), `D + m = n`,
  `c ≤ m < c + 1`, and `c = m ↔ k ∣ n`.

Hypotheses. Several theorems need less than the unit states, and are stated with what they need:
the identity of (1) needs only `natDegree H = D` (not `H(0) ≠ 0` nor `D ≤ n`; those are used for
`natDegree Hrev = D` and the `(x^(n-D))⁻¹` form, and the bundled theorem `reciprocal` takes all
three); part (4) needs only `0 < k` (not `k ≥ 2`, `n ≥ 2k`); the bijection of (3) holds for every
real `x` (only the sum identity needs `x > 0`); part (5)'s `D ≥ 2` needs `k ≥ 2` and `n ≥ 4` (not
`n ≥ 2k`).
-/

namespace Hypersimplex.Reversal

open Polynomial Hypersimplex Finset

noncomputable section

/-! ### Part (1): the reciprocal polynomial -/

/-- Part (1): `Hrev(y) = y^D H(1/y)` for `y ≠ 0`, with `D = natDegree H`. -/
theorem reverse_eval (H : ℝ[X]) {y : ℝ} (hy : y ≠ 0) :
    H.reverse.eval y = y ^ H.natDegree * H.eval (1 / y) := by
  have hy' : (1 / y) ≠ 0 := one_div_ne_zero hy
  let _ : Invertible (1 / y) := invertibleOfNonzero hy'
  have h := eval₂_reverse_mul_pow (RingHom.id ℝ) (1 / y) H
  have hinv : ⅟(1 / y) = y := by rw [invOf_eq_inv, one_div, inv_inv]
  rw [hinv, eval₂_id, eval₂_id] at h
  rw [← h, mul_comm, mul_assoc, ← mul_pow, one_div_mul_cancel hy, one_pow, mul_one]

/-- Part (1): if `H(0) ≠ 0` then `Hrev` has the same degree as `H`. -/
theorem natDegree_reverse_of_eval_zero_ne {H : ℝ[X]} (h0 : H.eval 0 ≠ 0) :
    H.reverse.natDegree = H.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero])),
    Nat.sub_zero]

/-- Part (1), the first equality of (R): `Srev(x) = (-1)^D x^D / x^n · S(1/x)` for `x > 0`. -/
theorem Srev_eq {H : ℝ[X]} {n D : ℕ} (hdeg : H.natDegree = D) {x : ℝ} (hx : 0 < x) :
    Criterion.S H.reverse n x = (-1) ^ D * x ^ D / x ^ n * Criterion.S H n (1 / x) := by
  unfold Criterion.S
  rw [reverse_eval H (neg_ne_zero.mpr hx.ne'), hdeg, one_div_neg_eq_neg_one_div, neg_pow]
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : (1 + x) ≠ 0 := by positivity
  have h2 : (1 + 1 / x) = (1 + x) / x := by field_simp; ring
  rw [h2, div_pow]
  field_simp

/-- Part (1) with the integer power of the text: `Srev(x) = (-1)^D x^(D-n) S(1/x)`. -/
theorem Srev_eq_zpow {H : ℝ[X]} {n D : ℕ} (hdeg : H.natDegree = D) {x : ℝ} (hx : 0 < x) :
    Criterion.S H.reverse n x = (-1) ^ D * x ^ ((D : ℤ) - n) * Criterion.S H n (1 / x) := by
  rw [Srev_eq hdeg hx, zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast, mul_div_assoc]

/-- Part (1) when `D ≤ n`: `Srev(x) = (-1)^D (x^(n-D))⁻¹ S(1/x)`. -/
theorem Srev_eq_inv_pow {H : ℝ[X]} {n D : ℕ} (hdeg : H.natDegree = D) (hDn : D ≤ n) {x : ℝ}
    (hx : 0 < x) :
    Criterion.S H.reverse n x = (-1) ^ D * (x ^ (n - D))⁻¹ * Criterion.S H n (1 / x) := by
  rw [Srev_eq hdeg hx]
  have hx0 : x ≠ 0 := hx.ne'
  have hpow : x ^ n = x ^ D * x ^ (n - D) := by rw [← pow_add, Nat.add_sub_cancel' hDn]
  rw [hpow]
  field_simp

/-- **Part (1), bundled with the unit's hypotheses.** Let `H` have degree `D`, `H(0) ≠ 0` and
`D ≤ n`. Then `Hrev` has degree `D`, `Hrev(y) = y^D H(1/y)` for `y ≠ 0`, and for every `x > 0`,
`Srev(x) = (-1)^D x^D / x^n · S(1/x) = (-1)^D (x^(n-D))⁻¹ S(1/x)`. -/
theorem reciprocal {H : ℝ[X]} {n D : ℕ} (hdeg : H.natDegree = D) (h0 : H.eval 0 ≠ 0)
    (hDn : D ≤ n) :
    H.reverse.natDegree = D ∧
    (∀ y : ℝ, y ≠ 0 → H.reverse.eval y = y ^ D * H.eval (1 / y)) ∧
    (∀ x : ℝ, 0 < x →
      Criterion.S H.reverse n x = (-1) ^ D * x ^ D / x ^ n * Criterion.S H n (1 / x) ∧
      Criterion.S H.reverse n x = (-1) ^ D * (x ^ (n - D))⁻¹ * Criterion.S H n (1 / x)) := by
  refine ⟨by rw [natDegree_reverse_of_eval_zero_ne h0, hdeg], fun y hy => ?_, fun x hx =>
    ⟨Srev_eq hdeg hx, Srev_eq_inv_pow hdeg hDn hx⟩⟩
  rw [reverse_eval H hy, hdeg]

/-! ### Part (2): the sign bridge -/

/-- **Part (2)**: for `x > 0` and `j ≤ D`,
`0 < (-1)^(D-j) Srev(1/x) ↔ 0 < (-1)^j S(x)`. -/
theorem sign_bridge {H : ℝ[X]} {n D j : ℕ} (hdeg : H.natDegree = D) (hjD : j ≤ D) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1) ^ (D - j) * Criterion.S H.reverse n (1 / x) ↔ 0 < (-1) ^ j * Criterion.S H n x := by
  have hx1 : 0 < 1 / x := by positivity
  rw [Srev_eq hdeg hx1, one_div_one_div]
  have hP : 0 < (1 / x) ^ D / (1 / x) ^ n := by positivity
  have hsign : ((-1 : ℝ) ^ (D - j)) * (-1) ^ D = (-1) ^ j := by
    rw [← pow_add]
    have : D - j + D = j + 2 * (D - j) := by omega
    rw [this, pow_add, pow_mul]; norm_num
  have : (-1 : ℝ) ^ (D - j) * ((-1) ^ D * (1 / x) ^ D / (1 / x) ^ n * Criterion.S H n x) =
      ((1 / x) ^ D / (1 / x) ^ n) * ((-1) ^ j * Criterion.S H n x) := by
    rw [← hsign]; ring
  rw [this]
  exact mul_pos_iff_of_pos_left hP

/-! ### Part (3): reciprocal roots -/

/-- Part (3), the termwise identity: for `v ≠ 0, 1`, `w = 1/v` and `q ≤ n`,
`w^q / (1 - w)^n = (-1)^n v^(n-q) / (1 - v)^n`. -/
theorem inv_term {v : ℂ} (hv0 : v ≠ 0) (hv1 : v ≠ 1) {n q : ℕ} (hq : q ≤ n) :
    (1 / v) ^ q / (1 - 1 / v) ^ n = (-1) ^ n * v ^ (n - q) / (1 - v) ^ n := by
  have hs : (1 : ℂ) - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have e1 : (1 : ℂ) - 1 / v = (-1) * (1 - v) / v := by field_simp; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left, e1]
  simp only [div_pow, mul_pow, one_pow]
  have hsq : ((-1 : ℂ) ^ (q + d)) * (-1) ^ (q + d) = 1 := by
    rw [← mul_pow]; norm_num
  generalize (-1 : ℂ) ^ (q + d) = s at hsq ⊢
  have hne : s ≠ 0 := by rintro rfl; simp at hsq
  rw [pow_add, pow_add]
  field_simp
  linear_combination -hsq

/-- A solution of `v^l = -x` with `x > 0` is not `0`. -/
lemma ne_zero_of_mem {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) : v ≠ 0 := by
  rw [mem_nthRootsFinset hl] at hv
  rintro rfl
  rw [zero_pow hl.ne'] at hv
  have := congrArg Complex.re hv
  simp at this
  linarith

/-- A solution of `v^l = -x` with `x > 0` is not `1`. -/
lemma ne_one_of_mem {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) : v ≠ 1 := by
  rw [mem_nthRootsFinset hl] at hv
  rintro rfl
  rw [one_pow] at hv
  have := congrArg Complex.re hv
  simp at this
  linarith

/-- If `v^l = -x` then `(1/v)^l = -(1/x)`. -/
lemma one_div_mem {l : ℕ} (hl : 0 < l) {x : ℝ} {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) :
    1 / v ∈ nthRootsFinset l (-(((1 / x : ℝ)) : ℂ)) := by
  rw [mem_nthRootsFinset hl] at hv ⊢
  rw [div_pow, one_pow, hv]
  push_cast
  rw [one_div_neg_eq_neg_one_div]

/-- Part (3): `v ↦ 1/v` maps the solutions of `v^l = -x` onto the solutions of `v^l = -1/x`
(for every real `x`; the unit's hypothesis `x > 0` is not needed). -/
theorem image_one_div_nthRootsFinset {l : ℕ} (hl : 1 ≤ l) (x : ℝ) :
    (nthRootsFinset l (-(x : ℂ))).image (fun v => 1 / v) =
      nthRootsFinset l (-(((1 / x : ℝ)) : ℂ)) := by
  have hl' : 0 < l := hl
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact one_div_mem hl' hv
  · intro hw
    have h := one_div_mem hl' hw
    rw [one_div_one_div] at h
    exact Finset.mem_image.mpr ⟨1 / w, h, one_div_one_div w⟩

/-- Part (3): `v ↦ 1/v` is a bijection from the solutions of `v^l = -x` to those of
`v^l = -1/x`. -/
theorem bijOn_one_div {l : ℕ} (hl : 1 ≤ l) (x : ℝ) :
    Set.BijOn (fun v : ℂ => 1 / v) (nthRootsFinset l (-(x : ℂ)) : Set ℂ)
      (nthRootsFinset l (-(((1 / x : ℝ)) : ℂ)) : Set ℂ) := by
  have hinj : Set.InjOn (fun v : ℂ => 1 / v) (nthRootsFinset l (-(x : ℂ)) : Set ℂ) := by
    intro a _ b _ hab
    simpa using hab
  refine ⟨?_, hinj, ?_⟩
  · intro v hv
    exact one_div_mem hl hv
  · intro w hw
    have h := (image_one_div_nthRootsFinset hl x).symm ▸ hw
    rw [Finset.mem_coe] at h
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp h
    exact ⟨v, hv, hvw⟩

/-- **Part (3)**: for `l ≥ 1`, `x > 0` and `q ≤ n`,
`∑_{w^l = -1/x} w^q/(1-w)^n = (-1)^n ∑_{v^l = -x} v^(n-q)/(1-v)^n`. -/
theorem sum_reciprocal {l : ℕ} (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) {n q : ℕ} (hq : q ≤ n) :
    ∑ w ∈ nthRootsFinset l (-(((1 / x : ℝ)) : ℂ)), w ^ q / (1 - w) ^ n =
      (-1) ^ n * ∑ v ∈ nthRootsFinset l (-(x : ℂ)), v ^ (n - q) / (1 - v) ^ n := by
  classical
  rw [← image_one_div_nthRootsFinset hl x, Finset.sum_image (bijOn_one_div hl x).injOn,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [inv_term (ne_zero_of_mem hl hx hv) (ne_one_of_mem hl hx hv) hq, mul_div_assoc]

/-- The right side of formula (F) at `y`, in the form of `RootFilter.formulaF`. -/
def rhsF (k n : ℕ) (y : ℝ) : ℂ :=
  ∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    ∑ v ∈ nthRootsFinset (k - q) (-(y : ℂ)), v ^ q / (1 - v) ^ n

/-- The sum in formula (R) at `x` (without its prefactor `(-1)^(D+n) x^(-m)`). -/
def sumR (k n : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
    ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ (n - q) / (1 - v) ^ n

/-- Part (3), summed over the sections: for `k ≤ n` and `x > 0`, the right side of (F) at `1/x`
is `(-1)^n` times the sum of (R) at `x`. -/
theorem rhsF_one_div {k n : ℕ} (hkn : k ≤ n) {x : ℝ} (hx : 0 < x) :
    rhsF k n (1 / x) = (-1) ^ n * sumR k n x := by
  unfold rhsF sumR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hqk : q < k := Finset.mem_range.mp hq
  rw [sum_reciprocal (by omega) hx (by omega : q ≤ n)]
  ring

/-- Formula (R) from formula (F) at `1/x`: if `S(1/x)` equals the right side of (F) at `1/x`,
then `Srev(x) = (-1)^(D+n) x^(-m) ∑_q (-1)^q C(n,q)/(k-q) ∑_{v^(k-q)=-x} v^(n-q)/(1-v)^n`
with `m = n - D`. (Formula (F) itself is proved in `RootFilter.lean` only for `0 < 1/x < 1`.) -/
theorem formulaR_of_formulaF {H : ℝ[X]} {k n D m : ℕ} (hdeg : H.natDegree = D) (hDm : D + m = n)
    (hkn : k ≤ n) {x : ℝ} (hx : 0 < x) (hF : (Criterion.S H n (1 / x) : ℂ) = rhsF k n (1 / x)) :
    (Criterion.S H.reverse n x : ℂ) =
      (-1) ^ (D + n) * (((x ^ m)⁻¹ : ℝ) : ℂ) * sumR k n x := by
  rw [Srev_eq_inv_pow hdeg (by omega) hx, (by omega : n - D = m)]
  push_cast
  rw [hF, rhsF_one_div hkn hx, pow_add]
  ring

/-! ### Part (4): the grid on the reversed half -/

/-- The node range `1 ≤ j ≤ D - 1`, `D = n - ⌈n/k⌉₊`, as one inequality over `ℕ`. -/
lemma node_add_le {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    j + ⌈(n : ℝ) / k⌉₊ + 1 ≤ n := by omega

lemma node_add_le_real {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (j : ℝ) + ⌈(n : ℝ) / k⌉₊ + 1 ≤ n := by
  exact_mod_cast node_add_le hj hjD

lemma node_n_pos {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) : 0 < n := by
  have := node_add_le hj hjD; omega

/-- Part (4a): `j + c < n` at every node. -/
theorem node_add_c_lt {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (j : ℝ) + n / k < n := by
  have h1 := node_add_le_real hj hjD
  have h2 := Nat.le_ceil ((n : ℝ) / k)
  linarith

/-- Part (4a) in the form of the hypothesis of `GridSign.lean`: `j k + n < n k`. -/
theorem node_mul_lt {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    j * k + n < n * k := by
  have h := node_add_c_lt hj hjD
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : ((j : ℝ) + n / k) * k < n * k := mul_lt_mul_of_pos_right h hk'
  rw [add_mul, div_mul_cancel₀ _ hk'.ne'] at h'
  exact_mod_cast h'

/-- **Part (4a)**: at every node `1 ≤ j ≤ D - 1`, `j + c < n`, `j k + n < n k`, the denominator
`sin((j+c)π/n)` of `r_j` is positive, and `r_j > 0`. -/
theorem grid_node {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (j : ℝ) + n / k < n ∧ j * k + n < n * k ∧
      0 < Real.sin (((j : ℝ) + n / k) * Real.pi / n) ∧ 0 < gridR k n j := by
  have h1 := node_add_c_lt hj hjD
  have h2 := node_mul_lt hk hj hjD
  have hn : (0 : ℝ) < n := by exact_mod_cast node_n_pos hj hjD
  refine ⟨h1, h2, ?_, gridR_pos hj h2⟩
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < (j : ℝ) + n / k := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      positivity
    positivity
  · rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

/-- The reversed coordinate, for every `j` (`n > 0`): with `u = n - c - j`,
`1 / r_j = sin(uπ/n) / sin((u+c)π/n)`. -/
theorem one_div_gridR {k n : ℕ} (hn : 0 < n) (j : ℕ) :
    1 / gridR k n j =
      Real.sin (((n : ℝ) - n / k - j) * Real.pi / n) /
        Real.sin ((((n : ℝ) - n / k - j) + n / k) * Real.pi / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ((n : ℝ) - n / k - j) * Real.pi / n = Real.pi - ((j : ℝ) + n / k) * Real.pi / n := by
    field_simp; ring
  have e2 : (((n : ℝ) - n / k - j) + n / k) * Real.pi / n = Real.pi - j * Real.pi / n := by
    field_simp; ring
  rw [e1, e2, Real.sin_pi_sub, Real.sin_pi_sub, gridR, one_div_div]

/-- Part (4c), first half, at every node: `u = n - c - j ≥ m + 1 - c`. -/
theorem reversed_coord_ge {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (⌈(n : ℝ) / k⌉₊ : ℝ) + 1 - n / k ≤ (n : ℝ) - n / k - j := by
  have h1 := node_add_le_real hj hjD
  linarith

/-- At every node, `u = n - c - j ≥ 1`. -/
theorem reversed_coord_ge_one {k n j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    1 ≤ (n : ℝ) - n / k - j := by
  have h1 := reversed_coord_ge hj hjD
  have h2 := Nat.le_ceil ((n : ℝ) / k)
  linarith

/-- Part (4c), second half, at every node: `u = 1` exactly when `k ∣ n` and `j = D - 1`. -/
theorem reversed_coord_eq_one_iff {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (n : ℝ) - n / k - j = 1 ↔ k ∣ n ∧ j = n - ⌈(n : ℝ) / k⌉₊ - 1 := by
  have hle := node_add_le hj hjD
  have h1 := node_add_le_real hj hjD
  have h2 := Nat.le_ceil ((n : ℝ) / k)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · intro hu
    have hc : (n : ℝ) / k = ⌈(n : ℝ) / k⌉₊ := by linarith
    have hj' : (j : ℝ) + ⌈(n : ℝ) / k⌉₊ + 1 = n := by linarith
    have hjn : j + ⌈(n : ℝ) / k⌉₊ + 1 = n := by exact_mod_cast hj'
    refine ⟨⟨⌈(n : ℝ) / k⌉₊, ?_⟩, by omega⟩
    have : (n : ℝ) = k * ⌈(n : ℝ) / k⌉₊ := by
      rw [← hc]; field_simp
    exact_mod_cast this
  · rintro ⟨⟨t, rfl⟩, hjeq⟩
    have hc : ((k * t : ℕ) : ℝ) / k = t := by push_cast; field_simp
    rw [hc, Nat.ceil_natCast] at hjeq
    have hjt : j + t + 1 = k * t := by
      rw [hc, Nat.ceil_natCast] at hle; omega
    have hjt' : (j : ℝ) + t + 1 = ((k * t : ℕ) : ℝ) := by exact_mod_cast hjt
    rw [hc]
    linarith

/-- **Part (4b)**: at every node `1 ≤ j ≤ D - 1`, either `2jk + n ≤ nk` (the forward half, where
`r_j ≤ 1`), or else `nk < 2jk + n`, `r_j > 1`, and `u = n - c - j` satisfies `u ≥ 1`,
`2u + c < n`, and `1 / r_j = sin(uπ/n)/sin((u+c)π/n)`. -/
theorem grid_halves {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    (2 * j * k + n ≤ n * k ∧ gridR k n j ≤ 1) ∨
    (n * k < 2 * j * k + n ∧ 1 < gridR k n j ∧
      1 ≤ (n : ℝ) - n / k - j ∧ 2 * ((n : ℝ) - n / k - j) + n / k < n ∧
      1 / gridR k n j =
        Real.sin (((n : ℝ) - n / k - j) * Real.pi / n) /
          Real.sin ((((n : ℝ) - n / k - j) + n / k) * Real.pi / n)) := by
  have hjk := node_mul_lt hk hj hjD
  have hn := node_n_pos hj hjD
  by_cases h : 2 * j * k + n ≤ n * k
  · exact Or.inl ⟨h, (gridR_le_one_iff hj hjk).mpr h⟩
  · right
    have h' : n * k < 2 * j * k + n := by omega
    refine ⟨h', ?_, reversed_coord_ge_one hj hjD, ?_, one_div_gridR hn j⟩
    · exact lt_of_not_ge (fun h2 => h ((gridR_le_one_iff hj hjk).mp h2))
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hr : ((n * k : ℕ) : ℝ) < ((2 * j * k + n : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at hr
      have : (n : ℝ) < 2 * j + n / k := by
        rw [← sub_pos]
        have : (2 * (j : ℝ) + n / k - n) * k = 2 * j * k + n - n * k := by
          field_simp
        have h3 : 0 < (2 * (j : ℝ) + n / k - n) * k := by rw [this]; linarith
        exact pos_of_mul_pos_left h3 hk'.le
      linarith

/-- **Part (4), bundled.** For `k > 0` and every node `1 ≤ j ≤ D - 1` (`c = n/k`, `m = ⌈c⌉₊`,
`D = n - m`, `u = n - c - j`): (a) `j + c < n` and `r_j > 0`; (b) the forward half
`2jk + n ≤ nk` holds, or `u ≥ 1`, `2u + c < n` and `1/r_j = sin(uπ/n)/sin((u+c)π/n)`;
(c) `u ≥ m + 1 - c`, and `u = 1 ↔ (k ∣ n ∧ j = D - 1)`. -/
theorem grid_reversed_half {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    ((j : ℝ) + n / k < n ∧ 0 < Real.sin (((j : ℝ) + n / k) * Real.pi / n) ∧ 0 < gridR k n j) ∧
    (2 * j * k + n ≤ n * k ∨
      (1 ≤ (n : ℝ) - n / k - j ∧ 2 * ((n : ℝ) - n / k - j) + n / k < n ∧
        1 / gridR k n j =
          Real.sin (((n : ℝ) - n / k - j) * Real.pi / n) /
            Real.sin ((((n : ℝ) - n / k - j) + n / k) * Real.pi / n))) ∧
    ((⌈(n : ℝ) / k⌉₊ : ℝ) + 1 - n / k ≤ (n : ℝ) - n / k - j ∧
      ((n : ℝ) - n / k - j = 1 ↔ k ∣ n ∧ j = n - ⌈(n : ℝ) / k⌉₊ - 1)) := by
  obtain ⟨a1, _, a3, a4⟩ := grid_node hk hj hjD
  refine ⟨⟨a1, a3, a4⟩, ?_, reversed_coord_ge hj hjD, reversed_coord_eq_one_iff hk hj hjD⟩
  rcases grid_halves hk hj hjD with h | ⟨_, _, b1, b2, b3⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨b1, b2, b3⟩

/-! ### Part (4), link with `Curvature.lean` (line 93) -/

/-- The grid radius is the `Curvature.sineRatio` at `u = j`. -/
theorem curvature_sineRatio_forward (k n j : ℕ) :
    Curvature.sineRatio n ((n : ℝ) / k) j = gridR k n j := rfl

/-- Line 93: the sine ratio at the reversed coordinate `u = n - c - j` is `1 / r_j`. -/
theorem curvature_sineRatio_reversed {k n : ℕ} (hn : 0 < n) (j : ℕ) :
    Curvature.sineRatio n ((n : ℝ) / k) ((n : ℝ) - n / k - j) = 1 / gridR k n j :=
  (one_div_gridR hn j).symm

/-- Line 92: the log radius at the reversed coordinate is `log r_j` (and `-log r_j` at `u = j`). -/
theorem curvature_logRadius_reversed {k n : ℕ} (hn : 0 < n) (j : ℕ) :
    Curvature.logRadius n ((n : ℝ) / k) ((n : ℝ) - n / k - j) = Real.log (gridR k n j) ∧
    Curvature.logRadius n ((n : ℝ) / k) j = -Real.log (gridR k n j) := by
  refine ⟨?_, rfl⟩
  unfold Curvature.logRadius
  rw [curvature_sineRatio_reversed hn j, one_div, Real.log_inv, neg_neg]

/-! ### Part (5): small facts about `m` and `D` -/

/-- For `0 < k < n`, `m = ⌈n/k⌉₊ ≥ 2`. -/
theorem two_le_ceil {k n : ℕ} (hk : 0 < k) (hkn : k < n) : 2 ≤ ⌈(n : ℝ) / k⌉₊ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have : ((1 : ℕ) : ℝ) < (n : ℝ) / k := by
    rw [Nat.cast_one, lt_div_iff₀ hk']; linarith
  exact Nat.lt_ceil.mpr this

/-- For `k ≥ 2` and `n ≥ 4`, `D = n - ⌈n/k⌉₊ ≥ 2`. -/
theorem two_le_D {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) : 2 ≤ n - ⌈(n : ℝ) / k⌉₊ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (n : ℝ) / k ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have := Nat.ceil_le.mpr hc
  omega

/-- **Part (5)**: for `k ≥ 2` and `n ≥ 2k` (`c = n/k`, `m = ⌈c⌉₊`, `D = n - m`): `n ≥ 4`,
`m ≥ 2`, `D ≥ 2`, the node `j = 1` exists (`1 ≤ D - 1`), `D + m = n`, `c ≤ m < c + 1`, and
`c = m` exactly when `k ∣ n`. -/
theorem D_facts {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    4 ≤ n ∧ 2 ≤ ⌈(n : ℝ) / k⌉₊ ∧ 2 ≤ n - ⌈(n : ℝ) / k⌉₊ ∧ 1 ≤ n - ⌈(n : ℝ) / k⌉₊ - 1 ∧
    (n - ⌈(n : ℝ) / k⌉₊) + ⌈(n : ℝ) / k⌉₊ = n ∧
    (n : ℝ) / k ≤ ⌈(n : ℝ) / k⌉₊ ∧ (⌈(n : ℝ) / k⌉₊ : ℝ) < n / k + 1 ∧
    ((n : ℝ) / k = ⌈(n : ℝ) / k⌉₊ ↔ k ∣ n) := by
  have hn4 : 4 ≤ n := by omega
  have hD := two_le_D hk hn4
  have hk' : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact this.ne'
  refine ⟨hn4, two_le_ceil (by omega) (by omega), hD, by omega, by omega,
    Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), ?_⟩
  constructor
  · intro hc
    refine ⟨⌈(n : ℝ) / k⌉₊, ?_⟩
    have : (n : ℝ) = k * ⌈(n : ℝ) / k⌉₊ := by
      rw [← hc]; field_simp
    exact_mod_cast this
  · rintro ⟨t, rfl⟩
    have hc : ((k * t : ℕ) : ℝ) / k = t := by push_cast; field_simp
    rw [hc, Nat.ceil_natCast]

/-! ### Non-vacuity: every main theorem at concrete numbers -/

section Examples

-- Part (1) at `H = X + 1` (degree 1, `H(0) = 1`), `n = 2`, `x = 2`.
example : Criterion.S (X + C 1 : ℝ[X]).reverse 2 2 =
    (-1) ^ 1 * 2 ^ 1 / 2 ^ 2 * Criterion.S (X + C 1 : ℝ[X]) 2 (1 / 2) :=
  ((reciprocal (natDegree_X_add_C (1 : ℝ)) (by simp) (by norm_num : 1 ≤ 2)).2.2 2
    (by norm_num)).1

-- Part (2) at the same `H`, `D = 1`, `j = 1`, `x = 2`.
example : 0 < (-1) ^ (1 - 1) * Criterion.S (X + C 1 : ℝ[X]).reverse 2 (1 / 2) ↔
    0 < (-1) ^ 1 * Criterion.S (X + C 1 : ℝ[X]) 2 2 :=
  sign_bridge (natDegree_X_add_C (1 : ℝ)) le_rfl (by norm_num)

-- Part (3) at `l = 2`, `x = 2`, `n = 3`, `q = 1`.
example : ∑ w ∈ nthRootsFinset 2 (-(((1 / 2 : ℝ)) : ℂ)), w ^ 1 / (1 - w) ^ 3 =
    (-1) ^ 3 * ∑ v ∈ nthRootsFinset 2 (-((2 : ℝ) : ℂ)), v ^ (3 - 1) / (1 - v) ^ 3 :=
  sum_reciprocal (by norm_num) (by norm_num) (by norm_num)

-- Part (3), summed: (R) from (F) at `k = 2`, `n = 4`, `D = 2`, `m = 2`, `x = 3`
-- for `H = X^2 + 2X + 1`, given (F) at `1/3`.
example (hF : (Criterion.S (X ^ 2 + C 2 * X + C 1 : ℝ[X]) 4 (1 / 3) : ℂ) = rhsF 2 4 (1 / 3)) :
    (Criterion.S (X ^ 2 + C 2 * X + C 1 : ℝ[X]).reverse 4 3 : ℂ) =
      (-1) ^ (2 + 4) * (((3 ^ 2)⁻¹ : ℝ) : ℂ) * sumR 2 4 3 :=
  formulaR_of_formulaF (by compute_degree!) (by norm_num) (by norm_num) (by norm_num) hF

lemma ceil_seven_thirds : ⌈((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

lemma ceil_six_halves : ⌈((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

-- Part (4) at `k = 3`, `n = 7` (`c = 7/3`, `m = 3`, `D = 4`), node `j = 3`, which lies on the
-- reversed half (`2·3·3 + 7 = 25 > 21`), with `u = 7 - 7/3 - 3 = 5/3`.
example : 1 ≤ ((7 : ℕ) : ℝ) - (7 : ℕ) / (3 : ℕ) - (3 : ℕ) ∧
    2 * (((7 : ℕ) : ℝ) - (7 : ℕ) / (3 : ℕ) - (3 : ℕ)) + (7 : ℕ) / (3 : ℕ) < (7 : ℕ) ∧
    1 / gridR 3 7 3 =
      Real.sin ((((7 : ℕ) : ℝ) - (7 : ℕ) / (3 : ℕ) - (3 : ℕ)) * Real.pi / (7 : ℕ)) /
        Real.sin (((((7 : ℕ) : ℝ) - (7 : ℕ) / (3 : ℕ) - (3 : ℕ)) + (7 : ℕ) / (3 : ℕ)) *
          Real.pi / (7 : ℕ)) := by
  have hjD : (3 : ℕ) ≤ 7 - ⌈((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊ - 1 := by
    rw [ceil_seven_thirds]
  rcases (grid_reversed_half (k := 3) (n := 7) (j := 3) (by norm_num) (by norm_num) hjD).2.1
    with h | h
  · norm_num at h
  · exact h

-- Part (4c) at `k = 2`, `n = 6` (`k ∣ n`, `m = 3`, `D = 3`), node `j = D - 1 = 2`: `u = 1`.
example : ((6 : ℕ) : ℝ) - (6 : ℕ) / (2 : ℕ) - (2 : ℕ) = 1 := by
  have hjD : (2 : ℕ) ≤ 6 - ⌈((6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ - 1 := by
    rw [ceil_six_halves]
  refine ((grid_reversed_half (k := 2) (n := 6) (j := 2) (by norm_num) (by norm_num)
    hjD).2.2.2).mpr ⟨by norm_num, ?_⟩
  rw [ceil_six_halves]

-- Part (5) at `k = 2`, `n = 4`: `D = 2`, one node.
example : 2 ≤ 4 - ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ ∧ 1 ≤ 4 - ⌈((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ - 1 :=
  ⟨(D_facts (k := 2) (n := 4) le_rfl le_rfl).2.2.1, (D_facts (k := 2) (n := 4) le_rfl le_rfl).2.2.2.1⟩

end Examples

end

end Hypersimplex.Reversal

#print axioms Hypersimplex.Reversal.reverse_eval
#print axioms Hypersimplex.Reversal.natDegree_reverse_of_eval_zero_ne
#print axioms Hypersimplex.Reversal.Srev_eq
#print axioms Hypersimplex.Reversal.Srev_eq_zpow
#print axioms Hypersimplex.Reversal.Srev_eq_inv_pow
#print axioms Hypersimplex.Reversal.reciprocal
#print axioms Hypersimplex.Reversal.sign_bridge
#print axioms Hypersimplex.Reversal.inv_term
#print axioms Hypersimplex.Reversal.image_one_div_nthRootsFinset
#print axioms Hypersimplex.Reversal.bijOn_one_div
#print axioms Hypersimplex.Reversal.sum_reciprocal
#print axioms Hypersimplex.Reversal.rhsF_one_div
#print axioms Hypersimplex.Reversal.formulaR_of_formulaF
#print axioms Hypersimplex.Reversal.grid_node
#print axioms Hypersimplex.Reversal.one_div_gridR
#print axioms Hypersimplex.Reversal.reversed_coord_ge
#print axioms Hypersimplex.Reversal.reversed_coord_ge_one
#print axioms Hypersimplex.Reversal.reversed_coord_eq_one_iff
#print axioms Hypersimplex.Reversal.grid_halves
#print axioms Hypersimplex.Reversal.grid_reversed_half
#print axioms Hypersimplex.Reversal.curvature_sineRatio_forward
#print axioms Hypersimplex.Reversal.curvature_sineRatio_reversed
#print axioms Hypersimplex.Reversal.curvature_logRadius_reversed
#print axioms Hypersimplex.Reversal.two_le_ceil
#print axioms Hypersimplex.Reversal.two_le_D
#print axioms Hypersimplex.Reversal.D_facts
