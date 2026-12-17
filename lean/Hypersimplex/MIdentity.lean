import Hypersimplex.PolePoly
import Hypersimplex.Main
import Hypersimplex.Ownership

/-!
# The normalized contour quantity `M`, and `M > 0` if and only if (G)

PROOF-6.md, chapter 1, lines 163 to 184 (the end of the section "Pole polynomial and its
integral").

Setting: naturals `n ≥ 2`, `1 ≤ k ≤ n - 1`; a real `a`; the poles `z_h = a + i(2h+1)π`
(`PoleSum.zpole a h`) for natural `h`; `R_0 = |a + iπ|` (`R0`); a real `σ` in the pole gap
`-n/(n-k) < σ < n/k`; the tilted slopes `ξ_i = b_i/(1 + b_i σ)` and `A_s = Σ_i ξ_i²` (`Asum`,
built on `ContourIdentity.tilted`); `v = aσ/n`; and `EJ(v) = exp((n/2 - k) v) (v/(2 sinh(v/2)))^n`
with `EJ(0) = 1`, which is `exp(n J(v))` for `J(v) = αv + log(v/(2 sinh(v/2)))`, `α = 1/2 - k/n`.

What the file proves, in plain words.

* `EJ_pos`: `EJ(v) > 0` for every real `v`. `EJ_eq_exp_nJ`: for `v ≠ 0` and `n ≥ 1` it is
  `exp(n J(v))` with `PoleSum.Jfun` (the principal logarithm is harmless here, the argument of
  the logarithm is a positive real).
* (1) `pole_pair`: `z_(-h-1)` is the complex conjugate of `z_h` (`zpole_conj`), `Q` has real
  coefficients (`Qpoly_conj`), so the series `Σ_{h ≥ 0} Q(z_h)/z_h^n` converges and
  `Σ_{l ∈ ℤ} Q(z_l)/z_l^n = 2 Re Σ_{h ≥ 0} Q(z_h)/z_h^n` (line 171).
* (2) `M k n a σ j` is defined exactly as on lines 174-175:
  `M = (-1)^(j+1) (√A_s/2) Re Σ_{h ≥ 0} (R_0/z_h)^n ∫ [K(σ+iy)/K(σ)] T(z_h(σ+iy)/n) EJ(v)⁻¹ dy`,
  with `K = ContourIdentity.kernel n k` and `T = PolePoly.Tpoly k n` (the Todd polynomial).
* (3) `M_normalization` (line 179): for every real `a` and every `σ` in the gap,
  `M = (-1)^j H(-e^(-a)) π √A_s R_0^n / (2 (1+e^(-a))^n e^a (n-1)! K(σ) EJ(v))`, with `H` the
  numerator read over `ℝ`. Route: `PolePoly.kernel_integral` at `z = z_h` evaluates each integral
  as `(2π/(n-1)!) Q(z_h)`; then (1); then `PoleSum.pole_sum_real`.
* (4) `M_pos_iff` / `M_pos_iff_signG` (lines 182-184): at a grid node `a = aGrid k n j`
  (`exp(-a) = r_j^k`, `exp_neg_aGrid`), for every `σ` in the gap,
  `0 < M ↔ 0 < (-1)^j H(-r_j^k) ↔ Ownership.SignG k n j`. The removed factor
  `π √A_s R_0^n / (2 (1+x_j)^n e^a (n-1)! K(σ) EJ(v))` is positive (`Mfactor_pos`: `Real.pi_pos`,
  `ContourIdentity.sum_tilted_sq_pos`, `R0_pos`, `ContourIdentity.kernel_pos`, `EJ_pos`,
  `Real.exp_pos`, `Nat.factorial_pos`). Both halves of the grid and the central tie are covered,
  since the pole sum holds for every real `a`.
* (5) `signG_of_M_pos` and `owner_signG_of_M_pos`: the bridge for the contour owners. If at every
  node of a set of triples there is some `σ` in the gap with `M > 0`, then `SignG` holds there.
  `signG_of_M_pos_choice` is the same with a chosen `σ` per node (a remark: the contour
  chapters choose the real saddle; nothing here depends on the choice).
* (6) `Mseries_eq_integral_tsum` and `M_eq_integral_tsum`: the interchange of lines 163-166. For
  every real `a` and `σ` in the gap, the series `Σ_{h ≥ 0} F_h(y)` of the integrands (`Fterm`)
  converges at every `y`, its sum is integrable, and `Σ_h ∫ F_h = ∫ Σ_h F_h`, so `M` is one
  integral of a series. The proof splits `F_h` over the Todd degrees `p ≤ n - 2`
  (`Fterm_eq_sum`): at each degree `Σ_h |z_h|^(p-n)` converges because `n - p ≥ 2`
  (`summable_zpole_nat`, from `PoleSum.summable_zpole`) and the rational monomial
  `K(σ+iy)((σ+iy)/n)^p` is integrable (`ContourIdentity.residue_formula`). No dominated
  convergence is needed: after the split every step is a finite sum.

Hypotheses: (1) and the definitions need none. (3) and (6) take exactly `1 ≤ k ≤ n - 1` and the
gap. (4) is stated in two forms: `M_pos_iff` with `1 ≤ k < n` and the node range
`1 ≤ j < n - ⌈n/k⌉` (weaker than the unit's `3 ≤ k`, `2k ≤ n`), and `M_pos_iff_signG` with
exactly the unit's hypotheses `3 ≤ k`, `2k ≤ n`, `1 ≤ j < n - ⌈n/k⌉`. (5) is stated with exactly
the unit's node hypotheses (`signG_of_M_pos`) and, for the owners of `Ownership.lean`, with their
own domains, which are sets of grid nodes (`Owner.dom_gridNode`). No hypothesis was added.
-/

open Complex Polynomial Finset MeasureTheory
open scoped Nat

namespace Hypersimplex.MIdentity

open Hypersimplex Hypersimplex.PoleSum

/-! ## `EJ(v) = exp(n J(v))` for real `v` -/

/-- `EJ(v) = exp((n/2 - k) v) (v / (2 sinh(v/2)))^n`, with the value `1` at `v = 0`. -/
noncomputable def EJ (k n : ℕ) (v : ℝ) : ℝ :=
  if v = 0 then 1 else Real.exp (((n : ℝ) / 2 - k) * v) * (v / (2 * Real.sinh (v / 2))) ^ n

theorem sinhRatio_pos {v : ℝ} (hv : v ≠ 0) : 0 < v / (2 * Real.sinh (v / 2)) := by
  rcases lt_or_gt_of_ne hv with h | h
  · have : Real.sinh (v / 2) < 0 := Real.sinh_neg_iff.mpr (by linarith)
    exact div_pos_of_neg_of_neg h (by linarith)
  · have : 0 < Real.sinh (v / 2) := Real.sinh_pos_iff.mpr (by linarith)
    positivity

/-- `EJ(v) > 0` for every real `v`. -/
theorem EJ_pos (k n : ℕ) (v : ℝ) : 0 < EJ k n v := by
  unfold EJ
  split_ifs with hv
  · exact one_pos
  · exact mul_pos (Real.exp_pos _) (pow_pos (sinhRatio_pos hv) n)

/-- For `v ≠ 0` and `n ≥ 1`, `EJ(v) = exp(n J(v))` with `J = PoleSum.Jfun`,
`J(v) = (1/2 - k/n) v + log(v / (2 sinh(v/2)))`. -/
theorem EJ_eq_exp_nJ {k n : ℕ} (hn : 0 < n) {v : ℝ} (hv : v ≠ 0) :
    (EJ k n v : ℂ) = cexp (n * Jfun k n v) := by
  have hw := sinhRatio_pos hv
  have hwc : (v : ℂ) / (2 * Complex.sinh ((v : ℂ) / 2)) =
      ((v / (2 * Real.sinh (v / 2)) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hw0 : (v : ℂ) / (2 * Complex.sinh ((v : ℂ) / 2)) ≠ 0 := by
    rw [hwc]
    exact_mod_cast hw.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlin : (n : ℂ) * ((1 / 2 - (k : ℂ) / n) * v) = ((((n : ℝ) / 2 - k) * v : ℝ) : ℂ) := by
    push_cast
    field_simp
  unfold Jfun EJ
  rw [if_neg hv, mul_add, Complex.exp_add, Complex.exp_nat_mul (Complex.log _) n,
    Complex.exp_log hw0, hwc, hlin, ← Complex.ofReal_exp]
  push_cast
  ring

/-! ## (1) Pairing conjugate poles (line 171) -/

/-- `conj z_h = z_(-h-1)`. -/
theorem zpole_conj (a : ℝ) (h : ℕ) :
    (starRingEnd ℂ) (zpole a h) = zpole a (-((h : ℤ) + 1)) := by
  apply Complex.ext
  · simp [zpole]
  · simp [zpole]
    ring

/-- `Q` has real coefficients: `conj Q(z) = Q(conj z)`. -/
theorem Qpoly_conj (k n : ℕ) (z : ℂ) :
    (starRingEnd ℂ) ((Qpoly k n).eval z) = (Qpoly k n).eval ((starRingEnd ℂ) z) := by
  rw [Qpoly_eval, Qpoly_eval, map_sum]
  apply sum_congr rfl
  intro s _
  simp [pc, map_mul, map_pow, map_ratCast, map_natCast]

/-- **(1)** The series over `h ≥ 0` converges, and the series over `ℤ` is twice its real part. -/
theorem pole_pair (k n : ℕ) (a : ℝ) :
    Summable (fun h : ℕ => (Qpoly k n).eval (zpole a h) / zpole a h ^ n) ∧
    ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n =
      ((2 * (∑' h : ℕ, (Qpoly k n).eval (zpole a h) / zpole a h ^ n).re : ℝ) : ℂ) := by
  set f : ℤ → ℂ := fun l => (Qpoly k n).eval (zpole a l) / zpole a l ^ n with hf
  have hs : Summable f := (hasSum_Q_div k n a).summable
  have hsN : Summable (fun h : ℕ => f h) := hs.comp_injective Nat.cast_injective
  refine ⟨hsN, ?_⟩
  have hconj : ∀ h : ℕ, f (-((h : ℤ) + 1)) = (starRingEnd ℂ) (f h) := by
    intro h
    simp only [hf, map_div₀, map_pow, Qpoly_conj, zpole_conj]
  have hpair : ∀ h : ℕ, f h + f (-((h : ℤ) + 1)) = ((2 * (f h).re : ℝ) : ℂ) := by
    intro h
    rw [hconj, Complex.add_conj]
  show ∑' l : ℤ, f l = ((2 * (∑' h : ℕ, f h).re : ℝ) : ℂ)
  rw [← tsum_nat_add_neg_add_one hs, tsum_congr hpair, ← Complex.ofReal_tsum, tsum_mul_left,
    Complex.re_tsum hsN]

/-! ## (2) The definition of `M` (lines 169-175) -/

/-- `A_s = Σ_{i=0}^n ξ_i²` with `ξ_i = b_i/(1 + b_i σ)`. -/
noncomputable def Asum (k n : ℕ) (σ : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ContourIdentity.tilted n k σ i ^ 2

/-- `R_0 = |a + iπ|`. -/
noncomputable def R0 (a : ℝ) : ℝ := ‖(a : ℂ) + (Real.pi : ℂ) * I‖

/-- `K(σ)` as a real number, `∏_{i=0}^n (1 + b_i σ)⁻¹`. -/
noncomputable def Ksig (k n : ℕ) (σ : ℝ) : ℝ :=
  ∏ i ∈ range (n + 1), (1 + ContourIdentity.slope n k i * σ)⁻¹

/-- The complex series of line 174:
`Σ_{h ≥ 0} (R_0/z_h)^n ∫ [K(σ+iy)/K(σ)] T(z_h(σ+iy)/n) EJ(aσ/n)⁻¹ dy`. -/
noncomputable def Mseries (k n : ℕ) (a σ : ℝ) : ℂ :=
  ∑' h : ℕ, ((R0 a : ℂ) / zpole a h) ^ n *
    ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) / ContourIdentity.kernel n k (σ : ℂ) *
      PolePoly.Tpoly k n (zpole a h * ((σ : ℂ) + y * I) / n) * ((EJ k n (a * σ / n) : ℂ))⁻¹

/-- **(2)** `M = (-1)^(j+1) (√A_s / 2) Re Σ_{h≥0} (R_0/z_h)^n ∫ [K(σ+iy)/K(σ)] T(z_h(σ+iy)/n)
exp(-nJ(v)) dy`, `v = aσ/n` (lines 174-175). -/
noncomputable def M (k n : ℕ) (a σ : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + 1) * (Real.sqrt (Asum k n σ) / 2) * (Mseries k n a σ).re

/-! ## (3) The normalization (line 179) -/

theorem kernel_sigma {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    ContourIdentity.kernel n k (σ : ℂ) = (Ksig k n σ : ℂ) :=
  (ContourIdentity.kernel_pos hk hkn hσl hσr).1

theorem Ksig_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) : 0 < Ksig k n σ :=
  (ContourIdentity.kernel_pos hk hkn hσl hσr).2

theorem R0_pos (a : ℝ) : 0 < R0 a := by
  unfold R0
  rw [← zpole_zero]
  exact norm_pos_iff.mpr (zpole_ne_zero a 0)

theorem Asum_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) : 0 < Asum k n σ :=
  ContourIdentity.sum_tilted_sq_pos hk hkn hσl hσr

/-- One term of the series: by `PolePoly.kernel_integral` at `z = z_h`,
`(R_0/z_h)^n ∫ … dy = [R_0^n 2π / ((n-1)! K(σ) EJ(v))] Q(z_h)/z_h^n`. -/
theorem Mterm_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (h : ℕ) :
    ((R0 a : ℂ) / zpole a h) ^ n *
      ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * I) / ContourIdentity.kernel n k (σ : ℂ) *
        PolePoly.Tpoly k n (zpole a h * ((σ : ℂ) + y * I) / n) * ((EJ k n (a * σ / n) : ℂ))⁻¹ =
    ((R0 a ^ n * (2 * Real.pi) / (((n - 1)! : ℝ) * Ksig k n σ * EJ k n (a * σ / n)) : ℝ) : ℂ) *
      ((Qpoly k n).eval (zpole a h) / zpole a h ^ n) := by
  set c : ℂ := ((EJ k n (a * σ / n) : ℝ) : ℂ) with hc
  have hint : (fun y : ℝ => ContourIdentity.kernel n k ((σ : ℂ) + y * I) /
        ContourIdentity.kernel n k (σ : ℂ) *
        PolePoly.Tpoly k n (zpole a h * ((σ : ℂ) + y * I) / n) * c⁻¹) =
      fun y : ℝ => (ContourIdentity.kernel n k ((σ : ℂ) + y * I) *
        PolePoly.Tpoly k n (zpole a h * ((σ : ℂ) + y * I) / n)) *
        ((ContourIdentity.kernel n k (σ : ℂ))⁻¹ * c⁻¹) := by
    funext y
    rw [div_eq_mul_inv]
    ring
  rw [hint, integral_mul_const, (PolePoly.kernel_integral hk hkn hσl hσr (zpole a h)).2,
    kernel_sigma hk hkn hσl hσr]
  have hz := zpole_ne_zero a h
  have hKp : (Ksig k n σ : ℂ) ≠ 0 := by exact_mod_cast (Ksig_pos hk hkn hσl hσr).ne'
  have hE : c ≠ 0 := by rw [hc]; exact_mod_cast (EJ_pos k n _).ne'
  have hf : ((n - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [div_pow]
  simp only [hc] at hE ⊢
  push_cast
  field_simp

/-- The series of line 174 is the real multiple `R_0^n 2π / ((n-1)! K(σ) EJ(v))` of
`Σ_{h ≥ 0} Q(z_h)/z_h^n`. -/
theorem Mseries_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    Mseries k n a σ =
      ((R0 a ^ n * (2 * Real.pi) / (((n - 1)! : ℝ) * Ksig k n σ * EJ k n (a * σ / n)) : ℝ) : ℂ) *
        ∑' h : ℕ, (Qpoly k n).eval (zpole a h) / zpole a h ^ n := by
  rw [Mseries, tsum_congr (Mterm_eq hk hkn a hσl hσr), tsum_mul_left]

/-- **(3) The normalization (line 179).** For every real `a` and every `σ` in the pole gap,
`M = (-1)^j H(-e^(-a)) π √A_s R_0^n / (2 (1+e^(-a))^n e^a (n-1)! K(σ) EJ(aσ/n))`. -/
theorem M_normalization {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (j : ℕ) :
    M k n a σ j =
      (-1 : ℝ) ^ j * ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) *
        Real.pi * Real.sqrt (Asum k n σ) * R0 a ^ n /
        (2 * (1 + Real.exp (-a)) ^ n * Real.exp a * ((n - 1)! : ℝ) * Ksig k n σ *
          EJ k n (a * σ / n)) := by
  obtain ⟨-, hpair⟩ := pole_pair k n a
  obtain ⟨-, hpole⟩ := pole_sum_real hk hkn a
  set S := ∑' h : ℕ, (Qpoly k n).eval (zpole a h) / zpole a h ^ n with hS
  set Hv := ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) with hHv
  rw [hpair] at hpole
  have hreal : Hv = -(Real.exp a * (1 + Real.exp (-a)) ^ n * (2 * S.re)) := by
    apply Complex.ofReal_injective
    rw [hpole]
    push_cast
    ring
  rw [M, Mseries_eq hk hkn a hσl hσr, Complex.re_ofReal_mul, hreal]
  have hK := Ksig_pos hk hkn hσl hσr
  have hE := EJ_pos k n (a * σ / n)
  have hf : (0 : ℝ) < ((n - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hea := Real.exp_pos a
  have h1 : (0 : ℝ) < (1 + Real.exp (-a)) ^ n := pow_pos (by linarith [Real.exp_pos (-a)]) n
  field_simp
  ring

/-! ## (4) `M > 0` if and only if (G) at a grid node (lines 182-184) -/

/-- At a grid node, `exp(-a) = r_j^k = x_j` with `a = aGrid k n j = -k log r_j`. -/
theorem exp_neg_aGrid {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    Real.exp (-(aGrid k n j)) = gridR k n j ^ k := by
  have hr := gridR_pos hj hjk
  rw [aGrid, show -(-(k : ℝ) * Real.log (gridR k n j)) = (k : ℝ) * Real.log (gridR k n j) by ring,
    Real.exp_nat_mul, Real.exp_log hr]

/-- The factor removed from `M`: `π √A_s R_0^n / (2 (1+e^(-a))^n e^a (n-1)! K(σ) EJ(aσ/n))`. -/
noncomputable def Mfactor (k n : ℕ) (a σ : ℝ) : ℝ :=
  Real.pi * Real.sqrt (Asum k n σ) * R0 a ^ n /
    (2 * (1 + Real.exp (-a)) ^ n * Real.exp a * ((n - 1)! : ℝ) * Ksig k n σ * EJ k n (a * σ / n))

/-- Every factor removed from `M` is positive: `π > 0` (`Real.pi_pos`), `√A_s > 0`
(`ContourIdentity.sum_tilted_sq_pos`), `R_0 > 0` (`R0_pos`), `1 + e^(-a) > 0` and `e^a > 0`
(`Real.exp_pos`), `(n-1)! > 0` (`Nat.factorial_pos`), `K(σ) > 0` (`ContourIdentity.kernel_pos`),
`EJ(v) > 0` (`EJ_pos`). -/
theorem Mfactor_pos {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) : 0 < Mfactor k n a σ := by
  have hA := Real.sqrt_pos.mpr (Asum_pos hk hkn hσl hσr)
  have hR := R0_pos a
  have hK := Ksig_pos hk hkn hσl hσr
  have hE := EJ_pos k n (a * σ / n)
  have hf : (0 : ℝ) < ((n - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hea := Real.exp_pos a
  have h1 : (0 : ℝ) < 1 + Real.exp (-a) := by linarith [Real.exp_pos (-a)]
  unfold Mfactor
  have := Real.pi_pos
  positivity

theorem M_eq_Mfactor_mul {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (j : ℕ) :
    M k n a σ j = Mfactor k n a σ *
      ((-1 : ℝ) ^ j * ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a))) := by
  rw [M_normalization hk hkn a hσl hσr, Mfactor]
  ring

/-- For every real `a`, `0 < M ↔ 0 < (-1)^j H(-e^(-a))` (either sign of `a`, every `σ`). -/
theorem M_pos_iff_real {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (j : ℕ) :
    0 < M k n a σ j ↔
      0 < (-1 : ℝ) ^ j * ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval
        (-Real.exp (-a)) := by
  rw [M_eq_Mfactor_mul hk hkn a hσl hσr]
  exact mul_pos_iff_of_pos_left (Mfactor_pos hk hkn a hσl hσr)

/-- **(4)** At a grid node `a = aGrid k n j` (`1 ≤ k < n`, `1 ≤ j < n - ⌈n/k⌉`) and for every `σ`
in the gap: `0 < M ↔ 0 < (-1)^j H(-r_j^k) ↔ Ownership.SignG k n j`. -/
theorem M_pos_iff {k n j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    (0 < M k n (aGrid k n j) σ j ↔
      0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))) ∧
    (0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k)) ↔
      Ownership.SignG k n j) := by
  have hnode := (Reversal.grid_node (by omega : 0 < k) hj
    (by omega : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1)).2.1
  refine ⟨?_, ?_⟩
  · rw [M_pos_iff_real hk (by omega) _ hσl hσr, exp_neg_aGrid hj hnode]
  · rw [Ownership.SignG, Main.hStar_eq_numerator hk hkn]

/-- **(4)** with exactly the unit's hypotheses `3 ≤ k`, `2k ≤ n`, `1 ≤ j < n - ⌈n/k⌉`:
`0 < M k n (aGrid k n j) σ j ↔ 0 < (-1)^j H(-(gridR k n j)^k) ↔ SignG k n j`. -/
theorem M_pos_iff_signG {k n j : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    (0 < M k n (aGrid k n j) σ j ↔
      0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))) ∧
    (0 < (-1 : ℝ) ^ j *
        ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k)) ↔
      Ownership.SignG k n j) :=
  M_pos_iff (by omega) (by omega) hj hjD hσl hσr

/-- **(4)**, the two equivalences composed: `0 < M ↔ SignG` at a grid node. -/
theorem M_pos_iff_signG' {k n j : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    0 < M k n (aGrid k n j) σ j ↔ Ownership.SignG k n j :=
  (M_pos_iff hk hkn hj hjD hσl hσr).1.trans (M_pos_iff hk hkn hj hjD hσl hσr).2

/-! ## (5) The bridge for the contour owners -/

/-- The pole gap `-n/(n-k) < σ < n/k`. -/
def Gap (k n : ℕ) (σ : ℝ) : Prop := -(n : ℝ) / (n - k) < σ ∧ σ < n / k

/-- **(5)** If at every node of a set `Dom` of triples `(k, n, j)` (with `3 ≤ k`, `2k ≤ n`,
`1 ≤ j < n - ⌈n/k⌉`) there is some `σ` in the gap with `0 < M k n (aGrid k n j) σ j`, then
`SignG` holds on `Dom`. -/
theorem signG_of_M_pos {Dom : ℕ → ℕ → ℕ → Prop}
    (hDom : ∀ k n j, Dom k n j → 3 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ j ∧ j < n - ⌈(n : ℝ) / k⌉₊)
    (hM : ∀ k n j, Dom k n j → ∃ σ : ℝ, Gap k n σ ∧ 0 < M k n (aGrid k n j) σ j) :
    ∀ k n j, Dom k n j → Ownership.SignG k n j := by
  intro k n j hD
  obtain ⟨hk, hkn, hj, hjD⟩ := hDom k n j hD
  obtain ⟨σ, ⟨hσl, hσr⟩, hpos⟩ := hM k n j hD
  exact (M_pos_iff_signG' (by omega) (by omega) hj hjD hσl hσr).mp hpos

/-- Every owner domain is a set of grid nodes (`Ownership.GridNode`: `2 ≤ k`, `2k ≤ n`,
`1 ≤ j < D`). -/
theorem Owner.dom_gridNode {o : Ownership.Owner} {k n j : ℕ} (h : o.dom k n j) :
    Ownership.GridNode k n j := by
  cases o <;> simp only [Ownership.Owner.dom, Ownership.PrismDom, Ownership.ZoneDom] at h <;>
    exact h.1

/-- **(5)** in the form an owner of `Ownership.lean` uses: if at every node of the domain of the
owner `o` some `σ` in the gap gives `0 < M`, then `o`'s statement `∀ k n j, o.dom k n j →
SignG k n j` holds. -/
theorem owner_signG_of_M_pos (o : Ownership.Owner)
    (hM : ∀ k n j, o.dom k n j → ∃ σ : ℝ, Gap k n σ ∧ 0 < M k n (aGrid k n j) σ j) :
    ∀ k n j, o.dom k n j → Ownership.SignG k n j := by
  intro k n j hD
  obtain ⟨hk, hkn, hj, hjD⟩ := Owner.dom_gridNode hD
  obtain ⟨σ, ⟨hσl, hσr⟩, hpos⟩ := hM k n j hD
  exact (M_pos_iff_signG' (by omega) (by omega) hj hjD hσl hσr).mp hpos

/-- **(5), remark: a chosen `σ` per node.** The contour chapters choose `σ` themselves (the real
saddle of lines 998 and 1191-1193, the solution in `[0, c)` of
`Σ_i b_i/(1 + b_i σ) = a J'(aσ/n)`). Any choice `sig k n j` that lies in the gap may be used;
nothing in this file depends on which. -/
theorem signG_of_M_pos_choice {Dom : ℕ → ℕ → ℕ → Prop} (sig : ℕ → ℕ → ℕ → ℝ)
    (hDom : ∀ k n j, Dom k n j → 3 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ j ∧ j < n - ⌈(n : ℝ) / k⌉₊)
    (hgap : ∀ k n j, Dom k n j → Gap k n (sig k n j))
    (hM : ∀ k n j, Dom k n j → 0 < M k n (aGrid k n j) (sig k n j) j) :
    ∀ k n j, Dom k n j → Ownership.SignG k n j :=
  signG_of_M_pos hDom fun k n j hD => ⟨sig k n j, hgap k n j hD, hM k n j hD⟩

/-! ## (6) The interchange of lines 163-166: `Σ_h ∫ = ∫ Σ_h` -/

/-- The `h`-th term of the series of line 174 as a function of `y`:
`(R_0/z_h)^n [K(σ+iy)/K(σ)] T(z_h(σ+iy)/n) EJ(aσ/n)⁻¹`. -/
noncomputable def Fterm (k n : ℕ) (a σ : ℝ) (h : ℕ) (y : ℝ) : ℂ :=
  ((R0 a : ℂ) / zpole a h) ^ n *
    (ContourIdentity.kernel n k ((σ : ℂ) + y * I) / ContourIdentity.kernel n k (σ : ℂ) *
      PolePoly.Tpoly k n (zpole a h * ((σ : ℂ) + y * I) / n) * ((EJ k n (a * σ / n) : ℂ))⁻¹)

/-- The rational monomial of degree `p`: `φ_p(y) = K(σ+iy) ((σ+iy)/n)^p`. -/
noncomputable def phi (k n : ℕ) (σ : ℝ) (p : ℕ) (y : ℝ) : ℂ :=
  ContourIdentity.kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p

/-- The constant `R_0^n K(σ)⁻¹ EJ(aσ/n)⁻¹ T_p` in front of `φ_p`. -/
noncomputable def beta (k n : ℕ) (a σ : ℝ) (p : ℕ) : ℂ :=
  (R0 a : ℂ) ^ n * (ContourIdentity.kernel n k (σ : ℂ))⁻¹ * ((EJ k n (a * σ / n) : ℂ))⁻¹ *
    (PolePoly.Tcoef k n p : ℂ)

theorem Mseries_eq_tsum_integral (k n : ℕ) (a σ : ℝ) :
    Mseries k n a σ = ∑' h : ℕ, ∫ y : ℝ, Fterm k n a σ h y := by
  rw [Mseries]
  refine tsum_congr fun h => ?_
  rw [← integral_const_mul]
  rfl

/-- At degree `p ≤ n - 2` the angular exponent `n - p` is at least two, so `Σ_{h ≥ 0} z_h^(-(n-p))`
converges. -/
theorem summable_zpole_nat (a : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun h : ℕ => 1 / zpole a h ^ m) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  exact (summable_zpole a s (by omega)).comp_injective Nat.cast_injective

/-- Each term splits over the Todd degrees: `F_h(y) = Σ_{p ≤ n-2} β_p φ_p(y) z_h^(-(n-p))`. -/
theorem Fterm_eq_sum (k n : ℕ) (a σ : ℝ) (h : ℕ) (y : ℝ) :
    Fterm k n a σ h y = ∑ p ∈ range (n - 1),
      beta k n a σ p * phi k n σ p y * (1 / zpole a h ^ (n - p)) := by
  have hz := zpole_ne_zero a h
  unfold Fterm PolePoly.Tpoly
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  have hzn : zpole a h ^ n = zpole a h ^ p * zpole a h ^ (n - p) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hw : (zpole a h * ((σ : ℂ) + y * I) / n) ^ p =
      zpole a h ^ p * (((σ : ℂ) + y * I) / n) ^ p := by
    rw [mul_div_assoc, mul_pow]
  unfold beta phi
  rw [div_pow, hzn, hw]
  have hzp : zpole a h ^ p ≠ 0 := pow_ne_zero _ hz
  have hzq : zpole a h ^ (n - p) ≠ 0 := pow_ne_zero _ hz
  field_simp

theorem integrable_phi {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {p : ℕ} (hp : p ∈ range (n - 1)) :
    Integrable (phi k n σ p) := by
  rw [mem_range] at hp
  exact (ContourIdentity.residue_formula hk hkn hσl hσr (p := p) (by omega)).1

/-- Every term is integrable in `y`. -/
theorem integrable_Fterm {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (h : ℕ) :
    Integrable (Fterm k n a σ h) := by
  rw [show Fterm k n a σ h = fun y => ∑ p ∈ range (n - 1),
      beta k n a σ p * phi k n σ p y * (1 / zpole a h ^ (n - p)) from
    funext (Fterm_eq_sum k n a σ h)]
  exact integrable_finsetSum _ fun p hp =>
    ((integrable_phi hk hkn hσl hσr hp).const_mul _).mul_const _

/-- `∫ F_h = Σ_p β_p (∫ φ_p) z_h^(-(n-p))`. -/
theorem integral_Fterm {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (h : ℕ) :
    ∫ y : ℝ, Fterm k n a σ h y = ∑ p ∈ range (n - 1),
      beta k n a σ p * (∫ y : ℝ, phi k n σ p y) * (1 / zpole a h ^ (n - p)) := by
  simp_rw [Fterm_eq_sum]
  rw [integral_finsetSum _ fun p hp =>
    ((integrable_phi hk hkn hσl hσr hp).const_mul _).mul_const _]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_mul_const, integral_const_mul]

/-- **(6) The interchange (lines 163-166).** For `σ` in the pole gap and every real `a`: for each
`y` the series `Σ_{h ≥ 0} F_h(y)` converges, its sum is integrable in `y`, and
`Σ_{h ≥ 0} ∫ F_h(y) dy = ∫ Σ_{h ≥ 0} F_h(y) dy`. So the series of line 174 is one integral of a
series. The proof splits `F_h` over the Todd degrees `p ≤ n - 2`; at each degree the `h`-sum of
`z_h^(-(n-p))` converges (`n - p ≥ 2`) and the monomial `φ_p` is integrable. -/
theorem Mseries_eq_integral_tsum {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    (∀ y : ℝ, Summable (fun h : ℕ => Fterm k n a σ h y)) ∧
    Integrable (fun y : ℝ => ∑' h : ℕ, Fterm k n a σ h y) ∧
    Mseries k n a σ = ∫ y : ℝ, ∑' h : ℕ, Fterm k n a σ h y := by
  have hsum : ∀ p ∈ range (n - 1), Summable (fun h : ℕ => 1 / zpole a h ^ (n - p)) := by
    intro p hp
    rw [mem_range] at hp
    exact summable_zpole_nat a (by omega)
  -- pointwise: `Σ_h F_h(y) = Σ_p β_p φ_p(y) U_p` with `U_p = Σ_h z_h^(-(n-p))`
  have hpt : ∀ y : ℝ, HasSum (fun h : ℕ => Fterm k n a σ h y) (∑ p ∈ range (n - 1),
      beta k n a σ p * phi k n σ p y * ∑' h : ℕ, 1 / zpole a h ^ (n - p)) := by
    intro y
    simp_rw [Fterm_eq_sum]
    exact hasSum_sum fun p hp => (hsum p hp).hasSum.mul_left _
  have hfun : (fun y : ℝ => ∑' h : ℕ, Fterm k n a σ h y) = fun y => ∑ p ∈ range (n - 1),
      beta k n a σ p * phi k n σ p y * ∑' h : ℕ, 1 / zpole a h ^ (n - p) :=
    funext fun y => (hpt y).tsum_eq
  have hint : ∀ p ∈ range (n - 1), Integrable (fun y : ℝ =>
      beta k n a σ p * phi k n σ p y * ∑' h : ℕ, 1 / zpole a h ^ (n - p)) := fun p hp =>
    ((integrable_phi hk hkn hσl hσr hp).const_mul _).mul_const _
  refine ⟨fun y => (hpt y).summable, ?_, ?_⟩
  · rw [hfun]
    exact integrable_finsetSum _ hint
  · rw [Mseries_eq_tsum_integral, hfun, integral_finsetSum _ hint]
    simp_rw [integral_Fterm hk hkn a hσl hσr]
    rw [Summable.tsum_finsetSum fun p hp => (hsum p hp).mul_left _]
    refine sum_congr rfl fun p _ => ?_
    rw [tsum_mul_left, integral_mul_const, integral_const_mul]

/-- **(6)**, `M` as a single integral of a series:
`M = (-1)^(j+1) (√A_s/2) Re ∫ Σ_{h ≥ 0} F_h(y) dy`. -/
theorem M_eq_integral_tsum {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (j : ℕ) :
    M k n a σ j = (-1 : ℝ) ^ (j + 1) * (Real.sqrt (Asum k n σ) / 2) *
      (∫ y : ℝ, ∑' h : ℕ, Fterm k n a σ h y).re := by
  rw [M, (Mseries_eq_integral_tsum hk hkn a hσl hσr).2.2]

/-! ## The theorems at concrete numbers -/

-- `EJ`: the value `1` at `v = 0`, positivity at `v = -2`, and `EJ = exp(nJ)` at `v = 1`.
example : EJ 3 7 0 = 1 := by simp [EJ]

example : 0 < EJ 3 7 (-2) := EJ_pos 3 7 (-2)

example : (EJ 3 7 1 : ℂ) = cexp ((7 : ℕ) * Jfun 3 7 (1 : ℝ)) :=
  EJ_eq_exp_nJ (by norm_num) one_ne_zero

-- (1) at `(k, n) = (3, 7)`, `a = 1`; and `conj z_5 = z_(-6)` at `a = 2`.
example := pole_pair 3 7 1

example : (starRingEnd ℂ) (zpole 2 (5 : ℕ)) = zpole 2 (-6) := by
  rw [zpole_conj]
  norm_num

-- (3) at `(k, n) = (3, 7)` (gap `(-7/4, 7/3)`): `a = 1`, `σ = 1`, `j = 2`; and `a = -2`, `σ = -1`.
example := M_normalization (k := 3) (n := 7) (by norm_num) (by norm_num) 1 (σ := 1)
  (by norm_num) (by norm_num) 2

example := M_normalization (k := 3) (n := 7) (by norm_num) (by norm_num) (-2) (σ := -1)
  (by norm_num) (by norm_num) 3

-- (4) at the check pair `(k, n) = (3, 6)` (gap `(-2, 2)`, `D = 4`): the forward node `j = 1`
-- (`r = 1/2`, `a > 0`), the tie `j = 2` (`r = 1`, `a = 0`), the reversed node `j = 3` (`r = 2`,
-- `a < 0`).
example := exp_neg_aGrid (k := 3) (n := 6) (j := 1) (by norm_num) (by norm_num)

example := M_pos_iff_signG (k := 3) (n := 6) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  (by rw [Main.ceil_six_three]; norm_num) (σ := 1) (by norm_num) (by norm_num)

example := M_pos_iff_signG (k := 3) (n := 6) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  (by rw [Main.ceil_six_three]; norm_num) (σ := 0) (by norm_num) (by norm_num)

example := M_pos_iff_signG (k := 3) (n := 6) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  (by rw [Main.ceil_six_three]; norm_num) (σ := -1) (by norm_num) (by norm_num)

-- `M` is positive at all three nodes of `(3, 6)`, for three different `σ`: (G) at `(3, 6)` is
-- proved exactly in `Main.condG_three_six`, and (4) turns it into `M > 0`.
example : 0 < M 3 6 (aGrid 3 6 1) 1 1 :=
  (M_pos_iff_signG' (k := 3) (n := 6) (j := 1) (σ := 1) (by norm_num) (by norm_num) le_rfl
    (by rw [Main.ceil_six_three]; norm_num) (by norm_num) (by norm_num)).mpr
    (Main.condG_three_six 1 le_rfl (by rw [Main.ceil_six_three]; norm_num))

example : 0 < M 3 6 (aGrid 3 6 2) 0 2 :=
  (M_pos_iff_signG' (k := 3) (n := 6) (j := 2) (σ := 0) (by norm_num) (by norm_num)
    (by norm_num) (by rw [Main.ceil_six_three]; norm_num) (by norm_num) (by norm_num)).mpr
    (Main.condG_three_six 2 (by norm_num) (by rw [Main.ceil_six_three]; norm_num))

example : 0 < M 3 6 (aGrid 3 6 3) (-1) 3 :=
  (M_pos_iff_signG' (k := 3) (n := 6) (j := 3) (σ := -1) (by norm_num) (by norm_num)
    (by norm_num) (by rw [Main.ceil_six_three]; norm_num) (by norm_num) (by norm_num)).mpr
    (Main.condG_three_six 3 (by norm_num) (by rw [Main.ceil_six_three]; norm_num))

-- (5) on the set of the three nodes of `(3, 6)`, with `σ = 0` at each node.
example : ∀ k n j, (k = 3 ∧ n = 6 ∧ 1 ≤ j ∧ j < 4) → Ownership.SignG k n j := by
  refine signG_of_M_pos (fun k n j hD => ?_) (fun k n j hD => ?_)
  · obtain ⟨rfl, rfl, h1, h2⟩ := hD
    exact ⟨le_rfl, by norm_num, h1, by rw [Main.ceil_six_three]; omega⟩
  · obtain ⟨rfl, rfl, h1, h2⟩ := hD
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact (M_pos_iff_signG' (by norm_num) (by norm_num) h1
      (by rw [Main.ceil_six_three]; omega) (by norm_num) (by norm_num)).mpr
      (Main.condG_three_six j h1 (by rw [Main.ceil_six_three]; omega))

-- (5), the same set with the choice function `σ = 0`, and the owner form at the density owner.
example : ∀ k n j, (k = 3 ∧ n = 6 ∧ 1 ≤ j ∧ j < 4) → Ownership.SignG k n j := by
  refine signG_of_M_pos_choice (fun _ _ _ => 0) (fun k n j hD => ?_) (fun k n j hD => ?_)
    (fun k n j hD => ?_)
  · obtain ⟨rfl, rfl, h1, h2⟩ := hD
    exact ⟨le_rfl, by norm_num, h1, by rw [Main.ceil_six_three]; omega⟩
  · obtain ⟨rfl, rfl, h1, h2⟩ := hD
    exact ⟨by norm_num, by norm_num⟩
  · obtain ⟨rfl, rfl, h1, h2⟩ := hD
    exact (M_pos_iff_signG' (by norm_num) (by norm_num) h1
      (by rw [Main.ceil_six_three]; omega) (by norm_num) (by norm_num)).mpr
      (Main.condG_three_six j h1 (by rw [Main.ceil_six_three]; omega))

example : (∀ k n j, Ownership.Owner.density.dom k n j →
      ∃ σ : ℝ, Gap k n σ ∧ 0 < M k n (aGrid k n j) σ j) →
    ∀ k n j, Ownership.Owner.density.dom k n j → Ownership.SignG k n j :=
  owner_signG_of_M_pos _

-- (6) at `(k, n) = (3, 7)`, `a = 1`, `σ = 1`, and at the tie node of `(3, 6)`, `σ = 0`.
example := Mseries_eq_integral_tsum (k := 3) (n := 7) (by norm_num) (by norm_num) 1 (σ := 1)
  (by norm_num) (by norm_num)

example := M_eq_integral_tsum (k := 3) (n := 6) (by norm_num) (by norm_num) (aGrid 3 6 2)
  (σ := 0) (by norm_num) (by norm_num) 2

end Hypersimplex.MIdentity

#print axioms Hypersimplex.MIdentity.EJ_pos
#print axioms Hypersimplex.MIdentity.EJ_eq_exp_nJ
#print axioms Hypersimplex.MIdentity.zpole_conj
#print axioms Hypersimplex.MIdentity.Qpoly_conj
#print axioms Hypersimplex.MIdentity.pole_pair
#print axioms Hypersimplex.MIdentity.kernel_sigma
#print axioms Hypersimplex.MIdentity.R0_pos
#print axioms Hypersimplex.MIdentity.Asum_pos
#print axioms Hypersimplex.MIdentity.Mterm_eq
#print axioms Hypersimplex.MIdentity.Mseries_eq
#print axioms Hypersimplex.MIdentity.M_normalization
#print axioms Hypersimplex.MIdentity.exp_neg_aGrid
#print axioms Hypersimplex.MIdentity.Mfactor_pos
#print axioms Hypersimplex.MIdentity.M_eq_Mfactor_mul
#print axioms Hypersimplex.MIdentity.M_pos_iff_real
#print axioms Hypersimplex.MIdentity.M_pos_iff
#print axioms Hypersimplex.MIdentity.M_pos_iff_signG
#print axioms Hypersimplex.MIdentity.M_pos_iff_signG'
#print axioms Hypersimplex.MIdentity.signG_of_M_pos
#print axioms Hypersimplex.MIdentity.Owner.dom_gridNode
#print axioms Hypersimplex.MIdentity.owner_signG_of_M_pos
#print axioms Hypersimplex.MIdentity.signG_of_M_pos_choice
#print axioms Hypersimplex.MIdentity.Mseries_eq_tsum_integral
#print axioms Hypersimplex.MIdentity.summable_zpole_nat
#print axioms Hypersimplex.MIdentity.Fterm_eq_sum
#print axioms Hypersimplex.MIdentity.integrable_Fterm
#print axioms Hypersimplex.MIdentity.integral_Fterm
#print axioms Hypersimplex.MIdentity.Mseries_eq_integral_tsum
#print axioms Hypersimplex.MIdentity.M_eq_integral_tsum
