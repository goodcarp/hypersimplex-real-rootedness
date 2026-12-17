import Hypersimplex.Numerator
import Hypersimplex.Degree
import Hypersimplex.GridSign
import Hypersimplex.Reversal

/-!
# The pole-sum identity

PROOF-6.md, chapter 1, section "Pole polynomial and its integral", lines 115 to 146: the pole
polynomial, the sum over the poles `z_l = a + (2l+1) i π` (lines 115 to 139) and the nearest
direction `z_0 = a + i π` (lines 139 to 145). The integral representation of `C_pole` by the kernel
`K` (line 148 onward) is not treated here.

What the file proves, in plain words.

* (1) `summation_formula`: for real `a > 0` and natural `s ≥ 1`,
  `Σ_{t ≥ 0} t^s (-1)^t e^(-a t) = s! Σ_{l ∈ ℤ} (a + (2l+1) i π)^(-(s+1))`.
  Both series converge absolutely, and the complex sum is real (`summation_formula_im`).
  Route: Mathlib's `EisensteinSeries.qExpansion_identity`
  (`Σ_{n ∈ ℤ} 1/(z+n)^(k+1) = ((-2πi)^(k+1)/k!) Σ_{m ≥ 0} m^k e^(2πimz)` for `z` in the upper half
  plane and `k ≥ 1`; Mathlib obtains it from the cotangent series) at `z = 1/2 + i a/(2π)`, where
  `e^(2πiz) = -e^(-a)` and `z + n = z_(-n-1)/(-2πi)`, followed by the reindexing `n ↦ -n-1` of `ℤ`.
  Absolute convergence over `ℤ`: `EisensteinSeries.linear_right_summable` and `summable_norm_iff`;
  over `ℕ`: `summable_pow_mul_geometric_of_norm_lt_one`.
* (2) `Ppoly_eval_zero`: `P(u) = E(u-1)`, the rational polynomial `(Numerator.EPoly k n).comp (X - 1)`,
  vanishes at `0` for `1 ≤ k ≤ n - 1`; equivalently `E(-1) = 0` (`EPoly_eval_neg_one`, from
  `Degree.card_interior_eq_EPoly` at dilation `1`, where the interior count is `0`).
* (3) `pole_sum`: for `1 ≤ k ≤ n - 1`, real `a > 0`, `z_l = a + (2l+1) i π` and
  `Q(z) = Σ_{s=1}^{n-1} s! [u^s]P z^(n-1-s)` (`Qpoly`, degree at most `n - 2` by
  `Qpoly_natDegree_le`): the series `Σ_l Q(z_l)/z_l^n` converges and
  `H(-e^(-a)) = -e^a (1 + e^(-a))^n Σ_l Q(z_l)/z_l^n` for the real numerator `H`.
  The proof uses `Numerator.series_hasSum` at `x = e^(-a)`, the shift `t = u - 1`, the expansion of
  `P` in powers of `u` and (1). `pole_sum_normalized` is the text's form with
  `C_pole(z) = Q(z)/(d_P! f_I(k))`, `d_P = n - 1`; it assumes `f_I(k) ≠ 0`.
  `fI_eq_coeff` proves `f_I(k) = [u^(n-1)] P`, `Cpole_zero` proves `C_pole(0) = 1`, and
  `Qpoly_eval_text` writes `Q` in the text's indexing `Σ_{p=0}^{n-2} (d_P-p)! [u^(d_P-p)]P z^p`.
* (4) `exp_neg_z0_div`, `exp_neg_z0`, `nearest_direction`: at a grid node, with `a = -k log r_j` and
  `z_0 = a + i π` (`= z_0` of the pole family), `e^(-z_0/k) = r_j e^(-iπ/k)`, `e^(-z_0) = -r_j^k`, and
  `k^(-n) e^(-z_0) (1 - e^(-z_0/k))^(-n) = (-1)^(j+1) R` with an explicit real `R > 0`
  (from `GridSign.inv_pow_one_sub_ratio_mul_exp_neg`). `nearest_direction_node` states it at every
  node `1 ≤ j ≤ D - 1`. `exp_J_div` and `nearest_direction_J` give the text's form
  `exp(n J(z_0/k))/z_0^n` with `J(v) = (1/2 - k/n) v + log(v/(2 sinh(v/2)))` (principal logarithm;
  the value does not depend on the branch, since `exp(n log w) = w^n`).
* (5) `pole_sum_neg` (`a < 0`): the reciprocity lemma `Reciprocity.coeff_lhs`, evaluated at `-e^a`
  (`reversed_eval`), with `G_s(a) = (-1)^(s+1) G_s(-a)` for `G_s(a) = Σ_l z_l^(-(s+1))`.
  `pole_sum_zero` (`a = 0`): both sides are continuous in `a` (`continuous_poleSeries`, through
  `continuous_tsum`), and they agree on `a > 0`. `pole_sum_real` and `pole_sum_normalized_real`: every
  real `a`.

Hypotheses: (1), (2), (3), (4), (5) use only the hypotheses of the unit. The normalized form of (3)
adds `f_I(k) ≠ 0`; the positivity of `f_I(k)` is not proved here. In (4) "grid node" is GridSign's
hypothesis `1 ≤ j`, `j k + n < n k`, which holds at every node `1 ≤ j ≤ D - 1`
(`nearest_direction_node`).
-/

open Complex Polynomial Finset
open scoped Nat

namespace Hypersimplex.PoleSum

/-! ## (1) The summation formula -/

/-- The pole `z_l = a + (2l+1) i π`. -/
noncomputable def zpole (a : ℝ) (l : ℤ) : ℂ :=
  (a : ℂ) + (2 * (l : ℂ) + 1) * (Real.pi : ℂ) * I

theorem zpole_im (a : ℝ) (l : ℤ) : (zpole a l).im = (2 * (l : ℝ) + 1) * Real.pi := by
  simp [zpole]

theorem zpole_re (a : ℝ) (l : ℤ) : (zpole a l).re = a := by
  simp [zpole]

theorem two_mul_add_one_ne_zero (l : ℤ) : (2 * (l : ℝ) + 1) ≠ 0 := by
  have h : (2 * l + 1 : ℤ) ≠ 0 := by omega
  exact_mod_cast h

theorem zpole_ne_zero (a : ℝ) (l : ℤ) : zpole a l ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [zpole_im, Complex.zero_im] at this
  exact mul_ne_zero (two_mul_add_one_ne_zero l) Real.pi_ne_zero this

/-- The base point `w = 1/2 + i a/(2π)` of the upper half plane. -/
noncomputable def wpt (a : ℝ) : ℂ := (1 / 2 : ℂ) + ((a / (2 * Real.pi) : ℝ) : ℂ) * I

theorem wpt_im (a : ℝ) : (wpt a).im = a / (2 * Real.pi) := by
  simp [wpt, -Complex.ofReal_div]

theorem two_pi_I_ne_zero : (-2 * (Real.pi : ℂ) * I) ≠ 0 := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this, I_ne_zero]

theorem wpt_add (a : ℝ) (n : ℤ) :
    wpt a + n = zpole a (-n - 1) / (-2 * (Real.pi : ℂ) * I) := by
  rw [eq_div_iff two_pi_I_ne_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [wpt, zpole]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem exp_wpt (a : ℝ) :
    cexp (2 * Real.pi * I * wpt a) = ((-Real.exp (-a) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : 2 * (Real.pi : ℂ) * I * wpt a = (-a : ℂ) + Real.pi * I := by
    simp only [wpt]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

theorem term_eq (a : ℝ) (s : ℕ) (n : ℤ) :
    1 / (wpt a + n) ^ (s + 1) =
      (-2 * (Real.pi : ℂ) * I) ^ (s + 1) * (1 / zpole a (-n - 1) ^ (s + 1)) := by
  rw [wpt_add, div_pow]
  have h1 := zpole_ne_zero a (-n - 1)
  have h2 := two_pi_I_ne_zero
  field_simp

/-- The involution `n ↦ -n - 1` of `ℤ`. -/
def negSucc' : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by simp only; ring
  right_inv n := by simp only; ring

/-- For `s ≥ 1` the series `Σ_l z_l^(-(s+1))` converges (for every real `a`). -/
theorem summable_zpole (a : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    Summable (fun l : ℤ => 1 / zpole a l ^ (s + 1)) := by
  have h0 := EisensteinSeries.linear_right_summable (wpt a) 1 (k := ((s + 1 : ℕ) : ℤ))
    (by omega)
  have h1 : Summable (fun n : ℤ => ((-2 * (Real.pi : ℂ) * I) ^ (s + 1))⁻¹ *
      (1 / (wpt a + n) ^ (s + 1))) := by
    refine (h0.mul_left ((-2 * (Real.pi : ℂ) * I) ^ (s + 1))⁻¹).congr ?_
    intro n
    rw [zpow_natCast]
    simp
  have h2 : Summable ((fun l : ℤ => 1 / zpole a l ^ (s + 1)) ∘ negSucc') := by
    refine h1.congr ?_
    intro n
    rw [term_eq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_mul]
    rfl
  exact negSucc'.summable_iff.mp h2

theorem summand_eq (a : ℝ) (s t : ℕ) :
    (t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t)) = (t : ℝ) ^ s * (-Real.exp (-a)) ^ t := by
  rw [neg_pow (Real.exp (-a)), ← Real.exp_nat_mul, show (t : ℝ) * -a = -(a * t) by ring]
  ring

theorem real_summable {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Summable (fun t : ℕ => (t : ℝ) ^ s * (-Real.exp (-a)) ^ t) := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- **(1)** For `a > 0` and `s ≥ 1`:
`Σ_{t ≥ 0} t^s (-1)^t e^(-a t) = s! Σ_{l ∈ ℤ} (a + (2l+1) i π)^(-(s+1))`, both series absolutely
convergent. -/
theorem summation_formula {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    Summable (fun t : ℕ => |(t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t))|) ∧
    Summable (fun l : ℤ => ‖1 / zpole a l ^ (s + 1)‖) ∧
    ((∑' t : ℕ, (t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t)) : ℝ) : ℂ) =
      (s ! : ℂ) * ∑' l : ℤ, 1 / zpole a l ^ (s + 1) := by
  refine ⟨?_, summable_norm_iff.mpr (summable_zpole a s hs), ?_⟩
  · simp_rw [summand_eq]
    exact (real_summable ha s).abs
  · have hw : 0 < (wpt a).im := by
      rw [wpt_im]
      exact div_pos ha (by positivity)
    have hq := EisensteinSeries.qExpansion_identity hs (UpperHalfPlane.mk (wpt a) hw)
    rw [UpperHalfPlane.coe_mk] at hq
    have hL : ∑' n : ℤ, 1 / (wpt a + n) ^ (s + 1) =
        (-2 * (Real.pi : ℂ) * I) ^ (s + 1) * ∑' l : ℤ, 1 / zpole a l ^ (s + 1) := by
      rw [tsum_congr (term_eq a s), tsum_mul_left]
      congr 1
      exact negSucc'.tsum_eq (fun l => 1 / zpole a l ^ (s + 1))
    have hR : ∑' n : ℕ, (n : ℂ) ^ s * cexp (2 * Real.pi * I * wpt a) ^ n =
        ((∑' t : ℕ, (t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t)) : ℝ) : ℂ) := by
      rw [exp_wpt, Complex.ofReal_tsum]
      apply tsum_congr
      intro t
      rw [summand_eq]
      push_cast
      ring
    rw [hL, hR] at hq
    have hc := pow_ne_zero (s + 1) two_pi_I_ne_zero
    have hf : (s ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
    have h2 : (-2 * (Real.pi : ℂ) * I) ^ (s + 1) * ((s ! : ℂ) * ∑' l : ℤ, 1 / zpole a l ^ (s + 1)) =
        (-2 * (Real.pi : ℂ) * I) ^ (s + 1) *
          ((∑' t : ℕ, (t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t)) : ℝ) : ℂ) := by
      rw [mul_left_comm, hq]
      field_simp
    exact (mul_left_cancel₀ hc h2).symm

/-- **(1)** The complex sum `Σ_l z_l^(-(s+1))` is real. -/
theorem summation_formula_im {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    (∑' l : ℤ, 1 / zpole a l ^ (s + 1)).im = 0 := by
  have h := (summation_formula ha hs).2.2
  have hf : (s ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hT : ∑' l : ℤ, 1 / zpole a l ^ (s + 1) =
      (((∑' t : ℕ, (t : ℝ) ^ s * (-1) ^ t * Real.exp (-(a * t))) / (s ! : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, h]
    push_cast
    field_simp
  rw [hT, Complex.ofReal_im]

/-! ## (2) The shifted count vanishes at 0 -/

/-- `P(u) = E(u - 1)` as a rational polynomial. -/
noncomputable def Ppoly (k n : ℕ) : ℚ[X] := (Numerator.EPoly k n).comp (X - 1)

/-- **(2)** `E(-1) = 0` for `1 ≤ k ≤ n - 1`: the interior count at dilation `1` vanishes. -/
theorem EPoly_eval_neg_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Numerator.EPoly k n).eval (-1) = 0 := by
  have h := Degree.card_interior_eq_EPoly hk hkn (t := 1) le_rfl
  rw [LatticeCount.card_interior_of_lt (by omega : k * 1 < n)] at h
  push_cast at h
  have hne : ((-1 : ℚ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

/-- **(2)** `P(0) = 0` for `1 ≤ k ≤ n - 1`. -/
theorem Ppoly_eval_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Ppoly k n).eval 0 = 0 := by
  rw [Ppoly, eval_comp]
  simp only [eval_sub, eval_X, eval_one, zero_sub]
  exact EPoly_eval_neg_one hk hkn

theorem Ppoly_coeff_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Ppoly k n).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact Ppoly_eval_zero hk hkn

theorem Ppoly_eval_succ {k n : ℕ} (hkn : k ≤ n) (t : ℕ) :
    (Ppoly k n).eval ((t + 1 : ℕ) : ℚ) = (E k n t : ℚ) := by
  rw [Ppoly, eval_comp]
  simp only [eval_sub, eval_X, eval_one]
  push_cast
  rw [add_sub_cancel_right]
  exact Numerator.EPoly_eval hkn t

theorem Ppoly_natDegree_le (k n : ℕ) : (Ppoly k n).natDegree ≤ n - 1 := by
  rw [Ppoly]
  refine natDegree_comp_le.trans ?_
  have h1 : (X - 1 : ℚ[X]).natDegree = 1 := natDegree_X_sub_C 1
  rw [h1, mul_one]
  exact Numerator.EPoly_natDegree_le k n

/-! ## (3) The pole sum -/

/-- `p_s = [u^s] P` cast to `ℂ`. -/
noncomputable def pc (k n s : ℕ) : ℂ := ((Ppoly k n).coeff s : ℂ)

/-- The pole polynomial `Q(z) = Σ_{s=1}^{n-1} s! [u^s]P z^(n-1-s)`. -/
noncomputable def Qpoly (k n : ℕ) : ℂ[X] :=
  ∑ s ∈ Icc 1 (n - 1), C ((s ! : ℂ) * pc k n s) * X ^ (n - 1 - s)

theorem Qpoly_natDegree_le (k n : ℕ) : (Qpoly k n).natDegree ≤ n - 2 := by
  unfold Qpoly
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [mem_Icc] at hs
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

theorem Qpoly_eval (k n : ℕ) (z : ℂ) :
    (Qpoly k n).eval z = ∑ s ∈ Icc 1 (n - 1), (s ! : ℂ) * pc k n s * z ^ (n - 1 - s) := by
  unfold Qpoly
  rw [eval_finsetSum]
  simp [eval_C]

theorem Qpoly_div_pow (k n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Qpoly k n).eval z / z ^ n =
      ∑ s ∈ Icc 1 (n - 1), pc k n s * ((s ! : ℂ) * (1 / z ^ (s + 1))) := by
  rw [Qpoly_eval, sum_div]
  apply sum_congr rfl
  intro s hs
  rw [mem_Icc] at hs
  have h : z ^ n = z ^ (n - 1 - s) * z ^ (s + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h]
  field_simp

/-- `P(y) = Σ_{s=1}^{n-1} p_s y^s` (the constant term is `0`). -/
theorem Ppoly_eval_cast {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (y : ℚ) :
    (((Ppoly k n).eval y : ℚ) : ℂ) = ∑ s ∈ Icc 1 (n - 1), pc k n s * (y : ℂ) ^ s := by
  have hdeg : (Ppoly k n).natDegree < n := by
    have := Ppoly_natDegree_le k n
    omega
  rw [eval_eq_sum_range' hdeg]
  push_cast
  symm
  apply sum_subset
  · intro s hs
    rw [mem_Icc] at hs
    rw [mem_range]
    omega
  · intro s hs hns
    rw [mem_range] at hs
    rw [mem_Icc] at hns
    have h0 : s = 0 := by omega
    subst h0
    simp [pc, Ppoly_coeff_zero hk hkn]

theorem hasSum_pow_mul {a : ℝ} (ha : 0 < a) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun u : ℕ => (u : ℂ) ^ s * (-(Real.exp (-a) : ℂ)) ^ u)
      ((s ! : ℂ) * ∑' l : ℤ, 1 / zpole a l ^ (s + 1)) := by
  have h1 := (real_summable ha s).hasSum
  have h2 := (summation_formula ha hs).2.2
  simp_rw [summand_eq] at h2
  rw [← h2]
  have h3 := Complex.hasSum_ofReal.mpr h1
  convert h3 using 1
  funext u
  push_cast
  ring

/-- **(3)** The pole sum: for `1 ≤ k ≤ n - 1` and `a > 0`, the series `Σ_l Q(z_l)/z_l^n` converges
and `H(-e^(-a)) = -e^a (1 + e^(-a))^n Σ_l Q(z_l)/z_l^n`, `H` the real numerator. -/
theorem pole_sum {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {a : ℝ} (ha : 0 < a) :
    Summable (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n) ∧
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n *
        ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n := by
  set x : ℝ := Real.exp (-a) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set S : Finset ℕ := Icc 1 (n - 1) with hSdef
  set T : ℕ → ℂ := fun s => ∑' l : ℤ, 1 / zpole a l ^ (s + 1) with hTdef
  -- the pieces in `l`
  have hpiece : ∀ s ∈ S, HasSum (fun l : ℤ => pc k n s * ((s ! : ℂ) * (1 / zpole a l ^ (s + 1))))
      (pc k n s * ((s ! : ℂ) * T s)) := by
    intro s hs
    rw [hSdef, mem_Icc] at hs
    exact ((summable_zpole a s hs.1).hasSum.mul_left (s ! : ℂ)).mul_left (pc k n s)
  have hlsum := hasSum_sum hpiece
  have hQ : (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n) =
      fun l => ∑ s ∈ S, pc k n s * ((s ! : ℂ) * (1 / zpole a l ^ (s + 1))) := by
    funext l
    exact Qpoly_div_pow k n (zpole_ne_zero a l)
  rw [hQ]
  refine ⟨hlsum.summable, ?_⟩
  rw [hlsum.tsum_eq]
  -- the series in `u`
  set V : ℂ := ∑ s ∈ S, pc k n s * ((s ! : ℂ) * T s) with hV
  set g : ℕ → ℂ := fun u => ∑ s ∈ S, pc k n s * ((u : ℂ) ^ s * (-(x : ℂ)) ^ u) with hg
  have hA : HasSum g V := by
    apply hasSum_sum
    intro s hs
    rw [hSdef, mem_Icc] at hs
    exact (hasSum_pow_mul ha hs.1).mul_left (pc k n s)
  have hg0 : g 0 = 0 := by
    rw [hg]
    simp only
    apply sum_eq_zero
    intro s hs
    rw [hSdef, mem_Icc] at hs
    rw [Nat.cast_zero, zero_pow (by omega)]
    simp
  have hB : HasSum (fun t => g (t + 1)) V := by
    have := (hasSum_nat_add_iff' 1).mpr hA
    simpa [hg0] using this
  have hgt : ∀ t : ℕ, g (t + 1) = (-(x : ℂ)) * (((E k n t : ℝ) : ℂ) * (-(x : ℂ)) ^ t) := by
    intro t
    have h1 := Ppoly_eval_cast hk hkn ((t + 1 : ℕ) : ℚ)
    rw [Ppoly_eval_succ (by omega) t] at h1
    calc g (t + 1) = (∑ s ∈ S, pc k n s * ((((t + 1 : ℕ) : ℚ) : ℂ)) ^ s) *
          ((-(x : ℂ)) * (-(x : ℂ)) ^ t) := by
          rw [hg]
          simp only
          rw [sum_mul]
          apply sum_congr rfl
          intro s _
          push_cast
          ring
      _ = (((E k n t : ℚ)) : ℂ) * ((-(x : ℂ)) * (-(x : ℂ)) ^ t) := by
          rw [hSdef, ← h1]
      _ = (-(x : ℂ)) * (((E k n t : ℝ) : ℂ) * (-(x : ℂ)) ^ t) := by
          push_cast
          ring
  simp_rw [hgt] at hB
  -- the real series of `Numerator.series_hasSum`, cast to `ℂ`
  have hE := Numerator.series_hasSum hk (by omega : k ≤ n) hx0 hx1
  generalize hh : (((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-x)) = h at hE ⊢
  have hEc := (Complex.ofRealCLM.hasSum hE).mul_left (-(x : ℂ))
  have hfun : (fun t : ℕ => (-(x : ℂ)) * (((E k n t : ℝ) : ℂ) * (-(x : ℂ)) ^ t)) =
      (fun t : ℕ => (-(x : ℂ)) * Complex.ofRealCLM ((E k n t : ℝ) * (-x) ^ t)) := by
    funext t
    simp
  rw [hfun] at hB
  have huniq := hB.unique hEc
  rw [huniq]
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have h1x : (1 + (x : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + x := by linarith
    exact_mod_cast this.ne'
  have hexp : cexp (a : ℂ) * x = 1 := by
    rw [hxdef]
    push_cast
    rw [← Complex.exp_add]
    simp
  simp only [Complex.ofRealCLM_apply]
  push_cast
  have hrw : -cexp (a : ℂ) * (1 + (x : ℂ)) ^ n * (-(x : ℂ) * ((h : ℂ) / (1 + (x : ℂ)) ^ n)) =
      (cexp (a : ℂ) * x) * h * ((1 + (x : ℂ)) ^ n / (1 + (x : ℂ)) ^ n) := by
    ring
  rw [hrw, hexp, div_self (pow_ne_zero _ h1x)]
  ring

/-- The text's form of the pole polynomial: `Σ_{p=0}^{n-2} (d_P - p)! [u^(d_P - p)]P z^p`. -/
theorem Qpoly_eval_text (k n : ℕ) (z : ℂ) :
    (Qpoly k n).eval z =
      ∑ p ∈ range (n - 1), ((n - 1 - p) ! : ℂ) * pc k n (n - 1 - p) * z ^ p := by
  rw [Qpoly_eval]
  apply sum_nbij' (fun s => n - 1 - s) (fun p => n - 1 - p)
  · intro s hs
    simp only [mem_Icc, mem_range] at hs ⊢
    omega
  · intro p hp
    simp only [mem_Icc, mem_range] at hp ⊢
    omega
  · intro s hs
    simp only [mem_Icc] at hs ⊢
    omega
  · intro p hp
    simp only [mem_range] at hp ⊢
    omega
  · intro s hs
    rw [mem_Icc] at hs
    rw [show n - 1 - (n - 1 - s) = s by omega]

/-- `f_I(k) = Σ_{i<k} (-1)^i C(n,i) (k-i)^(n-1) / (n-1)!`. -/
noncomputable def fI (k n : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ (n - 1) / ((n - 1) ! : ℝ)

/-- The normalized pole polynomial `C_pole(z) = Q(z) / (d_P! f_I(k))`, `d_P = n - 1`. -/
noncomputable def Cpole (k n : ℕ) (z : ℂ) : ℂ :=
  (Qpoly k n).eval z / (((n - 1) ! : ℂ) * (fI k n : ℂ))

/-- **(3)**, the text's normalization: with `C_pole = Q/(d_P! f_I(k))` and `f_I(k) ≠ 0`,
`H(-e^(-a)) = -e^a (1 + e^(-a))^n d_P! f_I(k) Σ_l C_pole(z_l)/z_l^n`. -/
theorem pole_sum_normalized {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {a : ℝ} (ha : 0 < a)
    (hf : fI k n ≠ 0) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n * ((n - 1) ! : ℂ) * (fI k n : ℂ) *
        ∑' l : ℤ, Cpole k n (zpole a l) / zpole a l ^ n := by
  rw [(pole_sum hk hkn ha).2]
  have hc1 : ((n - 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc2 : (fI k n : ℂ) ≠ 0 := by exact_mod_cast hf
  have h1 : (fun l : ℤ => Cpole k n (zpole a l) / zpole a l ^ n) =
      fun l => ((Qpoly k n).eval (zpole a l) / zpole a l ^ n) / (((n - 1) ! : ℂ) * (fI k n : ℂ)) := by
    funext l
    rw [Cpole, div_div, div_div, mul_comm (zpole a l ^ n)]
  rw [h1, tsum_div_const]
  generalize (∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n) = Y
  field_simp

/-! ## (4) The nearest direction -/

/-- `a = -k log r_j` at the grid node `j`. -/
noncomputable def aGrid (k n j : ℕ) : ℝ := -(k : ℝ) * Real.log (gridR k n j)

theorem zpole_zero (a : ℝ) : zpole a 0 = (a : ℂ) + Real.pi * I := by
  simp [zpole]

/-- **(4)** `exp(-z_0/k) = r_j exp(-iπ/k)`. -/
theorem exp_neg_z0_div {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    cexp (-zpole (aGrid k n j) 0 / k) =
      (gridR k n j : ℂ) * cexp (-(((Real.pi / k : ℝ) : ℂ) * I)) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  have hr := gridR_pos hj hjk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : -zpole (aGrid k n j) 0 / k =
      ((Real.log (gridR k n j) : ℝ) : ℂ) + -(((Real.pi / k : ℝ) : ℂ) * I) := by
    rw [zpole_zero, aGrid]
    push_cast
    field_simp
    ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- **(4)** `exp(-z_0) = -r_j^k`, a negative real. -/
theorem exp_neg_z0 {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    cexp (-zpole (aGrid k n j) 0) = -((gridR k n j ^ k : ℝ) : ℂ) := by
  have hr := gridR_pos hj hjk
  have h1 : -zpole (aGrid k n j) 0 =
      (((k : ℝ) * Real.log (gridR k n j) : ℝ) : ℂ) + -((Real.pi : ℂ) * I) := by
    rw [zpole_zero, aGrid]
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_neg_pi_mul_I, ← Complex.ofReal_exp, Real.exp_nat_mul,
    Real.exp_log hr]
  push_cast
  ring

/-- **(4)** `k^(-n) exp(-z_0) (1 - exp(-z_0/k))^(-n)` is real of sign `(-1)^(j+1)`: it equals
`(-1)^(j+1) k^(-n) r_j^k (sin((j+c)π/n)/sin(π/k))^n`, and that real number is positive. -/
theorem nearest_direction {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ((k : ℂ) ^ n)⁻¹ * cexp (-zpole (aGrid k n j) 0) *
        ((1 - cexp (-zpole (aGrid k n j) 0 / k)) ^ n)⁻¹ =
      (-1) ^ (j + 1) * ((((k : ℝ) ^ n)⁻¹ * gridR k n j ^ k *
        (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) : ℂ) ∧
    0 < ((k : ℝ) ^ n)⁻¹ * gridR k n j ^ k *
        (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  have hr := gridR_pos hj hjk
  have hinv := inv_pow_one_sub_ratio_mul_exp_neg h1 h2 h3 n j (grid_nphi hn j)
  have hB := sin_ratio_inv_pos h1 h2 h3 n
  rw [exp_neg_z0_div hj hjk, exp_neg_z0 hj hjk, grid_angle hk hn j]
  rw [gridR_eq_sineRatio hk hn j] at hr ⊢
  refine ⟨?_, ?_⟩
  · rw [hinv]
    push_cast
    ring
  · have hk' : (0 : ℝ) < (k : ℝ) ^ n := by positivity
    exact mul_pos (mul_pos (inv_pos.mpr hk') (pow_pos hr k)) hB

/-- `J(v) = α v + log (v / (2 sinh (v/2)))` with `α = 1/2 - k/n` (principal logarithm). -/
noncomputable def Jfun (k n : ℕ) (v : ℂ) : ℂ :=
  (1 / 2 - (k : ℂ) / n) * v + Complex.log (v / (2 * Complex.sinh (v / 2)))

theorem two_sinh_half (v : ℂ) : 2 * Complex.sinh (v / 2) = cexp (v / 2) * (1 - cexp (-v)) := by
  rw [Complex.two_sinh, mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

/-- `exp(n J(z/k)) / z^n = k^(-n) exp(-z) (1 - exp(-z/k))^(-n)` whenever `z ≠ 0` and
`1 - exp(-z/k) ≠ 0`; the value of `exp(n log w) = w^n` does not depend on the branch. -/
theorem exp_J_div {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {z : ℂ} (hz : z ≠ 0)
    (h1 : 1 - cexp (-z / k) ≠ 0) :
    cexp (n * Jfun k n (z / k)) / z ^ n = ((k : ℂ) ^ n)⁻¹ * cexp (-z) * ((1 - cexp (-z / k)) ^ n)⁻¹ := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set v : ℂ := z / k with hv
  have hv0 : v ≠ 0 := div_ne_zero hz hk'
  have hneg : -z / k = -v := by rw [hv, neg_div]
  rw [hneg] at h1 ⊢
  have hsinh : 2 * Complex.sinh (v / 2) = cexp (v / 2) * (1 - cexp (-v)) := two_sinh_half v
  have hw : v / (2 * Complex.sinh (v / 2)) ≠ 0 := by
    rw [hsinh]
    exact div_ne_zero hv0 (mul_ne_zero (Complex.exp_ne_zero _) h1)
  have hz' : z = k * v := by rw [hv]; field_simp
  have hlin : (n : ℂ) * ((1 / 2 - (k : ℂ) / n) * v) = n * (v / 2) + -z := by
    rw [hz']
    field_simp
    ring
  unfold Jfun
  rw [mul_add, Complex.exp_add, Complex.exp_nat_mul (Complex.log _) n, Complex.exp_log hw, hlin,
    Complex.exp_add, Complex.exp_nat_mul, hsinh, hz']
  have he : cexp (v / 2) ≠ 0 := Complex.exp_ne_zero _
  rw [div_pow, mul_pow, mul_pow]
  field_simp

theorem one_sub_exp_z0_ne {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    1 - cexp (-zpole (aGrid k n j) 0 / k) ≠ 0 := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  rw [exp_neg_z0_div hj hjk, gridR_eq_sineRatio hk hn j, one_sub_ratio_mul_exp_neg h1 h2 h3]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  have : 0 < Real.sin (Real.pi / k) / Real.sin (j * Real.pi / n + Real.pi / k) :=
    div_pos (sin_alpha_pos h1 h2 h3) (sin_add_pos h1 h2 h3)
  exact_mod_cast this.ne'

/-- (4), in the text's `J` form (lines 140-144): `exp(n J(z_0/k)) / z_0^n` is real of sign `(-1)^(j+1)`. -/
theorem nearest_direction_J {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    cexp (n * Jfun k n (zpole (aGrid k n j) 0 / k)) / zpole (aGrid k n j) 0 ^ n =
      (-1) ^ (j + 1) * ((((k : ℝ) ^ n)⁻¹ * gridR k n j ^ k *
        (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) : ℂ) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  rw [exp_J_div hk hn (zpole_ne_zero _ 0) (one_sub_exp_z0_ne hj hjk)]
  exact (nearest_direction hj hjk).1

/-- **(4)** at every grid node `1 ≤ j ≤ D - 1`, `D = n - ⌈n/k⌉`. -/
theorem nearest_direction_node {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjD : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1) :
    ((k : ℂ) ^ n)⁻¹ * cexp (-zpole (aGrid k n j) 0) *
        ((1 - cexp (-zpole (aGrid k n j) 0 / k)) ^ n)⁻¹ =
      (-1) ^ (j + 1) * ((((k : ℝ) ^ n)⁻¹ * gridR k n j ^ k *
        (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n : ℝ) : ℂ) ∧
    0 < ((k : ℝ) ^ n)⁻¹ * gridR k n j ^ k *
        (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n :=
  nearest_direction hj (Reversal.grid_node hk hj hjD).2.1

/-! ## (5) Every real `a` -/

/-- `G_s(a) = Σ_l z_l^(-(s+1))`. -/
noncomputable def Gs (a : ℝ) (s : ℕ) : ℂ := ∑' l : ℤ, 1 / zpole a l ^ (s + 1)

/-- For every real `a`, the pole series is the finite combination `Σ_s p_s s! G_s(a)`. -/
theorem hasSum_Q_div (k n : ℕ) (a : ℝ) :
    HasSum (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n)
      (∑ s ∈ Icc 1 (n - 1), pc k n s * ((s ! : ℂ) * Gs a s)) := by
  have hpiece : ∀ s ∈ Icc 1 (n - 1), HasSum
      (fun l : ℤ => pc k n s * ((s ! : ℂ) * (1 / zpole a l ^ (s + 1))))
      (pc k n s * ((s ! : ℂ) * Gs a s)) := by
    intro s hs
    rw [mem_Icc] at hs
    exact ((summable_zpole a s hs.1).hasSum.mul_left (s ! : ℂ)).mul_left (pc k n s)
  have h := hasSum_sum hpiece
  have hQ : (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n) =
      fun l => ∑ s ∈ Icc 1 (n - 1), pc k n s * ((s ! : ℂ) * (1 / zpole a l ^ (s + 1))) := by
    funext l
    exact Qpoly_div_pow k n (zpole_ne_zero a l)
  rw [hQ]
  exact h

theorem zpole_neg (a : ℝ) (l : ℤ) : zpole a l = -zpole (-a) (negSucc' l) := by
  simp only [zpole, negSucc', Equiv.coe_fn_mk]
  push_cast
  ring

theorem Gs_neg (a : ℝ) (s : ℕ) : Gs a s = (-1) ^ (s + 1) * Gs (-a) s := by
  unfold Gs
  have h : ∀ l : ℤ, 1 / zpole a l ^ (s + 1) =
      (-1) ^ (s + 1) * (1 / zpole (-a) (negSucc' l) ^ (s + 1)) := by
    intro l
    rw [zpole_neg a l, neg_pow]
    have hw := zpole_ne_zero (-a) (negSucc' l)
    have h1 : ((-1 : ℂ) ^ (s + 1)) * (-1) ^ (s + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp
    linear_combination -h1
  rw [tsum_congr h, tsum_mul_left]
  congr 1
  exact negSucc'.tsum_eq (fun l => 1 / zpole (-a) l ^ (s + 1))

/-- `T_s(y) = Σ_u u^s (-y)^u`. -/
noncomputable def Tr (y : ℝ) (s : ℕ) : ℝ := ∑' u : ℕ, (u : ℝ) ^ s * (-y) ^ u

theorem fact_Gs {b : ℝ} (hb : 0 < b) {s : ℕ} (hs : 1 ≤ s) :
    (s ! : ℂ) * Gs b s = ((Tr (Real.exp (-b)) s : ℝ) : ℂ) := by
  have h := (summation_formula hb hs).2.2
  simp_rw [summand_eq] at h
  exact h.symm

theorem Ppoly_eval_castK {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n - 1) (y : ℚ) :
    (((Ppoly k n).eval y : ℚ) : K) =
      ∑ s ∈ Icc 1 (n - 1), (((Ppoly k n).coeff s : ℚ) : K) * (y : K) ^ s := by
  have hdeg : (Ppoly k n).natDegree < n := by
    have := Ppoly_natDegree_le k n
    omega
  rw [eval_eq_sum_range' hdeg]
  push_cast
  symm
  apply sum_subset
  · intro s hs
    rw [mem_Icc] at hs
    rw [mem_range]
    omega
  · intro s hs hns
    rw [mem_range] at hs
    rw [mem_Icc] at hns
    have h0 : s = 0 := by omega
    subst h0
    simp [Ppoly_coeff_zero hk hkn]

theorem sign_aux (y h : ℝ) (hy : y ≠ 0) (n i : ℕ) (hi : i < n) :
    (-1) ^ (n - 1) * h * (-y) ^ (n - i) = -(y ^ n * (h * (-(1 / y)) ^ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m + 1 := ⟨n - i - 1, by omega⟩
  rw [show i + m + 1 - 1 = i + m by omega, show i + m + 1 - i = m + 1 by omega]
  have hsq : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  rw [neg_pow y, neg_pow (1 / y), div_pow, one_pow]
  field_simp
  linear_combination (-(-1 : ℝ) ^ i * h * y ^ (m + 1) * y ^ i) * hsq

/-- The real series `B = Σ_u P(-u) (-y)^u` for `0 < y < 1`, written as `Σ_s p_s (-1)^s Σ_u u^s (-y)^u`. -/
noncomputable def BR (k n : ℕ) (y : ℝ) : ℝ :=
  ∑ s ∈ Icc 1 (n - 1), (((Ppoly k n).coeff s : ℚ) : ℝ) * ((-1) ^ s * Tr y s)

theorem hasSum_BR {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun u : ℕ => (((Ppoly k n).eval (-(u : ℚ)) : ℚ) : ℝ) * (-y) ^ u) (BR k n y) := by
  have hy : ‖-y‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hy0]
    exact hy1
  have h := hasSum_sum (s := Icc 1 (n - 1))
    (f := fun (s u : ℕ) => (((Ppoly k n).coeff s : ℚ) : ℝ) * ((-1) ^ s * ((u : ℝ) ^ s * (-y) ^ u)))
    (fun s _ => ((summable_pow_mul_geometric_of_norm_lt_one s hy).hasSum.mul_left
      ((-1) ^ s)).mul_left _)
  have hfun : (fun u : ℕ => (((Ppoly k n).eval (-(u : ℚ)) : ℚ) : ℝ) * (-y) ^ u) =
      fun u : ℕ => ∑ s ∈ Icc 1 (n - 1),
        (((Ppoly k n).coeff s : ℚ) : ℝ) * ((-1) ^ s * ((u : ℝ) ^ s * (-y) ^ u)) := by
    funext u
    rw [Ppoly_eval_castK hk hkn, sum_mul]
    apply sum_congr rfl
    intro s _
    push_cast
    rw [neg_pow (u : ℝ)]
    ring
  rw [hfun]
  exact h

/-- Reciprocity (`Reciprocity.reciprocity`) evaluated at `-y`, `0 < y < 1`:
`H(-1/y) y^n = (1 + y)^n y B`, where `B = Σ_u P(-u) (-y)^u = Σ_u E(-u-1) (-y)^u`. -/
theorem reversed_eval {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(1 / y)) * y ^ n =
      (1 + y) ^ n * y * BR k n y := by
  have hn : 1 ≤ n := by omega
  have hB := hasSum_BR hk hkn hy0 hy1
  set fB : ℕ → ℝ := fun t => ((Reciprocity.seqB (Numerator.EPoly k n) t : ℚ) : ℝ) with hfB
  have hf0 : fB 0 * (-y) ^ 0 = 0 := by
    simp [hfB, Reciprocity.seqB]
  have hfs : ∀ u : ℕ, fB (u + 1) * (-y) ^ (u + 1) =
      (-y) * ((((Ppoly k n).eval (-(u : ℚ)) : ℚ) : ℝ) * (-y) ^ u) := by
    intro u
    simp only [hfB, Reciprocity.seqB, if_neg (Nat.succ_ne_zero u)]
    rw [Ppoly, eval_comp]
    simp only [eval_sub, eval_X, eval_one]
    rw [show (-((u + 1 : ℕ) : ℚ)) = -(u : ℚ) - 1 by push_cast; ring]
    ring
  have hA : HasSum (fun t => fB t * (-y) ^ t) ((-y) * BR k n y) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [sum_range_one, hf0, sub_zero]
    simp_rw [hfs]
    exact hB.mul_left (-y)
  have hC := Numerator.hasSum_coeff_mul (((1 - X) ^ n : ℝ[X])) fB hA
  set LQ : PowerSeries ℚ := (1 - PowerSeries.X) ^ n *
    PowerSeries.mk (Reciprocity.seqB (Numerator.EPoly k n)) with hLQ
  have hmap : ((((1 - X) ^ n : ℝ[X])) : PowerSeries ℝ) * PowerSeries.mk fB =
      PowerSeries.map (Rat.castHom ℝ) LQ := by
    rw [hLQ, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, Polynomial.coe_pow,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    congr 1
  have hL : ∀ t, PowerSeries.coeff t LQ = if 1 ≤ t ∧ t ≤ n then
      (-1) ^ (n - 1) * Reciprocity.hcoef (n - 1) (Numerator.EPoly k n) (n - t) else 0 := by
    intro t
    have h := Reciprocity.coeff_lhs (n - 1) (Numerator.EPoly k n)
      (Numerator.EPoly_natDegree_le k n) t
    rw [show n - 1 + 1 = n by omega] at h
    exact h
  have hcoef : ∀ t, PowerSeries.coeff t ((((1 - X) ^ n : ℝ[X]) : PowerSeries ℝ) * PowerSeries.mk fB) =
      ((PowerSeries.coeff t LQ : ℚ) : ℝ) := by
    intro t
    rw [hmap, PowerSeries.coeff_map]
    rfl
  simp only [hcoef] at hC
  have hfin : HasSum (fun t => ((PowerSeries.coeff t LQ : ℚ) : ℝ) * (-y) ^ t)
      (∑ t ∈ range (n + 1), ((PowerSeries.coeff t LQ : ℚ) : ℝ) * (-y) ^ t) := by
    apply hasSum_sum_of_ne_finset_zero
    intro t ht
    rw [mem_range] at ht
    rw [hL, if_neg (by omega)]
    simp
  have huniq := hC.unique hfin
  -- `huniq : (1 - (-y))^n * (-y * B) = Σ_{t ≤ n} c_t (-y)^t`
  have hnum : ∀ i, (((Numerator.numerator k n).coeff i : ℤ) : ℚ) =
      Reciprocity.hcoef (n - 1) (Numerator.EPoly k n) i := by
    intro i
    have h := congrArg (fun p => Polynomial.coeff p i)
      (Degree.numerator_map_eq_numPoly hk (by omega : k ≤ n))
    simp only [Polynomial.coeff_map, eq_intCast] at h
    rw [h, Reciprocity.numPoly_coeff _ _ (Numerator.EPoly_natDegree_le k n)]
  have hHdeg : ((Numerator.numerator k n).map (Int.castRingHom ℝ)).natDegree < n + 1 := by
    have h1 := Numerator.numerator_natDegree_le k n
    have h2 := natDegree_map_le (f := Int.castRingHom ℝ) (p := Numerator.numerator k n)
    omega
  have hy : y ≠ 0 := hy0.ne'
  have hrefl : ∑ t ∈ range (n + 1), ((PowerSeries.coeff t LQ : ℚ) : ℝ) * (-y) ^ t =
      -(y ^ n * ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-(1 / y))) := by
    rw [← sum_range_reflect, eval_eq_sum_range' hHdeg, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show n + 1 - 1 - i = n - i by omega, Polynomial.coeff_map, eq_intCast]
    rcases Nat.lt_or_ge i n with hin | hin
    · rw [hL, if_pos (by omega), show n - (n - i) = i by omega, ← hnum i]
      push_cast
      exact sign_aux y _ hy n i hin
    · have hi' : i = n := by omega
      subst hi'
      rw [hL, if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt
        (by have := Numerator.numerator_natDegree_le k i; omega)]
      simp
  rw [hrefl] at huniq
  simp only [eval_pow, eval_sub, eval_one, eval_X, sub_neg_eq_add] at huniq
  linear_combination huniq

/-- (5) The identity (3) for `a < 0`, through the reciprocity lemma (`reversed_eval`). -/
theorem pole_sum_neg {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {a : ℝ} (ha : a < 0) :
    Summable (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n) ∧
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n *
        ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n := by
  have hQ := hasSum_Q_div k n a
  refine ⟨hQ.summable, ?_⟩
  rw [hQ.tsum_eq]
  have hy0 : 0 < Real.exp a := Real.exp_pos a
  have hy1 : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
  have hb : 0 < -a := by linarith
  have hsum : ∑ s ∈ Icc 1 (n - 1), pc k n s * ((s ! : ℂ) * Gs a s) =
      -((BR k n (Real.exp a) : ℝ) : ℂ) := by
    rw [BR]
    push_cast
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hs
    have h1 : (s ! : ℂ) * Gs a s = (-1) ^ (s + 1) * ((s ! : ℂ) * Gs (-a) s) := by
      rw [Gs_neg a s]
      ring
    rw [h1, fact_Gs hb hs.1, neg_neg, pc]
    ring
  rw [hsum]
  have hrev := reversed_eval hk hkn hy0 hy1
  rw [Real.exp_neg] at ⊢
  generalize Real.exp a = y at hy0 hy1 hrev ⊢
  have hy : y ≠ 0 := hy0.ne'
  have hH : ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-y⁻¹) =
      (1 + y) ^ n * y * BR k n y / y ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hy), inv_eq_one_div]
    exact hrev
  rw [hH]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  push_cast
  rw [inv_eq_one_div, one_add_div hy', div_pow]
  field_simp
  ring

theorem zpole_norm_le (a : ℝ) (l : ℤ) : ‖zpole 0 l‖ ≤ ‖zpole a l‖ := by
  have h0 : |(zpole 0 l).im| = ‖zpole 0 l‖ := Complex.abs_im_eq_norm.mpr (by rw [zpole_re])
  rw [← h0, zpole_im, ← zpole_im a l]
  exact Complex.abs_im_le_norm _

theorem continuous_Gs {s : ℕ} (hs : 1 ≤ s) : Continuous (fun a : ℝ => Gs a s) := by
  unfold Gs
  apply continuous_tsum (u := fun l => ‖1 / zpole 0 l ^ (s + 1)‖)
  · intro l
    have hz : Continuous (fun a : ℝ => zpole a l) := by
      unfold zpole
      fun_prop
    exact continuous_const.div (hz.pow _) (fun a => pow_ne_zero _ (zpole_ne_zero a l))
  · exact summable_norm_iff.mpr (summable_zpole 0 s hs)
  · intro l a
    rw [norm_div, norm_div, norm_one, norm_pow, norm_pow]
    apply one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (zpole_ne_zero 0 l)) _)
    exact pow_le_pow_left₀ (norm_nonneg _) (zpole_norm_le a l) _

/-- The pole series is a continuous function of the real parameter `a`. -/
theorem continuous_poleSeries (k n : ℕ) :
    Continuous (fun a : ℝ => ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n) := by
  have h : (fun a : ℝ => ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n) =
      fun a => ∑ s ∈ Icc 1 (n - 1), pc k n s * ((s ! : ℂ) * Gs a s) := by
    funext a
    exact (hasSum_Q_div k n a).tsum_eq
  rw [h]
  apply continuous_finsetSum
  intro s hs
  rw [mem_Icc] at hs
  exact continuous_const.mul (continuous_const.mul (continuous_Gs hs.1))

/-- (5) The identity (3) at `a = 0`, by continuity from `a > 0`. -/
theorem pole_sum_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-1) : ℝ) : ℂ) =
      -(2 : ℂ) ^ n * ∑' l : ℤ, (Qpoly k n).eval (zpole 0 l) / zpole 0 l ^ n := by
  set H := (Numerator.numerator k n).map (Int.castRingHom ℝ) with hHdef
  have hL : Continuous (fun a : ℝ => ((H.eval (-Real.exp (-a)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Polynomial.continuous H).comp (Real.continuous_exp.comp continuous_neg).neg)
  have hR : Continuous (fun a : ℝ => -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n *
      ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n) := by
    refine Continuous.mul (Continuous.mul ?_ ?_) (continuous_poleSeries k n)
    · exact (Complex.continuous_ofReal.comp Real.continuous_exp).neg
    · exact (continuous_const.add
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).pow n
  have hclosed := isClosed_eq hL hR
  have hsub : Set.Ioi (0 : ℝ) ⊆ {a | ((H.eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n *
        ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n} := by
    intro a ha
    exact (pole_sum hk hkn ha).2
  have h0 := hclosed.closure_subset_iff.mpr hsub
  rw [closure_Ioi] at h0
  have h00 := h0 (Set.mem_Ici.mpr le_rfl)
  simp only [Set.mem_ofPred_eq, neg_zero, Real.exp_zero] at h00
  rw [h00]
  push_cast
  ring

/-- (5) The pole-sum identity for every real `a` (`a > 0`: `pole_sum`; `a < 0`: `pole_sum_neg`;
`a = 0`: `pole_sum_zero`). -/
theorem pole_sum_real {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ) :
    Summable (fun l : ℤ => (Qpoly k n).eval (zpole a l) / zpole a l ^ n) ∧
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n *
        ∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact pole_sum_neg hk hkn ha
  · subst ha
    refine ⟨(hasSum_Q_div k n 0).summable, ?_⟩
    simp only [neg_zero, Real.exp_zero]
    rw [pole_sum_zero hk hkn]
    push_cast
    ring
  · exact pole_sum hk hkn ha

/-! ## The normalization `f_I(k)` is the top coefficient of `P` -/

theorem coeff_comp_linear_top (p q : ℚ[X]) (N : ℕ) (hp : p.natDegree ≤ N)
    (hq : q.natDegree = 1) : (p.comp q).coeff N = p.coeff N * q.leadingCoeff ^ N := by
  rcases Nat.lt_or_ge p.natDegree N with h | h
  · have h1 : (p.comp q).natDegree < N := by
      refine lt_of_le_of_lt natDegree_comp_le ?_
      rw [hq, mul_one]
      exact h
    rw [coeff_eq_zero_of_natDegree_lt h1, coeff_eq_zero_of_natDegree_lt h, zero_mul]
  · have hN : p.natDegree = N := le_antisymm hp h
    have h2 := coeff_comp_degree_mul_degree (p := p) (q := q) (by rw [hq]; exact one_ne_zero)
    rw [hq, mul_one, hN] at h2
    rw [h2, leadingCoeff, hN]

theorem binomPoly_coeff_top (a b m : ℕ) (ha : a ≠ 0) :
    (Numerator.binomPoly a b m).coeff m = (a : ℚ) ^ m / (m ! : ℚ) := by
  unfold Numerator.binomPoly
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  rw [coeff_C_mul, coeff_comp_linear_top _ _ m (descPochhammer_natDegree ℚ m).le
    (natDegree_linear ha'), leadingCoeff_linear ha']
  have h1 : (descPochhammer ℚ m).coeff m = 1 := by
    have := (monic_descPochhammer ℚ m).leadingCoeff
    rwa [leadingCoeff, descPochhammer_natDegree] at this
  rw [h1]
  field_simp

theorem EPoly_coeff_top (k n : ℕ) :
    (Numerator.EPoly k n).coeff (n - 1) = ∑ i ∈ range k, (-1 : ℚ) ^ i * (n.choose i : ℚ) *
      ((k - i : ℕ) : ℚ) ^ (n - 1) / ((n - 1) ! : ℚ) := by
  unfold Numerator.EPoly
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [coeff_C_mul, binomPoly_coeff_top _ _ _ (by omega)]
  ring

theorem Ppoly_coeff_top (k n : ℕ) :
    (Ppoly k n).coeff (n - 1) = (Numerator.EPoly k n).coeff (n - 1) := by
  have h1 : (X - 1 : ℚ[X]).natDegree = 1 := natDegree_X_sub_C 1
  have h2 : (X - 1 : ℚ[X]).leadingCoeff = 1 := leadingCoeff_X_sub_C 1
  rw [Ppoly, coeff_comp_linear_top (Numerator.EPoly k n) (X - 1) (n - 1)
    (Numerator.EPoly_natDegree_le k n) h1, h2, one_pow, mul_one]

/-- `f_I(k)` is the top coefficient `[u^(n-1)] P` (equivalently `[t^(n-1)] E`). -/
theorem fI_eq_coeff (k n : ℕ) : fI k n = (((Ppoly k n).coeff (n - 1) : ℚ) : ℝ) := by
  rw [Ppoly_coeff_top, EPoly_coeff_top, fI]
  push_cast
  rfl

/-- With this normalization the pole polynomial takes the value `1` at `0`. -/
theorem Cpole_zero {k n : ℕ} (hn : 2 ≤ n) (hf : fI k n ≠ 0) : Cpole k n 0 = 1 := by
  have hc1 : ((n - 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc2 : (fI k n : ℂ) ≠ 0 := by exact_mod_cast hf
  have hQ0 : (Qpoly k n).eval 0 = ((n - 1) ! : ℂ) * pc k n (n - 1) := by
    rw [Qpoly_eval_text]
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm, sum_range_succ']
    simp
  have hpc : pc k n (n - 1) = (fI k n : ℂ) := by
    rw [pc, fI_eq_coeff]
    push_cast
    rfl
  rw [Cpole, hQ0, hpc]
  field_simp

/-- **(5)** The normalized form of (3) for every real `a` (assuming `f_I(k) ≠ 0`). -/
theorem pole_sum_normalized_real {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) (a : ℝ)
    (hf : fI k n ≠ 0) :
    ((((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval (-Real.exp (-a)) : ℝ) : ℂ) =
      -(Real.exp a : ℂ) * (1 + (Real.exp (-a) : ℂ)) ^ n * ((n - 1) ! : ℂ) * (fI k n : ℂ) *
        ∑' l : ℤ, Cpole k n (zpole a l) / zpole a l ^ n := by
  rw [(pole_sum_real hk hkn a).2]
  have hc1 : ((n - 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc2 : (fI k n : ℂ) ≠ 0 := by exact_mod_cast hf
  have h1 : (fun l : ℤ => Cpole k n (zpole a l) / zpole a l ^ n) =
      fun l => ((Qpoly k n).eval (zpole a l) / zpole a l ^ n) / (((n - 1) ! : ℂ) * (fI k n : ℂ)) := by
    funext l
    rw [Cpole, div_div, div_div, mul_comm (zpole a l ^ n)]
  rw [h1, tsum_div_const]
  generalize (∑' l : ℤ, (Qpoly k n).eval (zpole a l) / zpole a l ^ n) = Y
  field_simp

/-! ## The hypotheses can all hold: each main theorem at concrete numbers -/

/-- `f_I(3)` for `n = 7`: `(3^6 - 7 * 2^6 + 21) / 6! = 302/720` (Eulerian number `A(6,2) = 302`). -/
theorem fI_three_seven : fI 3 7 = 151 / 360 := by
  unfold fI
  simp [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  norm_num

theorem fI_three_seven_ne : fI 3 7 ≠ 0 := by
  rw [fI_three_seven]
  norm_num

example := summation_formula (a := 1) one_pos (s := 2) (by norm_num)

example := summation_formula_im (a := 1 / 2) (by norm_num) (s := 1) le_rfl

example : Summable (fun l : ℤ => 1 / zpole 0 l ^ 2) := summable_zpole 0 1 le_rfl

example : (Numerator.EPoly 3 7).eval (-1) = 0 := EPoly_eval_neg_one (by norm_num) (by norm_num)

example : (Ppoly 3 7).eval 0 = 0 := Ppoly_eval_zero (by norm_num) (by norm_num)

example : (Ppoly 2 4).coeff 0 = 0 := Ppoly_coeff_zero (by norm_num) (by norm_num)

example : (Qpoly 3 7).natDegree ≤ 5 := Qpoly_natDegree_le 3 7

example := pole_sum (k := 3) (n := 7) (by norm_num) (by norm_num) (a := 1) one_pos

example := pole_sum_normalized (k := 3) (n := 7) (by norm_num) (by norm_num) (a := 1) one_pos
  fI_three_seven_ne

example : Cpole 3 7 0 = 1 := Cpole_zero (by norm_num) fI_three_seven_ne

example := exp_neg_z0_div (k := 3) (n := 7) (j := 1) le_rfl (by norm_num)

example := exp_neg_z0 (k := 3) (n := 7) (j := 2) (by norm_num) (by norm_num)

example := nearest_direction (k := 3) (n := 7) (j := 1) le_rfl (by norm_num)

example := nearest_direction_J (k := 3) (n := 7) (j := 3) (by norm_num) (by norm_num)

/-- The last node `j = D - 1 = 3` of `(k, n) = (3, 7)` (`⌈7/3⌉ = 3`, `D = 4`). -/
example := nearest_direction_node (k := 3) (n := 7) (j := 3) (by norm_num) (by norm_num)
  (by rw [Degree.ceil_seven_three])

example := pole_sum_neg (k := 3) (n := 7) (by norm_num) (by norm_num) (a := -1) (by norm_num)

example := pole_sum_zero (k := 3) (n := 7) (by norm_num) (by norm_num)

example := pole_sum_real (k := 2) (n := 5) (by norm_num) (by norm_num) (-2)

example := pole_sum_normalized_real (k := 3) (n := 7) (by norm_num) (by norm_num) 0
  fI_three_seven_ne

end Hypersimplex.PoleSum

#print axioms Hypersimplex.PoleSum.summable_zpole
#print axioms Hypersimplex.PoleSum.summation_formula
#print axioms Hypersimplex.PoleSum.summation_formula_im
#print axioms Hypersimplex.PoleSum.EPoly_eval_neg_one
#print axioms Hypersimplex.PoleSum.Ppoly_eval_zero
#print axioms Hypersimplex.PoleSum.Ppoly_coeff_zero
#print axioms Hypersimplex.PoleSum.Qpoly_natDegree_le
#print axioms Hypersimplex.PoleSum.Qpoly_eval_text
#print axioms Hypersimplex.PoleSum.pole_sum
#print axioms Hypersimplex.PoleSum.pole_sum_normalized
#print axioms Hypersimplex.PoleSum.fI_eq_coeff
#print axioms Hypersimplex.PoleSum.Cpole_zero
#print axioms Hypersimplex.PoleSum.exp_neg_z0_div
#print axioms Hypersimplex.PoleSum.exp_neg_z0
#print axioms Hypersimplex.PoleSum.nearest_direction
#print axioms Hypersimplex.PoleSum.nearest_direction_node
#print axioms Hypersimplex.PoleSum.exp_J_div
#print axioms Hypersimplex.PoleSum.nearest_direction_J
#print axioms Hypersimplex.PoleSum.reversed_eval
#print axioms Hypersimplex.PoleSum.pole_sum_neg
#print axioms Hypersimplex.PoleSum.continuous_poleSeries
#print axioms Hypersimplex.PoleSum.pole_sum_zero
#print axioms Hypersimplex.PoleSum.pole_sum_real
#print axioms Hypersimplex.PoleSum.pole_sum_normalized_real
