import Mathlib

/-!
# The rational contour identity: the residue formula for the kernel

This file formalizes the rational-kernel step of chapter 1 of `PROOF-6.md`,
lines 148 to 168.

Setting: naturals `n`, `k` with `1 ≤ k ≤ n - 1` (so `n ≥ 2`). The slopes are
`b_i = (i - k)/n` for `i = 0, …, n` (`slope`), so `b_k = 0`. The kernel is
`K(s) = ∏_{i=0}^n (1 + b_i s)⁻¹` (`kernel`). For `i ≠ k` the factor `1 + b_i s` vanishes at the
pole `s_i = n/(k - i)` (`pole`; the pole indices are `poleIdx n k = {0, …, n} \ {k}`). The residue
of `K` at `s_i` is `res_i = -n (-1)^i (k-i)^(n-1) / (i! (n-i)!)` (`res`), the same formula for
`i < k` and for `i > k`. The pole gap is `-n/(n-k) < σ < n/k`.

What is proved, in plain words.

1. Partial fractions (`partial_fractions`). For `p ≤ n - 1` and `s` not a pole,
   `K(s) s^p = ∑_{i ≠ k} s_i^p res_i / (s - s_i)`. The number `res_i` really is the residue:
   `(s - s_i) K(s) → res_i` as `s → s_i` (`tendsto_residue`). Its value comes from
   `∏_{j ≠ i, 0 ≤ j ≤ n} (j - i) = (-1)^i i! (n-i)!` (`prod_erase_sub`, `residue_eq`). For
   `p ≤ n - 2` the coefficients `s_i^p res_i` sum to zero (`sum_pole_pow_mul_res`). The route is
   Mathlib's Lagrange interpolation (`eval_div_prod_eq_sum`, `pf_factor`).
2. One simple fraction (`integral_simple_fraction`). For real `σ ≠ s` and every real `R`,
   `∫_{-R}^{R} dy / (σ + iy - s) = 2 arctan (R / (σ - s))`. As `R → ∞` this tends to `-π` when
   the pole is to the right of the line, `σ < s` (`tendsto_simple_fraction_right`), and to `π`
   when it is to the left, `s < σ` (`tendsto_simple_fraction_left`). This is a `dy` integral;
   the `dz` integral, `dz = i dy`, is `i` times it, which is the text's `-π i sign(s - σ)`.
3. The residue formula (`residue_formula`). For `σ` in the gap and `0 ≤ p ≤ n - 2`, the function
   `y ↦ K(σ + iy) ((σ + iy)/n)^p` is Lebesgue integrable on `ℝ`, and its integral is
   `2π n ∑_{i<k} (-1)^i (k-i)^(n-1-p) / (i! (n-i)!)`. At `p = 0` this is `2π f_I(k)` with
   `f_I(k) = ∑_{i<k} (-1)^i C(n,i) (k-i)^(n-1) / (n-1)!` (`integral_kernel`, `density`). The value
   does not depend on `σ` in the gap (`integral_indep_sigma`). `integrable_kernel_mul_pow` gives
   the integrability of `K(σ + iy) (σ + iy)^p` itself.
   Route: no residue theorem and no contour is used. By (1) and the vanishing sum of the
   coefficients, the integrand equals `∑_{i ≠ k} c_i (1/(σ - s_i + iy) - 1/(1 + iy))`
   (`integrand_eq`). Each bracket (`hfun`) is bounded by a constant times `(1 + y²)⁻¹`, so it is
   integrable (`integrable_hfun`). Its integral is the limit of its symmetric integrals,
   `2 arctan (R/(σ - s_i)) - 2 arctan R`, which is `0` for a pole on the left (`i > k`) and `-2π`
   for a pole on the right (`i < k`) (`integral_hfun_of_pos`, `integral_hfun_of_neg`). Which side
   each pole is on follows from the positivity of every factor `1 + b_i σ` on the gap
   (`one_add_slope_mul_pos`, `sub_pole_neg`, `sub_pole_pos`).
4. The contour identity (`contour_identity`). For any complex coefficients `T_0, …, T_(n-2)`, with
   `T(w) = ∑_{p ≤ n-2} T_p w^p`, and every complex `z`,
   `∫ K(σ + iy) T(z (σ + iy)/n) dy = 2π n ∑_p T_p z^p ∑_{i<k} (-1)^i (k-i)^(n-1-p) / (i! (n-i)!)`,
   by linearity from (3). On the gap, `K(σ)` is a positive real number (`kernel_pos`), and
   `A_s = ∑_i ξ_i²` with `ξ_i = b_i / (1 + b_i σ)` (`tilted`) is positive (`sum_tilted_sq_pos`).

Not in this file: the identification of the right side of (4) with `2π f_I(k) C_pole(z)`. That
needs the coefficient formula for `P` (line 126) and `T_p = (d_P - p)! [X^(d_P - p)] F / d_P!`
(line 151), and the pole sum of lines 128 to 139; none of them is asked here.
-/

namespace Hypersimplex.ContourIdentity

open Polynomial Finset Complex MeasureTheory Filter Topology
open scoped Real

set_option autoImplicit false

/-! ## Partial fractions over `ℂ`, from Lagrange interpolation -/

/-- Partial fractions in nodal form. -/
theorem eval_div_prod_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    (hvs : Set.InjOn v s) (f : ℂ[X]) (hf : f.degree < s.card) (x : ℂ)
    (hx : ∀ i ∈ s, x ≠ v i) :
    f.eval x / ∏ i ∈ s, (x - v i) =
      ∑ i ∈ s, f.eval (v i) * Lagrange.nodalWeight s v i / (x - v i) := by
  have h1 := Lagrange.eval_interpolate_not_at_node (fun i => f.eval (v i)) hx
  rw [← Lagrange.eq_interpolate hvs hf, Lagrange.eval_nodal] at h1
  have hne : ∏ i ∈ s, (x - v i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hx i hi)
  rw [h1, mul_div_cancel_left₀ _ hne]
  refine sum_congr rfl fun i hi => ?_
  rw [div_eq_mul_inv]; ring

/-- The weighted values of a polynomial of degree at most `card - 2` sum to zero. -/
theorem sum_eval_mul_nodalWeight_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℂ) (hvs : Set.InjOn v s) (f : ℂ[X]) (hf : f.natDegree + 1 < s.card) :
    ∑ i ∈ s, f.eval (v i) * Lagrange.nodalWeight s v i = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ℂ, ∀ i ∈ s, x ≠ v i := by
    obtain ⟨x, hx⟩ := ((s.image v : Set ℂ)).toFinite.infinite_compl.nonempty
    refine ⟨x, fun i hi h => hx ?_⟩
    rw [h]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi)
  have hdf : f.degree < s.card :=
    (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : f.natDegree < s.card))
  have hdXf : ((X : ℂ[X]) * f).degree < (s.card : WithBot ℕ) := by
    refine (Polynomial.degree_le_natDegree).trans_lt ?_
    have : ((X : ℂ[X]) * f).natDegree ≤ 1 + f.natDegree :=
      (natDegree_mul_le).trans (by gcongr; exact natDegree_X_le)
    exact_mod_cast (by omega : ((X : ℂ[X]) * f).natDegree < s.card)
  have h1 := eval_div_prod_eq_sum s v hvs f hdf x hx
  have h2 := eval_div_prod_eq_sum s v hvs ((X : ℂ[X]) * f) hdXf x hx
  set w := Lagrange.nodalWeight s v
  set N := ∏ i ∈ s, (x - v i)
  calc ∑ i ∈ s, f.eval (v i) * w i
      = ∑ i ∈ s, (x * (f.eval (v i) * w i / (x - v i)) - ((X : ℂ[X]) * f).eval (v i) * w i / (x - v i)) := by
        refine sum_congr rfl fun i hi => ?_
        have : x - v i ≠ 0 := sub_ne_zero.mpr (hx i hi)
        simp only [eval_mul, eval_X]; field_simp
    _ = x * (f.eval x / N) - ((X : ℂ[X]) * f).eval x / N := by rw [sum_sub_distrib, ← mul_sum, h1, h2]
    _ = 0 := by simp only [eval_mul, eval_X]; ring

/-- Partial fractions in factor form: for nonzero `b i` with distinct `v i = -(b i)⁻¹`. -/
theorem pf_factor {ι : Type*} [DecidableEq ι] (S : Finset ι) (b : ι → ℂ)
    (hb : ∀ i ∈ S, b i ≠ 0) (hinj : Set.InjOn (fun i => -(b i)⁻¹) S) (f : ℂ[X])
    (hf : f.degree < S.card) (x : ℂ) (hx : ∀ i ∈ S, x ≠ -(b i)⁻¹) :
    f.eval x * (∏ i ∈ S, (1 + b i * x))⁻¹ =
      ∑ i ∈ S, f.eval (-(b i)⁻¹) * (b i * ∏ j ∈ S.erase i, (1 + b j * (-(b i)⁻¹)))⁻¹ /
        (x - (-(b i)⁻¹)) := by
  set v : ι → ℂ := fun i => -(b i)⁻¹ with hv
  have hfac : ∀ i ∈ S, ∀ y : ℂ, 1 + b i * y = b i * (y - v i) := by
    intro i hi y; simp only [hv]; field_simp [hb i hi]; ring
  have hprod : ∏ i ∈ S, (1 + b i * x) = (∏ i ∈ S, b i) * ∏ i ∈ S, (x - v i) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i hi => hfac i hi x
  have hbS : ∏ i ∈ S, b i ≠ 0 := prod_ne_zero_iff.mpr hb
  have key := eval_div_prod_eq_sum S v hinj f hf x hx
  rw [hprod, mul_inv, ← mul_assoc, mul_comm (f.eval x), mul_assoc, ← div_eq_mul_inv, key,
    mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hw : (b i * ∏ j ∈ S.erase i, (1 + b j * v i))⁻¹ =
      (∏ i ∈ S, b i)⁻¹ * Lagrange.nodalWeight S v i := by
    rw [Lagrange.nodalWeight, prod_inv_distrib, ← mul_inv, ← mul_prod_erase S b hi, mul_assoc,
      ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    rw [hfac j (mem_of_mem_erase hj)]
  simp only [hv] at hw ⊢
  rw [hw]; ring

/-! ## The kernel, its poles and residues -/

/-- The slopes `b_i = (i - k)/n`. -/
noncomputable def slope (n k i : ℕ) : ℝ := ((i : ℝ) - k) / n

/-- The rational kernel `K(s) = ∏_{i=0}^n (1 + b_i s)⁻¹`. -/
noncomputable def kernel (n k : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ range (n + 1), (1 + (slope n k i : ℂ) * s)⁻¹

/-- The pole `s_i = n/(k - i)` of the factor with index `i ≠ k`. -/
noncomputable def pole (n k i : ℕ) : ℝ := (n : ℝ) / ((k : ℝ) - i)

/-- The residue of `K` at `s_i`: `-n (-1)^i (k-i)^(n-1) / (i! (n-i)!)`. -/
noncomputable def res (n k i : ℕ) : ℝ :=
  -(n : ℝ) * (-1) ^ i * ((k : ℝ) - i) ^ (n - 1) / ((i.factorial : ℝ) * ((n - i).factorial : ℝ))

/-- The pole indices `{0, …, n} \ {k}`. -/
def poleIdx (n k : ℕ) : Finset ℕ := (range (n + 1)).erase k

theorem slope_self (n k : ℕ) : slope n k k = 0 := by simp [slope]

theorem slope_ne_zero {n k i : ℕ} (hn : 0 < n) (hik : i ≠ k) : slope n k i ≠ 0 := by
  have : (i : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
  unfold slope; positivity

theorem neg_inv_slope {n k i : ℕ} (hn : 0 < n) (hik : i ≠ k) :
    -(slope n k i)⁻¹ = pole n k i := by
  have h1 : (i : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
  have h2 : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold slope pole; field_simp; ring

theorem one_add_slope_mul_pole {n k i : ℕ} (hn : 0 < n) (hik : i ≠ k) (j : ℕ) :
    1 + slope n k j * pole n k i = ((j : ℝ) - i) / ((k : ℝ) - i) := by
  have h2 : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold slope pole; field_simp; ring

theorem pole_injOn {n k : ℕ} (hn : 0 < n) : Set.InjOn (pole n k) (poleIdx n k) := by
  intro i hi j hj hij
  simp only [poleIdx, coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hi hj
  have h2 : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hi.2))
  have h3 : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hj.2))
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold pole at hij
  rw [div_eq_div_iff h2 h3] at hij
  have : (i : ℝ) = j := by
    have := mul_left_cancel₀ hn' (by linarith : (n : ℝ) * ((k : ℝ) - j) = n * ((k : ℝ) - i))
    linarith
  exact_mod_cast this

theorem card_poleIdx {n k : ℕ} (hkn : k ≤ n) : (poleIdx n k).card = n := by
  rw [poleIdx, card_erase_of_mem (mem_range.mpr (by omega)), card_range]; rfl

/-- `∏_{j ≠ i, 0 ≤ j ≤ n} (j - i) = (-1)^i i! (n-i)!`. -/
theorem prod_erase_sub (i : ℕ) : ∀ n, i ≤ n →
    ∏ j ∈ (range (n + 1)).erase i, ((j : ℝ) - i) =
      (-1) ^ i * (i.factorial : ℝ) * ((n - i).factorial : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    have : ∏ j ∈ range i, ((j : ℝ) - i) = ∏ j ∈ range i, ((-1 : ℝ) * ((j : ℝ) + 1)) := by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have h : i - 1 - j + (j + 1) = i := by omega
      have h' := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at h'
      linarith
    rw [this, prod_mul_distrib, prod_const, card_range]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  | succ n hn ih =>
    rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
      show n + 1 - i = (n - i) + 1 by omega, Nat.factorial_succ]
    push_cast [Nat.cast_sub hn]
    ring

/-- The residue computation: `(b_i ∏_{j ≠ i} (1 + b_j s_i))⁻¹ = res i`. -/
theorem residue_eq {n k i : ℕ} (hn : 0 < n) (hi : i ≤ n) (hik : i ≠ k) :
    (slope n k i * ∏ j ∈ (range (n + 1)).erase i, (1 + slope n k j * pole n k i))⁻¹ =
      res n k i := by
  rw [prod_congr rfl fun j _ => one_add_slope_mul_pole hn hik j, prod_div_distrib, prod_const,
    card_erase_of_mem (mem_range.mpr (by omega)), card_range, Nat.add_sub_cancel,
    prod_erase_sub i n hi]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
  have hn' : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((m + 1 - i).factorial : ℝ) ≠ 0 := by positivity
  have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hpm : ((-1 : ℝ) ^ i) ≠ 0 := by positivity
  unfold slope res
  simp only [Nat.add_sub_cancel]
  rw [pow_succ, show (i : ℝ) - k = -((k : ℝ) - i) by ring]
  generalize (k : ℝ) - i = a at h2 ⊢
  generalize ((m + 1 : ℕ) : ℝ) = N at hn' ⊢
  generalize (-1 : ℝ) ^ i = e at hsq hpm ⊢
  apply inv_eq_of_mul_eq_one_right
  field_simp
  linear_combination hsq

theorem kernel_eq (n k : ℕ) (s : ℂ) :
    kernel n k s = (∏ i ∈ poleIdx n k, (1 + (slope n k i : ℂ) * s))⁻¹ := by
  have h1 : (1 + (slope n k k : ℂ) * s) = 1 := by simp [slope_self]
  rw [kernel, poleIdx, prod_erase (range (n + 1)) (f := fun i => 1 + (slope n k i : ℂ) * s) h1,
    prod_inv_distrib]

theorem mem_poleIdx {n k i : ℕ} : i ∈ poleIdx n k ↔ i ≤ n ∧ i ≠ k := by
  simp only [poleIdx, mem_erase, mem_range]; omega

/-- The complex residue factor, written as the real `res`. -/
theorem residue_eq_complex {n k i : ℕ} (hn : 0 < n) (hi : i ∈ poleIdx n k) :
    ((slope n k i : ℂ) * ∏ j ∈ (poleIdx n k).erase i, (1 + (slope n k j : ℂ) * (pole n k i : ℂ)))⁻¹
      = (res n k i : ℂ) := by
  rw [mem_poleIdx] at hi
  have hR := residue_eq hn hi.1 hi.2
  have hk1 : (1 + (slope n k k : ℂ) * (pole n k i : ℂ)) = 1 := by simp [slope_self]
  rw [poleIdx, erase_right_comm,
    prod_erase _ (f := fun j => 1 + (slope n k j : ℂ) * (pole n k i : ℂ)) hk1, ← hR]
  push_cast; rfl

/-- **(1) Partial fractions.** For `p < n` and `s` not a pole,
`K(s) s^p = ∑_{i ≠ k} s_i^p · res_i / (s - s_i)`. -/
theorem partial_fractions {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (p : ℕ) (hp : p < n) (s : ℂ)
    (hs : ∀ i ∈ poleIdx n k, s ≠ pole n k i) :
    kernel n k s * s ^ p =
      ∑ i ∈ poleIdx n k, (pole n k i : ℂ) ^ p * res n k i / (s - pole n k i) := by
  have hb : ∀ i ∈ poleIdx n k, (slope n k i : ℂ) ≠ 0 := fun i hi =>
    by exact_mod_cast slope_ne_zero hn (ne_of_mem_erase hi)
  have hv : ∀ i ∈ poleIdx n k, -((slope n k i : ℂ))⁻¹ = (pole n k i : ℂ) := fun i hi => by
    rw [← neg_inv_slope hn (ne_of_mem_erase hi)]; push_cast; rfl
  have hinj : Set.InjOn (fun i => -((slope n k i : ℂ))⁻¹) (poleIdx n k) := by
    intro i hi j hj hij
    have hij' : -((slope n k i : ℂ))⁻¹ = -((slope n k j : ℂ))⁻¹ := hij
    rw [hv i hi, hv j hj] at hij'
    exact pole_injOn hn hi hj (by exact_mod_cast hij')
  have hf : ((X : ℂ[X]) ^ p).degree < ((poleIdx n k).card : WithBot ℕ) := by
    rw [degree_X_pow, card_poleIdx hkn]; exact_mod_cast hp
  have key := pf_factor (poleIdx n k) (fun i => (slope n k i : ℂ)) hb hinj (X ^ p) hf s
    (fun i hi => by show s ≠ -((slope n k i : ℂ))⁻¹; rw [hv i hi]; exact hs i hi)
  rw [eval_pow, eval_X] at key
  rw [kernel_eq n k s, mul_comm, key]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_pow, eval_X, hv i hi, residue_eq_complex hn hi]

/-- `res i` is the residue of `K` at its simple pole `s_i`: `(s - s_i) K(s) → res i`. -/
theorem tendsto_residue {n k i : ℕ} (hn : 0 < n) (hi : i ∈ poleIdx n k) :
    Tendsto (fun s : ℂ => (s - pole n k i) * kernel n k s) (𝓝[≠] (pole n k i : ℂ))
      (𝓝 (res n k i : ℂ)) := by
  have hik : i ≠ k := (mem_poleIdx.mp hi).2
  have hin : i < n + 1 := Nat.lt_succ_of_le (mem_poleIdx.mp hi).1
  set v : ℂ := (pole n k i : ℂ) with hvdef
  have hbi : (slope n k i : ℂ) ≠ 0 := by exact_mod_cast slope_ne_zero hn hik
  have hv : -((slope n k i : ℂ))⁻¹ = v := by
    rw [hvdef, ← neg_inv_slope hn hik]; push_cast; rfl
  have hfac : ∀ j, (1 + (slope n k j : ℂ) * v) = ((1 + slope n k j * pole n k i : ℝ) : ℂ) := by
    intro j; push_cast; rfl
  have hne : ∀ j ∈ (range (n + 1)).erase i, (1 + (slope n k j : ℂ) * v) ≠ 0 := by
    intro j hj
    rw [hfac, one_add_slope_mul_pole hn hik]
    have h2 : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik.symm)
    have hji : j ≠ i := (mem_erase.mp hj).1
    have h3 : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
    exact_mod_cast div_ne_zero h3 h2
  set g : ℂ → ℂ := fun s =>
    (slope n k i : ℂ)⁻¹ * ∏ j ∈ (range (n + 1)).erase i, (1 + (slope n k j : ℂ) * s)⁻¹
  have hg : Tendsto g (𝓝 v) (𝓝 (g v)) := by
    refine Tendsto.mul tendsto_const_nhds (tendsto_finsetProd _ fun j hj => ?_)
    refine Tendsto.inv₀ ?_ (hne j hj)
    exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto v)
  have hgv : g v = res n k i := by
    simp only [g]
    rw [← residue_eq hn (by omega) hik, prod_inv_distrib, ← mul_inv]
    push_cast; rfl
  have heq : ∀ᶠ s in 𝓝[≠] v, g s = (s - v) * kernel n k s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsv : s - v ≠ 0 := sub_ne_zero.mpr hs
    have hfi : 1 + (slope n k i : ℂ) * s = slope n k i * (s - v) := by
      rw [← hv]; field_simp; ring
    simp only [g]
    rw [kernel, ← mul_prod_erase _ _ (mem_range.mpr hin), hfi, mul_inv]
    generalize (∏ j ∈ (range (n + 1)).erase i, (1 + (slope n k j : ℂ) * s)⁻¹) = P
    field_simp
  rw [← hgv]
  exact (hg.mono_left nhdsWithin_le_nhds).congr' heq

/-! ## (2) The integral of one simple fraction over a vertical line -/

/-- The antiderivative of `y ↦ 1/(w + i y)`. -/
noncomputable def antideriv (w : ℝ) (y : ℝ) : ℂ :=
  (Real.arctan (y / w) : ℂ) - I / 2 * (Real.log (w ^ 2 + y ^ 2) : ℂ)

theorem add_mul_I_ne_zero {w : ℝ} (hw : w ≠ 0) (y : ℝ) : (w : ℂ) + y * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hw this

theorem one_add_mul_I_ne_zero (y : ℝ) : (1 : ℂ) + y * I ≠ 0 := by
  simpa using add_mul_I_ne_zero (one_ne_zero (α := ℝ)) y

theorem hasDerivAt_antideriv {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    HasDerivAt (antideriv w) (1 / ((w : ℂ) + y * I)) y := by
  have hpos : 0 < w ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => Real.arctan (y / w)) (1 / (1 + (y / w) ^ 2) * (1 / w)) y :=
    ((hasDerivAt_id' y).div_const w).arctan
  have h2 : HasDerivAt (fun y : ℝ => Real.log (w ^ 2 + y ^ 2)) ((2 * y) / (w ^ 2 + y ^ 2)) y := by
    have := ((hasDerivAt_pow 2 y).const_add (w ^ 2)).log hpos.ne'
    convert this using 1; push_cast; ring
  have h := (h1.ofReal_comp).sub ((h2.ofReal_comp).const_mul (I / 2))
  have hne := add_mul_I_ne_zero hw y
  have e1 : 1 / (1 + (y / w) ^ 2) * (1 / w) = w / (w ^ 2 + y ^ 2) := by
    field_simp
  have hd : (w : ℂ) ^ 2 + (y : ℂ) ^ 2 = ((w : ℂ) + y * I) * ((w : ℂ) - y * I) := by
    linear_combination (y : ℂ) ^ 2 * I_sq
  have hd2 : (w : ℂ) - y * I ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; exact hpos.ne' (by exact_mod_cast hd)
  have hderiv : ((1 / (1 + (y / w) ^ 2) * (1 / w) : ℝ) : ℂ) -
      I / 2 * ((2 * y / (w ^ 2 + y ^ 2) : ℝ) : ℂ) = 1 / ((w : ℂ) + y * I) := by
    rw [e1]; push_cast
    rw [hd]; field_simp
  have h' : HasDerivAt (antideriv w) _ y := h
  exact h'.congr_deriv hderiv

theorem integral_inv_add_mul_I {w : ℝ} (hw : w ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, 1 / ((w : ℂ) + y * I) = ((2 * Real.arctan (R / w) : ℝ) : ℂ) := by
  have hcont : Continuous (fun y : ℝ => 1 / ((w : ℂ) + y * I)) :=
    continuous_const.div (by fun_prop) (fun y => add_mul_I_ne_zero hw y)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_antideriv hw y)
    (hcont.intervalIntegrable _ _)]
  simp only [antideriv, neg_div, Real.arctan_neg, neg_sq]
  push_cast; ring

/-- **(2)** The symmetric integral of one simple fraction over `[-R, R]`. -/
theorem integral_simple_fraction (σ s R : ℝ) (h : σ ≠ s) :
    ∫ y in (-R)..R, 1 / ((σ : ℂ) + y * I - s) = ((2 * Real.arctan (R / (σ - s)) : ℝ) : ℂ) := by
  have : ∀ y : ℝ, (σ : ℂ) + y * I - s = ((σ - s : ℝ) : ℂ) + y * I := fun y => by push_cast; ring
  simp_rw [this]
  exact integral_inv_add_mul_I (sub_ne_zero.mpr h) R

/-- **(2)**, pole to the right of the line (`σ < s`): the limit is `-π`. -/
theorem tendsto_simple_fraction_right (σ s : ℝ) (h : σ < s) :
    Tendsto (fun R : ℝ => ∫ y in (-R)..R, 1 / ((σ : ℂ) + y * I - s)) atTop (𝓝 (-(π : ℂ))) := by
  simp_rw [integral_simple_fraction σ s _ h.ne]
  have hw : σ - s < 0 := by linarith
  have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const_of_neg hw)).const_mul 2
  rw [show -(π : ℂ) = ((2 * (-(π / 2)) : ℝ) : ℂ) by push_cast; ring]
  exact this.ofReal

/-- **(2)**, pole to the left of the line (`s < σ`): the limit is `π`. -/
theorem tendsto_simple_fraction_left (σ s : ℝ) (h : s < σ) :
    Tendsto (fun R : ℝ => ∫ y in (-R)..R, 1 / ((σ : ℂ) + y * I - s)) atTop (𝓝 (π : ℂ)) := by
  simp_rw [integral_simple_fraction σ s _ h.ne']
  have hw : 0 < σ - s := by linarith
  have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const hw)).const_mul 2
  rw [show (π : ℂ) = ((2 * (π / 2)) : ℝ) by push_cast; ring]
  exact this.ofReal

/-- The integrable combination `1/(w + iy) - 1/(1 + iy)`. -/
noncomputable def hfun (w : ℝ) (y : ℝ) : ℂ := 1 / ((w : ℂ) + y * I) - 1 / (1 + y * I)

theorem continuous_inv_add_mul_I {w : ℝ} (hw : w ≠ 0) :
    Continuous (fun y : ℝ => 1 / ((w : ℂ) + y * I)) :=
  continuous_const.div (by fun_prop) (fun y => add_mul_I_ne_zero hw y)

theorem continuous_inv_one_add_mul_I : Continuous (fun y : ℝ => 1 / ((1 : ℂ) + y * I)) :=
  continuous_const.div (by fun_prop) (fun y => one_add_mul_I_ne_zero y)

theorem continuous_hfun {w : ℝ} (hw : w ≠ 0) : Continuous (hfun w) :=
  (continuous_inv_add_mul_I hw).sub continuous_inv_one_add_mul_I

theorem norm_hfun_le {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    ‖hfun w y‖ ≤ (|1 - w| / min |w| 1) * (1 + y ^ 2)⁻¹ := by
  have h1 := add_mul_I_ne_zero hw y
  have h2 := one_add_mul_I_ne_zero y
  have heq : hfun w y = ((1 - w : ℝ) : ℂ) / (((w : ℂ) + y * I) * (1 + y * I)) := by
    unfold hfun; field_simp; push_cast; ring
  have hn1 : ‖(1 : ℂ) + y * I‖ = √(1 + y ^ 2) := by simpa using norm_add_mul_I 1 y
  rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_add_mul_I, hn1]
  set m := min |w| 1
  have hm : 0 < m := lt_min (abs_pos.mpr hw) one_pos
  have hm1 : m ≤ |w| := min_le_left _ _
  have hm2 : m ≤ 1 := min_le_right _ _
  have hy : 0 < 1 + y ^ 2 := by positivity
  have key : m * (1 + y ^ 2) ≤ √(w ^ 2 + y ^ 2) * √(1 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ m * (1 + y ^ 2))]
    apply Real.sqrt_le_sqrt
    have hw2 : m ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ hm.le hm1 2
    have hm3 : m ^ 2 ≤ 1 := by nlinarith
    have h : m ^ 2 * (1 + y ^ 2) ≤ w ^ 2 + y ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hm3 (sq_nonneg y)]
    calc (m * (1 + y ^ 2)) ^ 2 = m ^ 2 * (1 + y ^ 2) * (1 + y ^ 2) := by ring
      _ ≤ (w ^ 2 + y ^ 2) * (1 + y ^ 2) := mul_le_mul_of_nonneg_right h hy.le
  calc |1 - w| / (√(w ^ 2 + y ^ 2) * √(1 + y ^ 2)) ≤ |1 - w| / (m * (1 + y ^ 2)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) key
    _ = (|1 - w| / m) * (1 + y ^ 2)⁻¹ := by field_simp

theorem integrable_hfun {w : ℝ} (hw : w ≠ 0) : Integrable (hfun w) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (|1 - w| / min |w| 1))
    (continuous_hfun hw).aestronglyMeasurable (Filter.Eventually.of_forall (norm_hfun_le hw))

theorem intervalIntegral_hfun {w : ℝ} (hw : w ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, hfun w y = ((2 * Real.arctan (R / w) - 2 * Real.arctan R : ℝ) : ℂ) := by
  unfold hfun
  rw [intervalIntegral.integral_sub ((continuous_inv_add_mul_I hw).intervalIntegrable _ _)
    (continuous_inv_one_add_mul_I.intervalIntegrable _ _), integral_inv_add_mul_I hw]
  have := integral_inv_add_mul_I (w := 1) one_ne_zero R
  simp only [ofReal_one, div_one] at this
  rw [this]; push_cast; ring

theorem tendsto_intervalIntegral_hfun {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun R : ℝ => ∫ y in (-R)..R, hfun w y) atTop (𝓝 (∫ y, hfun w y)) :=
  intervalIntegral_tendsto_integral (integrable_hfun hw) tendsto_neg_atTop_atBot tendsto_id

theorem integral_hfun_of_pos {w : ℝ} (hw : 0 < w) : ∫ y, hfun w y = 0 := by
  have h1 := tendsto_intervalIntegral_hfun hw.ne'
  simp_rw [intervalIntegral_hfun hw.ne'] at h1
  have ha := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const hw)).const_mul 2
  have hb := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
  have h2 := (ha.sub hb).ofReal
  have := tendsto_nhds_unique h1 h2
  rw [this]; push_cast; ring

theorem integral_hfun_of_neg {w : ℝ} (hw : w < 0) : ∫ y, hfun w y = -(2 * π : ℂ) := by
  have h1 := tendsto_intervalIntegral_hfun hw.ne
  simp_rw [intervalIntegral_hfun hw.ne] at h1
  have ha := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const_of_neg hw)).const_mul 2
  have hb := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
  have h2 := (ha.sub hb).ofReal
  have := tendsto_nhds_unique h1 h2
  rw [this]; push_cast; ring


/-! ## Helper facts on the slopes, collected -/

theorem slope_cast_ne_zero {n k i : ℕ} (hn : 0 < n) (hi : i ∈ poleIdx n k) :
    (slope n k i : ℂ) ≠ 0 := by
  exact_mod_cast slope_ne_zero hn (ne_of_mem_erase hi)

theorem neg_inv_slope_cast {n k i : ℕ} (hn : 0 < n) (hi : i ∈ poleIdx n k) :
    -((slope n k i : ℂ))⁻¹ = (pole n k i : ℂ) := by
  rw [← neg_inv_slope hn (ne_of_mem_erase hi)]; push_cast; rfl

theorem injOn_neg_inv_slope {n k : ℕ} (hn : 0 < n) :
    Set.InjOn (fun i => -((slope n k i : ℂ))⁻¹) (poleIdx n k) := by
  intro i hi j hj hij
  have hij' : -((slope n k i : ℂ))⁻¹ = -((slope n k j : ℂ))⁻¹ := hij
  rw [neg_inv_slope_cast hn hi, neg_inv_slope_cast hn hj] at hij'
  exact pole_injOn hn hi hj (by exact_mod_cast hij')

theorem factor_weight_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (b : ι → ℂ)
    (hb : ∀ i ∈ S, b i ≠ 0) {i : ι} (hi : i ∈ S) :
    (b i * ∏ j ∈ S.erase i, (1 + b j * (-(b i)⁻¹)))⁻¹ =
      (∏ j ∈ S, b j)⁻¹ * Lagrange.nodalWeight S (fun j => -(b j)⁻¹) i := by
  have hfac : ∀ j ∈ S, 1 + b j * (-(b i)⁻¹) = b j * (-(b i)⁻¹ - -(b j)⁻¹) := by
    intro j hj; field_simp [hb j hj]; ring
  rw [Lagrange.nodalWeight, prod_inv_distrib, ← mul_inv, ← mul_prod_erase S b hi, mul_assoc,
    ← prod_mul_distrib]
  congr 2
  exact prod_congr rfl fun j hj => hfac j (mem_of_mem_erase hj)

/-- In factor form: the residue-weighted values of a polynomial of degree `≤ card - 2` sum to
zero. -/
theorem sum_factor_eq_zero {ι : Type*} [DecidableEq ι] (S : Finset ι) (b : ι → ℂ)
    (hb : ∀ i ∈ S, b i ≠ 0) (hinj : Set.InjOn (fun i => -(b i)⁻¹) S) (f : ℂ[X])
    (hf : f.natDegree + 1 < S.card) :
    ∑ i ∈ S, f.eval (-(b i)⁻¹) * (b i * ∏ j ∈ S.erase i, (1 + b j * (-(b i)⁻¹)))⁻¹ = 0 := by
  have h0 : ∑ i ∈ S, f.eval (-(b i)⁻¹) * Lagrange.nodalWeight S (fun j => -(b j)⁻¹) i = 0 :=
    sum_eval_mul_nodalWeight_eq_zero S (fun j => -(b j)⁻¹) hinj f hf
  calc ∑ i ∈ S, f.eval (-(b i)⁻¹) * (b i * ∏ j ∈ S.erase i, (1 + b j * (-(b i)⁻¹)))⁻¹
      = (∏ j ∈ S, b j)⁻¹ *
          ∑ i ∈ S, f.eval (-(b i)⁻¹) * Lagrange.nodalWeight S (fun j => -(b j)⁻¹) i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [factor_weight_eq S b hb hi]; ring
    _ = 0 := by rw [h0, mul_zero]

/-- `∑_{i ≠ k} s_i^p res_i = 0` for `p ≤ n - 2`: the residues of `K(s) s^p` sum to zero. -/
theorem sum_pole_pow_mul_res {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (p : ℕ) (hp : p + 1 < n) :
    ∑ i ∈ poleIdx n k, (pole n k i) ^ p * res n k i = 0 := by
  have h := sum_factor_eq_zero (poleIdx n k) (fun i => (slope n k i : ℂ))
    (fun i hi => slope_cast_ne_zero hn hi) (injOn_neg_inv_slope hn) (X ^ p)
    (by rw [natDegree_X_pow, card_poleIdx hkn]; exact hp)
  have h' : ∑ i ∈ poleIdx n k, ((pole n k i : ℂ) ^ p * (res n k i : ℂ)) = 0 := by
    rw [← h]; refine sum_congr rfl fun i hi => ?_
    show _ = eval (-((slope n k i : ℂ))⁻¹) (X ^ p) * ((slope n k i : ℂ) *
      ∏ j ∈ (poleIdx n k).erase i, (1 + (slope n k j : ℂ) * -((slope n k i : ℂ))⁻¹))⁻¹
    rw [neg_inv_slope_cast hn hi, eval_pow, eval_X, residue_eq_complex hn hi]
  exact_mod_cast h'

/-! ## The pole gap -/

/-- In the gap `-n/(n-k) < σ < n/k` every factor `1 + b_i σ` is positive. -/
theorem one_add_slope_mul_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {i : ℕ} (hi : i ≤ n) :
    0 < 1 + slope n k i * σ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < n - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hA : 0 < (n : ℝ) - σ * k := by
    rw [lt_div_iff₀ hk'] at hσr; linarith
  have hB : 0 < (n : ℝ) + σ * (n - k) := by
    rw [div_lt_iff₀ hnk] at hσl; linarith
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  have key : (n : ℝ) * (n + (i - k) * σ) = (n - i) * (n - σ * k) + i * (n + σ * (n - k)) := by
    ring
  have hpos : 0 < (n : ℝ) + (i - k) * σ := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp only [Nat.cast_zero] at key ⊢; linarith
    · have : (0 : ℝ) < i := by exact_mod_cast h0
      have h1 : 0 ≤ ((n : ℝ) - i) * (n - σ * k) := mul_nonneg (by linarith) hA.le
      have h2 : 0 < (i : ℝ) * (n + σ * (n - k)) := mul_pos this hB
      have h3 : 0 < (n : ℝ) * (n + (i - k) * σ) := by rw [key]; linarith
      by_contra hc
      push Not at hc
      nlinarith
  have : 1 + slope n k i * σ = ((n : ℝ) + (i - k) * σ) / n := by
    unfold slope; field_simp
  rw [this]; positivity

theorem sub_pole_eq {n k i : ℕ} (hn : 0 < n) (hik : i ≠ k) (σ : ℝ) :
    σ - pole n k i = (1 + slope n k i * σ) / slope n k i := by
  rw [← neg_inv_slope hn hik]
  have := slope_ne_zero (k := k) hn hik
  field_simp; ring

/-- Poles with `i < k` lie to the right of the line: `σ < s_i`. -/
theorem sub_pole_neg {n k : ℕ} (hk : 0 < k) (hkn : k < n) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {i : ℕ} (hik : i < k) :
    σ - pole n k i < 0 := by
  rw [sub_pole_eq (by omega) hik.ne]
  apply div_neg_of_pos_of_neg (one_add_slope_mul_pos hk hkn hσl hσr (by omega))
  unfold slope
  apply div_neg_of_neg_of_pos
  · have : (i : ℝ) < k := by exact_mod_cast hik
    linarith
  · exact_mod_cast (by omega : 0 < n)

/-- Poles with `i > k` lie to the left of the line: `s_i < σ`. -/
theorem sub_pole_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {i : ℕ} (hki : k < i) (hin : i ≤ n) :
    0 < σ - pole n k i := by
  rw [sub_pole_eq (by omega) hki.ne']
  apply div_pos (one_add_slope_mul_pos hk hkn hσl hσr hin)
  unfold slope
  apply div_pos
  · have : (k : ℝ) < i := by exact_mod_cast hki
    linarith
  · exact_mod_cast (by omega : 0 < n)

theorem sub_pole_ne_zero {n k : ℕ} (hk : 0 < k) (hkn : k < n) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {i : ℕ} (hi : i ∈ poleIdx n k) :
    σ - pole n k i ≠ 0 := by
  rcases mem_poleIdx.mp hi with ⟨hin, hik⟩
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact (sub_pole_neg hk hkn hσl hσr h).ne
  · exact (sub_pole_pos hk hkn hσl hσr h hin).ne'

/-! ## The residue formula -/

/-- The coefficient of the `i`-th simple fraction of `K(s) (s/n)^p`. -/
noncomputable def coef (n k p i : ℕ) : ℝ := (pole n k i / n) ^ p * res n k i

theorem sum_coef_eq_zero {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (p : ℕ) (hp : p + 1 < n) :
    ∑ i ∈ poleIdx n k, coef n k p i = 0 := by
  simp_rw [coef, div_pow, div_mul_eq_mul_div]
  rw [← sum_div, sum_pole_pow_mul_res hn hkn p hp, zero_div]

/-- On the line, the integrand is a combination of the integrable functions `hfun`. -/
theorem integrand_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {p : ℕ} (hp : p + 1 < n) (y : ℝ) :
    kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p =
      ∑ i ∈ poleIdx n k, (coef n k p i : ℂ) * hfun (σ - pole n k i) y := by
  have hn : 0 < n := by omega
  have hs : ∀ i ∈ poleIdx n k, (σ : ℂ) + y * I ≠ pole n k i := by
    intro i hi h
    have := congrArg Complex.re h
    simp at this
    exact sub_pole_ne_zero hk hkn hσl hσr hi (sub_eq_zero.mpr this)
  have hpf := partial_fractions hn hkn.le p (by omega) _ hs
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ i ∈ poleIdx n k, (coef n k p i : ℂ) = 0 := by
    exact_mod_cast sum_coef_eq_zero hn hkn.le p hp
  have hrhs : ∑ i ∈ poleIdx n k, (coef n k p i : ℂ) * hfun (σ - pole n k i) y =
      ∑ i ∈ poleIdx n k, (coef n k p i : ℂ) / ((σ : ℂ) + y * I - pole n k i) := by
    unfold hfun
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_one_div]; congr 1; push_cast; ring
  rw [hrhs, div_pow, ← mul_div_assoc, hpf, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h1 : (σ : ℂ) + y * I - pole n k i ≠ 0 := sub_ne_zero.mpr (hs i hi)
  simp only [coef]; push_cast
  rw [div_pow]; field_simp

/-- **(3) The residue formula.** For `0 ≤ p ≤ n - 2` and `σ` in the pole gap, the function
`y ↦ K(σ + iy) ((σ + iy)/n)^p` is integrable over `ℝ` and its integral is
`2π n ∑_{i<k} (-1)^i (k-i)^(n-1-p) / (i! (n-i)!)`. -/
theorem residue_formula {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {p : ℕ} (hp : p ≤ n - 2) :
    Integrable (fun y : ℝ => kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p) ∧
    ∫ y : ℝ, kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p =
      ((2 * π * n * ∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1 - p) /
        ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) : ℝ) : ℂ) := by
  have hk0 : 0 < k := hk
  have hkn' : k < n := by omega
  have hp' : p + 1 < n := by omega
  have hfeq : (fun y : ℝ => kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p) =
      fun y => ∑ i ∈ poleIdx n k, (coef n k p i : ℂ) * hfun (σ - pole n k i) y :=
    funext (integrand_eq hk0 hkn' hσl hσr hp')
  have hint : ∀ i ∈ poleIdx n k,
      Integrable (fun y => (coef n k p i : ℂ) * hfun (σ - pole n k i) y) :=
    fun i hi => (integrable_hfun (sub_pole_ne_zero hk0 hkn' hσl hσr hi)).const_mul _
  refine ⟨by rw [hfeq]; exact integrable_finsetSum _ hint, ?_⟩
  rw [hfeq, integral_finsetSum _ hint]
  simp_rw [integral_const_mul]
  have hval : ∀ i ∈ poleIdx n k, (coef n k p i : ℂ) * ∫ y, hfun (σ - pole n k i) y =
      if i < k then ((-(2 * π) * coef n k p i : ℝ) : ℂ) else 0 := by
    intro i hi
    rcases mem_poleIdx.mp hi with ⟨hin, hik⟩
    split_ifs with h
    · rw [integral_hfun_of_neg (sub_pole_neg hk0 hkn' hσl hσr h)]; push_cast; ring
    · rw [integral_hfun_of_pos (sub_pole_pos hk0 hkn' hσl hσr (by omega) hin), mul_zero]
  rw [sum_congr rfl hval, ← sum_filter]
  have hfilt : (poleIdx n k).filter (· < k) = range k := by
    ext i; simp only [poleIdx, mem_filter, mem_erase, mem_range]; omega
  rw [hfilt, ← ofReal_sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  unfold coef res pole
  have hki : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ i))
  have hpow : ((k : ℝ) - i) ^ (n - 1) = ((k : ℝ) - i) ^ (n - 1 - p) * ((k : ℝ) - i) ^ p := by
    rw [← pow_add]; congr 1; omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hq : (n : ℝ) / ((k : ℝ) - i) / n = ((k : ℝ) - i)⁻¹ := by field_simp
  have hkp : ((k : ℝ) - i) ^ p ≠ 0 := pow_ne_zero _ hki
  rw [hq, inv_pow, hpow]
  field_simp


/-- The text's "negative residues": `-res_i = n (-1)^i (k-i)^(n-1) / (i! (n-i)!)`. -/
theorem neg_res (n k i : ℕ) :
    -res n k i = (n : ℝ) * (-1) ^ i * ((k : ℝ) - i) ^ (n - 1) /
      ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by
  unfold res; ring

/-- **(3)** The unnormalized integrand `K(σ + iy) (σ + iy)^p` is integrable as well. -/
theorem integrable_kernel_mul_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) {p : ℕ} (hp : p ≤ n - 2) :
    Integrable (fun y : ℝ => kernel n k ((σ : ℂ) + y * I) * ((σ : ℂ) + y * I) ^ p) := by
  have h := (residue_formula hk hkn hσl hσr hp).1.const_mul ((n : ℂ) ^ p)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [div_pow]; field_simp

/-- The density of the sum of `n` independent uniforms on `[0,1]` at `k`:
`f_I(k) = ∑_{i<k} (-1)^i C(n,i) (k-i)^(n-1) / (n-1)!`. -/
noncomputable def density (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((k : ℝ) - i) ^ (n - 1) /
    ((n - 1).factorial : ℝ)

theorem n_mul_sum_eq_density {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    (n : ℝ) * ∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1) /
      ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) = density n k := by
  unfold density
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hin : i ≤ n := by omega
  have hc : (n.choose i : ℝ) * i.factorial * (n - i).factorial = n * (n - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hin
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0)] at this
    exact_mod_cast this
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (-(((k : ℝ) - i) ^ (n - 1))) * hc

/-- **(3) at `p = 0`.** The kernel is integrable on the line and `∫ K(σ + iy) dy = 2π f_I(k)`. -/
theorem integral_kernel {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    Integrable (fun y : ℝ => kernel n k ((σ : ℂ) + y * I)) ∧
    ∫ y : ℝ, kernel n k ((σ : ℂ) + y * I) = ((2 * π * density n k : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := residue_formula hk hkn hσl hσr (p := 0) (Nat.zero_le _)
  simp only [pow_zero, mul_one, Nat.sub_zero] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, ← n_mul_sum_eq_density (by omega) (by omega)]
  congr 1; ring

/-- The value of the residue formula does not depend on `σ` in the pole gap. -/
theorem integral_indep_sigma {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ σ' : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k)
    (hσl' : -(n : ℝ) / (n - k) < σ') (hσr' : σ' < n / k) {p : ℕ} (hp : p ≤ n - 2) :
    ∫ y : ℝ, kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p =
      ∫ y : ℝ, kernel n k ((σ' : ℂ) + y * I) * (((σ' : ℂ) + y * I) / n) ^ p := by
  rw [(residue_formula hk hkn hσl hσr hp).2, (residue_formula hk hkn hσl' hσr' hp).2]

/-! ## (4) The contour identity, and the positivity of `K(σ)` and of `A_s` -/

/-- **(4) The contour identity.** For any complex coefficients `T_0, …, T_(n-2)`, with
`T(w) = ∑_{p ≤ n-2} T_p w^p`, and every complex `z`:
`∫ K(σ+iy) T(z (σ+iy)/n) dy = 2π n ∑_p T_p z^p ∑_{i<k} (-1)^i (k-i)^(n-1-p) / (i! (n-i)!)`. -/
theorem contour_identity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) (T : ℕ → ℂ) (z : ℂ) :
    Integrable (fun y : ℝ => kernel n k ((σ : ℂ) + y * I) *
      ∑ p ∈ range (n - 1), T p * (z * ((σ : ℂ) + y * I) / n) ^ p) ∧
    ∫ y : ℝ, kernel n k ((σ : ℂ) + y * I) *
        ∑ p ∈ range (n - 1), T p * (z * ((σ : ℂ) + y * I) / n) ^ p =
      2 * π * n * ∑ p ∈ range (n - 1), T p * z ^ p *
        ((∑ i ∈ range k, (-1 : ℝ) ^ i * ((k : ℝ) - i) ^ (n - 1 - p) /
          ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) : ℝ) : ℂ) := by
  have hR := fun p (hp : p ∈ range (n - 1)) =>
    residue_formula hk hkn hσl hσr (p := p) (by rw [mem_range] at hp; omega)
  have hfeq : (fun y : ℝ => kernel n k ((σ : ℂ) + y * I) *
      ∑ p ∈ range (n - 1), T p * (z * ((σ : ℂ) + y * I) / n) ^ p) =
      fun y : ℝ => ∑ p ∈ range (n - 1),
        (T p * z ^ p) * (kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p) := by
    funext y; rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
    rw [mul_div_assoc, mul_pow]; ring
  have hint : ∀ p ∈ range (n - 1), Integrable (fun y : ℝ =>
      (T p * z ^ p) * (kernel n k ((σ : ℂ) + y * I) * (((σ : ℂ) + y * I) / n) ^ p)) :=
    fun p hp => (hR p hp).1.const_mul _
  refine ⟨by rw [hfeq]; exact integrable_finsetSum _ hint, ?_⟩
  rw [hfeq, integral_finsetSum _ hint]
  simp_rw [integral_const_mul]
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(hR p hp).2]; push_cast; ring

/-- **(4)** On the pole gap `K(σ)` is the positive real number `∏ (1 + b_i σ)⁻¹`. -/
theorem kernel_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    kernel n k (σ : ℂ) = ((∏ i ∈ range (n + 1), (1 + slope n k i * σ)⁻¹ : ℝ) : ℂ) ∧
    0 < ∏ i ∈ range (n + 1), (1 + slope n k i * σ)⁻¹ := by
  refine ⟨by unfold kernel; push_cast; rfl, ?_⟩
  exact prod_pos fun i hi =>
    inv_pos.mpr (one_add_slope_mul_pos hk (by omega) hσl hσr (by rw [mem_range] at hi; omega))

/-- The tilted slopes `ξ_i = b_i / (1 + b_i σ)`. -/
noncomputable def tilted (n k : ℕ) (σ : ℝ) (i : ℕ) : ℝ := slope n k i / (1 + slope n k i * σ)

/-- **(4)** `A_s = ∑_i ξ_i^2 > 0` on the pole gap. -/
theorem sum_tilted_sq_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {σ : ℝ}
    (hσl : -(n : ℝ) / (n - k) < σ) (hσr : σ < n / k) :
    0 < ∑ i ∈ range (n + 1), tilted n k σ i ^ 2 := by
  refine sum_pos' (fun i _ => sq_nonneg _) ⟨0, mem_range.mpr (by omega), ?_⟩
  have h1 : slope n k 0 ≠ 0 := slope_ne_zero (by omega) (by omega)
  have h2 := one_add_slope_mul_pos hk (by omega) hσl hσr (Nat.zero_le n)
  have h3 : tilted n k σ 0 ≠ 0 := div_ne_zero h1 h2.ne'
  positivity

/-! ## Examples: the main theorems at concrete numbers -/

/-- (1) at `n = 3`, `k = 1`, `p = 2`, `s = i`. -/
example : kernel 3 1 I * I ^ 2 =
    ∑ i ∈ poleIdx 3 1, (pole 3 1 i : ℂ) ^ 2 * res 3 1 i / (I - pole 3 1 i) :=
  partial_fractions (by norm_num) (by norm_num) 2 (by norm_num) I (fun i _ h => by
    have := congrArg Complex.im h; simp at this)

/-- The residue of `K` at `s_0 = 3` for `(n, k) = (3, 1)` is `res 3 1 0 = -1/2`. -/
example : Tendsto (fun s : ℂ => (s - pole 3 1 0) * kernel 3 1 s) (𝓝[≠] (pole 3 1 0 : ℂ))
    (𝓝 (res 3 1 0 : ℂ)) :=
  tendsto_residue (by norm_num) (by simp [poleIdx])

example : res 3 1 0 = -1 / 2 := by norm_num [res, Nat.factorial]

example : pole 3 1 0 = 3 := by norm_num [pole]

/-- The residues of `K(s) s^p` sum to zero, at `(n, k, p) = (5, 2, 3)`. -/
example : ∑ i ∈ poleIdx 5 2, (pole 5 2 i) ^ 3 * res 5 2 i = 0 :=
  sum_pole_pow_mul_res (by norm_num) (by norm_num) 3 (by norm_num)

/-- (2) at `σ = 0`, pole `s = 1`, `R = 1`. -/
example : ∫ y in (-1 : ℝ)..1, 1 / (((0 : ℝ) : ℂ) + y * I - ((1 : ℝ) : ℂ)) =
    ((2 * Real.arctan (1 / (0 - 1)) : ℝ) : ℂ) :=
  integral_simple_fraction 0 1 1 (by norm_num)

example : Tendsto (fun R : ℝ => ∫ y in (-R)..R, 1 / (((0 : ℝ) : ℂ) + y * I - ((1 : ℝ) : ℂ)))
    atTop (𝓝 (-(π : ℂ))) :=
  tendsto_simple_fraction_right 0 1 (by norm_num)

example : Tendsto (fun R : ℝ => ∫ y in (-R)..R, 1 / (((1 : ℝ) : ℂ) + y * I - ((0 : ℝ) : ℂ)))
    atTop (𝓝 (π : ℂ)) :=
  tendsto_simple_fraction_left 1 0 (by norm_num)

/-- (3) at `(n, k) = (4, 2)`, `σ = 1/2`, `p = 1`. -/
example : Integrable (fun y : ℝ =>
      kernel 4 2 (((1 / 2 : ℝ) : ℂ) + y * I) * ((((1 / 2 : ℝ) : ℂ) + y * I) / (4 : ℕ)) ^ 1) ∧
    ∫ y : ℝ, kernel 4 2 (((1 / 2 : ℝ) : ℂ) + y * I) * ((((1 / 2 : ℝ) : ℂ) + y * I) / (4 : ℕ)) ^ 1 =
      ((2 * π * (4 : ℕ) * ∑ i ∈ range 2, (-1 : ℝ) ^ i * (((2 : ℕ) : ℝ) - i) ^ (4 - 1 - 1) /
        ((i.factorial : ℝ) * ((4 - i).factorial : ℝ)) : ℝ) : ℂ) :=
  residue_formula (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- (3) at `p = 0`, `(n, k) = (4, 2)`, `σ = 1`: `∫ K = 2π f_I(2) = 2π · 2/3 = 4π/3`. -/
example : ∫ y : ℝ, kernel 4 2 (((1 : ℝ) : ℂ) + y * I) = ((4 * π / 3 : ℝ) : ℂ) := by
  rw [(integral_kernel (n := 4) (k := 2) (σ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2]
  congr 1
  norm_num [density, Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring

/-- (3) at a negative `σ = -1` in the gap of `(4, 2)`: the same value `4π/3`. -/
example : ∫ y : ℝ, kernel 4 2 (((-1 : ℝ) : ℂ) + y * I) = ((4 * π / 3 : ℝ) : ℂ) := by
  rw [(integral_kernel (n := 4) (k := 2) (σ := -1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2]
  congr 1
  norm_num [density, Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring

/-- (4) at `(n, k) = (4, 2)`, `σ = 1`, `T_p = p + 1`, `z = i`. -/
example := contour_identity (n := 4) (k := 2) (σ := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (fun p => (p : ℂ) + 1) I

example := kernel_pos (n := 4) (k := 2) (σ := 1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

example := sum_tilted_sq_pos (n := 4) (k := 2) (σ := -1) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)


end Hypersimplex.ContourIdentity

#print axioms Hypersimplex.ContourIdentity.partial_fractions
#print axioms Hypersimplex.ContourIdentity.tendsto_residue
#print axioms Hypersimplex.ContourIdentity.residue_eq
#print axioms Hypersimplex.ContourIdentity.neg_res
#print axioms Hypersimplex.ContourIdentity.sum_pole_pow_mul_res
#print axioms Hypersimplex.ContourIdentity.integral_simple_fraction
#print axioms Hypersimplex.ContourIdentity.tendsto_simple_fraction_right
#print axioms Hypersimplex.ContourIdentity.tendsto_simple_fraction_left
#print axioms Hypersimplex.ContourIdentity.residue_formula
#print axioms Hypersimplex.ContourIdentity.integrable_kernel_mul_pow
#print axioms Hypersimplex.ContourIdentity.integral_kernel
#print axioms Hypersimplex.ContourIdentity.integral_indep_sigma
#print axioms Hypersimplex.ContourIdentity.contour_identity
#print axioms Hypersimplex.ContourIdentity.kernel_pos
#print axioms Hypersimplex.ContourIdentity.sum_tilted_sq_pos
