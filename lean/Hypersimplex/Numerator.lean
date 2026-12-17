import Hypersimplex.RootFilter
import Hypersimplex.Criterion

/-!
# The numerator is a polynomial with constant term 1

PROOF-6.md, chapter 1, lines 42-48 (with the series of formula (F), lines 52-60).

* `EPoly_eval`, `EPoly_natDegree_le`: the inclusion-exclusion count `E k n t` of `RootFilter` is
  the value at `t` of a rational polynomial `EPoly k n` of degree at most `n - 1` (the "polynomial
  binomial" of lines 45-47).
* `coeff_one_sub_X_pow_mul_mk_eq_zero`: a general lemma. If `a : ℕ → ℤ` agrees at the naturals
  with a rational polynomial of degree `< N`, then `(1 - X)^N * Σ a(t) X^t` has zero coefficient
  at every index `≥ N` (the `N`-th finite difference of a polynomial of degree `< N` vanishes).
* `numerator k n : ℤ[X]` is defined as the truncation below degree `n` of
  `(1 - X)^n * Σ_t E(t) X^t`. `numerator_coe` proves that this truncation loses nothing:
  as power series, `numerator k n = (1 - X)^n * Σ_t E(t) X^t` (line 48), and
  `numerator_natDegree_le` gives degree at most `n - 1`.
* `numerator_coeff_zero`, `numerator_eval_zero`: the constant term is `E(0) = 1`, so `H(0) = 1`.
* `series_eq`: for real `0 < x < 1` the series `Σ_t E(t) (-x)^t` is summable and its sum is
  `H(-x)/(1+x)^n` with `H = numerator k n` read over `ℝ`. The value is obtained from `numerator_coe`
  by multiplying the convergent series by the polynomial `(1 - X)^n` term by term (a finite
  linear combination of shifted copies of the series; no Abel argument is needed).
  `series_hasSum` is the same as a `HasSum`, `series_eq_S` restates it with `Criterion.S`, and
  `formulaF_numerator` combines it with `RootFilter.formulaF`: for `0 < x < 1` the root-of-unity
  side of (F) equals `S(x)` for this `H`.
* `numerator_two_four`: a worked case, `numerator 2 4 = 1 + 2X + X^2`.

Throughout, `1 ≤ k ≤ n` (the polynomial `EPoly` needs only `k ≤ n`). The exact degree
`D = n - ⌈n/k⌉`, the sign of the leading coefficient and the continuation of (F) to `x ≥ 1` are
not proved here.
-/

open Polynomial Finset

namespace Hypersimplex.Numerator

open Hypersimplex

/-! ## (1) `E` is a polynomial in `t` -/

/-- The polynomial `(1/m!) ∏_{i<m} (a X + b - i)`; at a natural `t` its value is `C(a t + b, m)`. -/
noncomputable def binomPoly (a b m : ℕ) : ℚ[X] :=
  C ((m.factorial : ℚ)⁻¹) * (descPochhammer ℚ m).comp (C (a : ℚ) * X + C (b : ℚ))

theorem binomPoly_eval (a b m t : ℕ) :
    (binomPoly a b m).eval (t : ℚ) = ((a * t + b).choose m : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_comp]
  have h : (C (a : ℚ) * X + C (b : ℚ)).eval (t : ℚ) = ((a * t + b : ℕ) : ℚ) := by
    simp
  rw [h, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem binomPoly_natDegree_le (a b m : ℕ) : (binomPoly a b m).natDegree ≤ m := by
  unfold binomPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  rw [descPochhammer_natDegree]
  calc m * natDegree (C (a : ℚ) * X + C (b : ℚ)) ≤ m * 1 :=
        Nat.mul_le_mul_left _ natDegree_linear_le
    _ = m := mul_one m

/-- `E` as a polynomial in `t`:
`Σ_{q<k} (-1)^q C(n,q) (1/(n-1)!) ∏_{i<n-1} ((k-q) X + (n-1-q) - i)`. -/
noncomputable def EPoly (k n : ℕ) : ℚ[X] :=
  ∑ q ∈ range k, C ((-1 : ℚ) ^ q * (n.choose q : ℚ)) * binomPoly (k - q) (n - 1 - q) (n - 1)

/-- (1) `EPoly k n` takes the value `E k n t` at every natural `t` (for `k ≤ n`). -/
theorem EPoly_eval {k n : ℕ} (hkn : k ≤ n) (t : ℕ) :
    (EPoly k n).eval (t : ℚ) = (E k n t : ℚ) := by
  unfold EPoly E
  rw [eval_finsetSum]
  push_cast
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  rw [eval_mul, eval_C, binomPoly_eval]
  rw [show (k - q) * t + (n - 1 - q) = (k - q) * t + n - 1 - q by omega]

/-- (1) `EPoly k n` has degree at most `n - 1`. -/
theorem EPoly_natDegree_le (k n : ℕ) : (EPoly k n).natDegree ≤ n - 1 := by
  unfold EPoly
  apply natDegree_sum_le_of_forall_le
  intro q _
  exact (natDegree_C_mul_le _ _).trans (binomPoly_natDegree_le _ _ _)

/-! ## (2) Finite differences of a polynomial sequence -/

/-- The coefficient of `(1 - X)^N * Σ a(t) X^t` at `i ≥ N` is the `N`-th forward difference of
`a` at `i - N`, read through any rational polynomial `P` that interpolates `a`. -/
theorem coeff_one_sub_X_pow_mul_mk_cast (a : ℕ → ℤ) (P : ℚ[X])
    (hP : ∀ t : ℕ, P.eval (t : ℚ) = (a t : ℚ)) (N : ℕ) :
    ∀ i : ℕ, N ≤ i → ((PowerSeries.coeff i ((1 - PowerSeries.X) ^ N * PowerSeries.mk a) : ℤ) : ℚ)
      = (fwdDiff (1 : ℚ))^[N] P.eval ((i - N : ℕ) : ℚ) := by
  induction N with
  | zero =>
    intro i _
    simp [hP]
  | succ N ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    push_cast
    rw [ih (j + 1) (by omega), ih j (by omega), Function.iterate_succ_apply']
    rw [show j + 1 - N = (j - N) + 1 by omega]
    simp [fwdDiff]

/-- (2) If `a : ℕ → ℤ` agrees at the naturals with a rational polynomial of degree `< N`, then
`(1 - X)^N * Σ a(t) X^t` has zero coefficient at every index `≥ N`. -/
theorem coeff_one_sub_X_pow_mul_mk_eq_zero (a : ℕ → ℤ) (P : ℚ[X]) (N : ℕ)
    (hdeg : P.natDegree < N) (hP : ∀ t : ℕ, P.eval (t : ℚ) = (a t : ℚ)) (i : ℕ) (hi : N ≤ i) :
    PowerSeries.coeff i ((1 - PowerSeries.X) ^ N * PowerSeries.mk a) = 0 := by
  have h := coeff_one_sub_X_pow_mul_mk_cast a P hP N i hi
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply] at h
  exact_mod_cast h

/-! ## (3) The numerator `H` -/

/-- The numerator `H(x) = (1 - x)^n Σ_t E(t) x^t` (line 48), defined as the truncation of that power
series below degree `n`; `numerator_coe` shows that the truncation loses nothing. -/
noncomputable def numerator (k n : ℕ) : ℤ[X] :=
  PowerSeries.trunc n ((1 - PowerSeries.X) ^ n * PowerSeries.mk (fun t => E k n t))

/-- (3) As power series over `ℤ`, `numerator k n = (1 - X)^n * Σ_t E(t) X^t`. -/
theorem numerator_coe {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (numerator k n : PowerSeries ℤ) =
      (1 - PowerSeries.X) ^ n * PowerSeries.mk (fun t => E k n t) := by
  ext i
  rw [Polynomial.coeff_coe, numerator, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · have hdeg : (EPoly k n).natDegree < n := by
      have := EPoly_natDegree_le k n
      omega
    exact (coeff_one_sub_X_pow_mul_mk_eq_zero (fun t => E k n t) (EPoly k n) n hdeg
      (fun t => EPoly_eval hkn t) i (by omega)).symm

/-- (3) `numerator k n` has degree at most `n - 1`. -/
theorem numerator_natDegree_le (k n : ℕ) : (numerator k n).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [numerator, PowerSeries.coeff_trunc, if_neg (by omega)]

/-! ## (4) Constant term -/

/-- (4) The constant term of the numerator is `E(0) = 1`. -/
theorem numerator_coeff_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (numerator k n).coeff 0 = 1 := by
  rw [numerator, PowerSeries.coeff_trunc, if_pos (by omega),
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_sub, map_one,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_mk, E_zero hk hkn]
  simp

/-- (4) `H(0) = 1`. -/
theorem numerator_eval_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (numerator k n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, numerator_coeff_zero hk hkn]

/-! ## (5) The series of formula (F) -/

/-- Multiplying a convergent series `Σ f(t) y^t` by a polynomial `P`, term by term: the
coefficients of `P * Σ f(t) X^t` give a convergent series with sum `P(y) * Σ f(t) y^t`.
The proof is by induction on `P` (a finite sum of shifted copies of the series). -/
theorem hasSum_coeff_mul (P : ℝ[X]) (f : ℕ → ℝ) {y A : ℝ}
    (h : HasSum (fun t => f t * y ^ t) A) :
    HasSum (fun t => PowerSeries.coeff t ((P : PowerSeries ℝ) * PowerSeries.mk f) * y ^ t)
      (P.eval y * A) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, add_mul, map_add, eval_add]
    exact hp.add hq
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, eval_mul, eval_C, eval_pow, eval_X]
    set g : ℕ → ℝ := fun t =>
      PowerSeries.coeff t (PowerSeries.C c * PowerSeries.X ^ j * PowerSeries.mk f) * y ^ t
      with hg
    have hgt : ∀ t, g t = c * (if j ≤ t then f (t - j) else 0) * y ^ t := by
      intro t
      rw [hg]
      simp only
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    have h0 : ∑ i ∈ range j, g i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [hgt, if_neg (by omega)]
      simp
    have h2 : HasSum (fun t => g (t + j)) (c * y ^ j * A - ∑ i ∈ range j, g i) := by
      rw [h0, sub_zero]
      have h3 := h.mul_left (c * y ^ j)
      have hfun : (fun t => g (t + j)) = fun t => c * y ^ j * (f t * y ^ t) := by
        funext t
        rw [hgt, if_pos (by omega), Nat.add_sub_cancel, pow_add]
        ring
      rw [hfun]
      exact h3
    exact (hasSum_nat_add_iff' j).1 h2

/-- A polynomial is the (finite) sum of its coefficient series. -/
theorem hasSum_coeff_eval (Q : ℝ[X]) (y : ℝ) :
    HasSum (fun t => Q.coeff t * y ^ t) (Q.eval y) := by
  rw [eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro b hb
  rw [mem_range, not_lt] at hb
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- (5) For real `0 < x < 1`, the series `Σ_t E(t) (-x)^t` is summable and its sum is
`H(-x) / (1 + x)^n` with `H = numerator k n` read over `ℝ`. Summability comes from
`RootFilter.formulaF`; the value from `numerator_coe`, by multiplying the series by the polynomial
`(1 - X)^n` term by term (`hasSum_coeff_mul`). -/
theorem series_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun t : ℕ => (E k n t : ℝ) * (-x) ^ t) ∧
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t =
        ((numerator k n).map (Int.castRingHom ℝ)).eval (-x) / (1 + x) ^ n := by
  have hs : Summable (fun t : ℕ => (E k n t : ℝ) * (-x) ^ t) :=
    (formulaF hk hkn hx0 hx1).1.of_norm
  refine ⟨hs, ?_⟩
  have h1 := hasSum_coeff_mul ((1 - X) ^ n : ℝ[X]) (fun t => (E k n t : ℝ)) hs.hasSum
  have hser : (((1 - X) ^ n : ℝ[X]) : PowerSeries ℝ) * PowerSeries.mk (fun t => (E k n t : ℝ)) =
      PowerSeries.map (Int.castRingHom ℝ) (numerator k n : PowerSeries ℤ) := by
    rw [numerator_coe hk hkn, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    congr 1
  have hcoeff : ∀ t, PowerSeries.coeff t ((((1 - X) ^ n : ℝ[X]) : PowerSeries ℝ) *
      PowerSeries.mk (fun t => (E k n t : ℝ))) =
      ((numerator k n).map (Int.castRingHom ℝ)).coeff t := by
    intro t
    rw [hser, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]
  simp only [hcoeff] at h1
  have h2 := h1.unique (hasSum_coeff_eval ((numerator k n).map (Int.castRingHom ℝ)) (-x))
  rw [eval_pow, eval_sub, eval_one, eval_X, sub_neg_eq_add] at h2
  have hpos : (0 : ℝ) < (1 + x) ^ n := by positivity
  rw [← h2]
  field_simp

/-- (5) as a `HasSum`: `Σ_t E(t) (-x)^t = H(-x) / (1 + x)^n` for `0 < x < 1`. -/
theorem series_hasSum {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun t : ℕ => (E k n t : ℝ) * (-x) ^ t)
      (((numerator k n).map (Int.castRingHom ℝ)).eval (-x) / (1 + x) ^ n) := by
  obtain ⟨hs, heq⟩ := series_eq hk hkn hx0 hx1
  rw [← heq]
  exact hs.hasSum

/-- (5), in the notation of `Criterion`: the sum of the series is `Criterion.S H n x`. -/
theorem series_eq_S {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t =
      Criterion.S ((numerator k n).map (Int.castRingHom ℝ)) n x :=
  (series_eq hk hkn hx0 hx1).2

/-- (5) with `RootFilter.formulaF`: for `0 < x < 1`, the root-of-unity side of formula (F) is
`S(x) = H(-x)/(1+x)^n` for the numerator `H = numerator k n`. -/
theorem formulaF_numerator {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    (∑ q ∈ range k, (-1 : ℂ) ^ q * (n.choose q : ℂ) / ((k - q : ℕ) : ℂ) *
        ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), v ^ q / (1 - v) ^ n)
      = ((Criterion.S ((numerator k n).map (Int.castRingHom ℝ)) n x : ℝ) : ℂ) := by
  rw [(formulaF hk hkn hx0 hx1).2, series_eq_S hk hkn hx0 hx1]

/-! ## A worked case: `(k, n) = (2, 4)` gives `H = 1 + 2x + x^2` -/

/-- One factor `1 - X` acting on coefficients: `[X^i] (1 - X) φ = [X^i] φ - [X^(i-1)] φ`. -/
theorem coeff_one_sub_X_mul (φ : PowerSeries ℤ) (i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X) * φ) =
      PowerSeries.coeff i φ - (if i = 0 then 0 else PowerSeries.coeff (i - 1) φ) := by
  rcases i with _ | j
  · simp [sub_mul]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    simp

/-- At `(k, n) = (2, 4)` the numerator is `1 + 2X + X^2 = (1 + X)^2` (compare `RankTwo.E4_series`). -/
theorem numerator_two_four : numerator 2 4 = 1 + 2 * X + X ^ 2 := by
  have hE0 : E 2 4 0 = 1 := by decide
  have hE1 : E 2 4 1 = 6 := by decide
  have hE2 : E 2 4 2 = 19 := by decide
  have hE3 : E 2 4 3 = 44 := by decide
  have hpow : ((1 - PowerSeries.X) ^ 4 * PowerSeries.mk (fun t => E 2 4 t) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) *
        ((1 - PowerSeries.X) * PowerSeries.mk (fun t => E 2 4 t)))) := by
    ring
  ext i
  rw [numerator, PowerSeries.coeff_trunc, hpow]
  rcases i with _ | _ | _ | _ | i
  · simp [coeff_one_sub_X_mul, hE0]
  · simp [coeff_one_sub_X_mul, hE0, hE1, Polynomial.coeff_one]
  · simp [coeff_one_sub_X_mul, hE0, hE1, hE2, coeff_X_pow, coeff_X, Polynomial.coeff_one]
  · simp [coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, coeff_X_pow, coeff_X, Polynomial.coeff_one]
  · rw [if_neg (by omega)]
    simp [coeff_X_pow, coeff_X, Polynomial.coeff_one]

/-! ## The hypotheses can all hold: each main theorem at concrete numbers -/

example : (EPoly 2 4).eval ((3 : ℕ) : ℚ) = (E 2 4 3 : ℚ) := EPoly_eval (by norm_num) 3

/-- `E(3) = 44` for `Δ(2,4)`, read off the polynomial `EPoly 2 4`. -/
example : (EPoly 2 4).eval 3 = 44 := by
  have h := EPoly_eval (k := 2) (n := 4) (by norm_num) 3
  rw [show E 2 4 3 = 44 by decide] at h
  exact_mod_cast h

example : (EPoly 3 7).natDegree ≤ 6 := EPoly_natDegree_le 3 7

/-- The second difference of `t ↦ t` vanishes from index 2 on. -/
example : PowerSeries.coeff 5 ((1 - PowerSeries.X) ^ 2 * PowerSeries.mk (fun t : ℕ => (t : ℤ))) = 0 :=
  coeff_one_sub_X_pow_mul_mk_eq_zero _ X 2 (by simp) (fun t => by simp) 5 (by norm_num)

/-- The third difference of `t ↦ t^2` vanishes from index 3 on. -/
example : PowerSeries.coeff 3
    ((1 - PowerSeries.X) ^ 3 * PowerSeries.mk (fun t : ℕ => ((t : ℤ) ^ 2))) = 0 :=
  coeff_one_sub_X_pow_mul_mk_eq_zero _ (X ^ 2) 3 (by simp) (fun t => by simp) 3 le_rfl

example : (numerator 3 7 : PowerSeries ℤ) =
    (1 - PowerSeries.X) ^ 7 * PowerSeries.mk (fun t => E 3 7 t) :=
  numerator_coe (by norm_num) (by norm_num)

example : (numerator 3 7).natDegree ≤ 6 := numerator_natDegree_le 3 7

example : (numerator 3 7).coeff 0 = 1 := numerator_coeff_zero (by norm_num) (by norm_num)

example : (numerator 3 7).eval 0 = 1 := numerator_eval_zero (by norm_num) (by norm_num)

example := series_eq (k := 2) (n := 4) (by norm_num) (by norm_num) (x := 1 / 2)
  (by norm_num) (by norm_num)

/-- At `(k, n) = (2, 4)` and `x = 1/2`: `Σ_t E(t) (-1/2)^t = (1 - 1/2)^2 / (3/2)^4 = 4/81`. -/
example : ∑' t : ℕ, (E 2 4 t : ℝ) * (-(1 / 2 : ℝ)) ^ t = 4 / 81 := by
  rw [(series_eq (k := 2) (n := 4) (by norm_num) (by norm_num) (x := 1 / 2)
    (by norm_num) (by norm_num)).2, numerator_two_four]
  simp
  norm_num

example := series_hasSum (k := 3) (n := 7) (by norm_num) (by norm_num) (x := 1 / 3)
  (by norm_num) (by norm_num)

example := series_eq_S (k := 3) (n := 7) (by norm_num) (by norm_num) (x := 1 / 3)
  (by norm_num) (by norm_num)

example := formulaF_numerator (k := 3) (n := 7) (by norm_num) (by norm_num) (x := 1 / 3)
  (by norm_num) (by norm_num)

end Hypersimplex.Numerator

#print axioms Hypersimplex.Numerator.EPoly_eval
#print axioms Hypersimplex.Numerator.EPoly_natDegree_le
#print axioms Hypersimplex.Numerator.coeff_one_sub_X_pow_mul_mk_eq_zero
#print axioms Hypersimplex.Numerator.numerator_coe
#print axioms Hypersimplex.Numerator.numerator_natDegree_le
#print axioms Hypersimplex.Numerator.numerator_coeff_zero
#print axioms Hypersimplex.Numerator.numerator_eval_zero
#print axioms Hypersimplex.Numerator.series_eq
#print axioms Hypersimplex.Numerator.series_hasSum
#print axioms Hypersimplex.Numerator.series_eq_S
#print axioms Hypersimplex.Numerator.formulaF_numerator
#print axioms Hypersimplex.Numerator.numerator_two_four
