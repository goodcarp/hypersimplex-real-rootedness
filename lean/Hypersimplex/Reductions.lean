import Hypersimplex.LatticeCount
import Hypersimplex.Numerator
import Hypersimplex.Criterion

/-!
# The reductions of chapter 10 and the h*-polynomial of the hypersimplex

This file proves the reductions of `PROOF-6.md`, chapter 10, lines 1745
to 1760, and defines the h*-polynomial from the polytope as chapter 1, lines 37 to 41, does.

In plain words:

* (a) `numerator_symm`: levels `k` and `n - k` have the same numerator, for `1 ≤ k ≤ n - 1`
  (line 1751: the reflection `x_i ↦ 1 - x_i`).
* (b) `numerator_one`: the numerator at `k = 1` is `1` when `n ≥ 1` (lines 1748 to 1750: a
  unimodular simplex). `numerator_pred`: the numerator at `k = n - 1` is `1` when `n ≥ 2`
  (line 1752). `numerator_one_zero` and `numerator_zero_one` show that these conditions are
  needed: `numerator 1 0 = 0` and `numerator 0 1 = 0`.
* (c) `dimH`, `ehrhartSeries`, `hStar`: the dimension, the count series (built from the number of
  integer points of the `t`-th dilate, `LatticeCount.capped`), and the h*-polynomial. `hStar_eq`:
  `hStar k n = (1 - X)^(dimH k n + 1) * ehrhartSeries k n` as power series, for every `k ≤ n`
  (lines 39 to 40). `hStar_eq_latticePoints` writes the series with the number of integer points of
  `t • Δ(k,n)` itself, and `hStar_unique` says that this identity determines `hStar k n`.
  Bonus: `finrank_vectorSpan` proves that the hypersimplex has affine dimension `n - 1` for
  `0 < k < n` (line 39), and `dimH_eq_finrank` that `dimH k n` is that dimension for every `k ≤ n`
  (`0` when `k = 0` or `k = n`, where the polytope is a point, line 1748).
* (d) `hStar_eq_one`: `hStar k n = 1` for `k ∈ {0, 1, n - 1, n}`; `hStar_symm`:
  `hStar k n = hStar (n - k) n` for `k ≤ n`.
* (e) `realRooted p` means that `p`, read over `ℝ`, splits (it has `natDegree p` real roots with
  multiplicity, `realRooted_iff_card_roots`); this is the `Splits` predicate that
  `Criterion.real_rooted_of_grid_signs` returns. `realRooted_hStar_of_min_le_one`: `hStar k n` is
  real-rooted when `min k (n - k) ≤ 1`. `realRooted_hStar_iff`: for `2 ≤ min k (n - k)` it is
  real-rooted exactly when `numerator (min k (n - k)) n` is. `realRooted_hStar_of_reduced`: the
  statement for `2 ≤ k ≤ n / 2` implies it for every `0 ≤ k ≤ n` (line 1753).
* (f) `realRooted_hStar_two_four`: at `(k, n) = (2, 4)` the h*-polynomial is `(X + 1)^2`, which is
  real-rooted (lines 1753 to 1754). `realRooted_hStar_of_reduced_except`: so the statement for
  `2 ≤ k ≤ n / 2` without `(2, 4)` suffices (lines 1744 to 1746).
* Join with the criterion: `realRooted_numerator_of_grid_signs` feeds the hypotheses of
  `Criterion.real_rooted_of_grid_signs` (with `H(0) = 1` discharged) into `realRooted`, and the
  last example runs the whole chain at `(k, n) = (2, 5)` and `(3, 5)`
  (`numerator_two_five`: `numerator 2 5 = 1 + 5 X + 5 X^2`).

Nothing here is about the sign condition (G) itself: in `realRooted_hStar_of_reduced` the
real-rootedness of the reduced numerators is a hypothesis.
-/

open Polynomial
open scoped Pointwise

namespace Hypersimplex.Reductions

open Hypersimplex Hypersimplex.LatticeCount

/-! ## (a) Symmetry of the numerator -/

/-- (a) For `1 ≤ k ≤ n - 1`, levels `k` and `n - k` have the same numerator (PROOF-6 line 1751).
It follows from the symmetry of the lattice count, `LatticeCount.E_symm`. -/
theorem numerator_symm {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    Numerator.numerator k n = Numerator.numerator (n - k) n := by
  have h : (fun t => E k n t) = fun t => E (n - k) n t := funext fun t => E_symm hk hkn
  unfold Numerator.numerator
  rw [h]

/-! ## (b) The trivial ranks -/

/-- (b) `k = 1`, `n ≥ 1`: the numerator is `1` (PROOF-6 lines 1748 to 1750). The count at dilation
`t` is `C(n + t - 1, n - 1)` (`LatticeCount.E_one`), and `(1 - X)^n` times its series is `1`. -/
theorem numerator_one {n : ℕ} (hn : 1 ≤ n) : Numerator.numerator 1 n = 1 := by
  rw [← Polynomial.coe_eq_one_iff, Numerator.numerator_coe le_rfl hn]
  have h : (fun t => E 1 n t) = fun t => (((n + t - 1).choose (n - 1) : ℕ) : ℤ) :=
    funext fun t => E_one hn t
  rw [h]
  exact one_sub_X_pow_mul_mk_choose hn

/-- (b) `k = n - 1`, `n ≥ 2`: the numerator is `1` (PROOF-6 line 1752), by (a) and `k = 1`. -/
theorem numerator_pred {n : ℕ} (hn : 2 ≤ n) : Numerator.numerator (n - 1) n = 1 := by
  rw [numerator_symm (by omega) le_rfl, Nat.sub_sub_self (by omega), numerator_one (by omega)]

/-- The condition `n ≥ 1` of `numerator_one` is needed: `numerator 1 0 = 0`. -/
theorem numerator_one_zero : Numerator.numerator 1 0 = 0 := by
  simp [Numerator.numerator]

/-- The condition `n ≥ 2` of `numerator_pred` is needed: at `n = 1`, `numerator 0 1 = 0`. -/
theorem numerator_zero_one : Numerator.numerator 0 1 = 0 := by
  simp [Numerator.numerator, E]

/-! ## (c) The h*-polynomial from the polytope -/

/-- The dimension of the hypersimplex `Δ(k,n)`: `0` when `k = 0` or `k = n` (a point), and `n - 1`
otherwise. For `0 < k < n` the value `n - 1` is taken as the definition, as PROOF-6 does at
line 39; `dimH_eq_finrank` below proves that it is the dimension of the affine span. -/
def dimH (k n : ℕ) : ℕ := if k = 0 ∨ k = n then 0 else n - 1

/-- The Ehrhart series `Σ_t #(ℤ^n ∩ t Δ(k,n)) X^t`, written with the capped count of
`LatticeCount` (`coeff_ehrhartSeries` identifies its coefficients with the number of integer
points of `t • Δ(k,n)`). -/
noncomputable def ehrhartSeries (k n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun t => ((LatticeCount.capped n t (k * t)).card : ℤ))

/-- The h*-polynomial of `Δ(k,n)`: `1` when the polytope is a point (`k = 0` or `k = n`), and the
numerator `(1 - X)^n Σ_t E(t) X^t` of `Numerator.lean` otherwise. -/
noncomputable def hStar (k n : ℕ) : Polynomial ℤ :=
  if k = 0 ∨ k = n then 1 else Numerator.numerator k n

/-- The coefficient of `X^t` in `ehrhartSeries k n` is the number of integer points of the
`t`-th dilate `t • Δ(k,n)`, for `k ≤ n`. -/
theorem coeff_ehrhartSeries {k n : ℕ} (hkn : k ≤ n) (t : ℕ) :
    PowerSeries.coeff t (ehrhartSeries k n) =
      ({b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex k n}.ncard : ℤ) := by
  rw [ehrhartSeries, PowerSeries.coeff_mk, ncard_latticePoints hkn]

/-- (c) **The h*-polynomial from the polytope.** For every `k ≤ n`,
`hStar k n = (1 - X)^(dimH k n + 1) * Σ_t #(ℤ^n ∩ t Δ(k,n)) X^t` as power series over `ℤ`
(PROOF-6 lines 37 to 40). The hypothesis `n ≥ 1` of the unit is not needed: at `n = 0` the only
level is `k = 0` and the identity holds there too. -/
theorem hStar_eq {k n : ℕ} (hkn : k ≤ n) :
    (hStar k n : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH k n + 1) * ehrhartSeries k n := by
  by_cases h : k = 0 ∨ k = n
  · rw [hStar, dimH, if_pos h, if_pos h, zero_add, pow_one, Polynomial.coe_one]
    rcases h with rfl | rfl
    · simp only [ehrhartSeries, zero_mul]
      exact (one_sub_X_mul_mk_card_capped_zero n).symm
    · simp only [ehrhartSeries, card_capped_full, Nat.cast_one]
      exact one_sub_X_mul_mk_one.symm
  · rw [hStar, dimH, if_neg h, if_neg h]
    have hk : 1 ≤ k := by omega
    have hn : n - 1 + 1 = n := by omega
    rw [hn, Numerator.numerator_coe hk hkn, ehrhartSeries]
    congr 1
    ext t
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, card_capped_eq_E hk hkn]

/-- (c), with the series written as the number of integer points of `t • Δ(k,n)` itself. -/
theorem hStar_eq_latticePoints {k n : ℕ} (hkn : k ≤ n) :
    (hStar k n : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH k n + 1) *
      PowerSeries.mk (fun t =>
        ({b : Fin n → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex k n}.ncard : ℤ)) := by
  rw [hStar_eq hkn]
  congr 1
  ext t
  rw [coeff_ehrhartSeries hkn, PowerSeries.coeff_mk]

/-- (c) The identity of `hStar_eq` determines the h*-polynomial: any polynomial `p` with
`p = (1 - X)^(dimH k n + 1) * ehrhartSeries k n` is `hStar k n`. -/
theorem hStar_unique {k n : ℕ} (hkn : k ≤ n) (p : ℤ[X])
    (hp : (p : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH k n + 1) * ehrhartSeries k n) :
    p = hStar k n :=
  Polynomial.coe_inj.mp (hp.trans (hStar_eq hkn).symm)

/-! ### Bonus: the dimension of the hypersimplex -/

/-- The sum of the coordinates, as a linear functional on `ℝ^n`. -/
def coordSum (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

theorem coordSum_apply (n : ℕ) (v : Fin n → ℝ) : coordSum n v = ∑ i, v i := rfl

theorem mem_hypersimplex {k n : ℕ} {x : Fin n → ℝ} :
    x ∈ hypersimplex k n ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k := Iff.rfl

/-- Differences of points of `Δ(k,n)` have coordinate sum `0`. -/
theorem vectorSpan_le_ker (k n : ℕ) :
    vectorSpan ℝ (hypersimplex k n) ≤ LinearMap.ker (coordSum n) := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  rw [mem_hypersimplex] at hx hy
  rw [SetLike.mem_coe, LinearMap.mem_ker, coordSum_apply]
  simp only [vsub_eq_sub, Pi.sub_apply, Finset.sum_sub_distrib, hx.2, hy.2, sub_self]

/-- The constant point `k/n` lies in `Δ(k,n)` (PROOF-6 line 39). -/
theorem center_mem {k n : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    (fun _ : Fin n => (k : ℝ) / n) ∈ hypersimplex k n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hn']
    exact_mod_cast hkn
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- For `0 < k < n`, every `e_i - e_j` is a direction of `Δ(k,n)`: the constant point `k/n` can be
moved a little along it without leaving the polytope. -/
theorem single_sub_single_mem {k n : ℕ} (hk : 0 < k) (hkn : k < n) (i j : Fin n) :
    (Pi.single i (1 : ℝ) - Pi.single j 1 : Fin n → ℝ) ∈ vectorSpan ℝ (hypersimplex k n) := by
  by_cases hij : i = j
  · subst hij
    rw [sub_self]
    exact Submodule.zero_mem _
  set c : ℝ := (k : ℝ) / n with hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hc, div_lt_one hn']
    exact_mod_cast hkn
  set ε : ℝ := min c (1 - c) with hε
  have hε0 : 0 < ε := lt_min hc0 (by linarith)
  have hε1 : ε ≤ c := min_le_left _ _
  have hε2 : ε ≤ 1 - c := min_le_right _ _
  set p : Fin n → ℝ := fun _ => c with hp
  set q : Fin n → ℝ := p + ε • (Pi.single i (1 : ℝ) - Pi.single j 1) with hq
  have hpm : p ∈ hypersimplex k n := center_mem hkn.le (by omega)
  have hqm : q ∈ hypersimplex k n := by
    refine ⟨fun l => ?_, ?_⟩
    · simp only [hq, hp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hli : l = i
      · subst hli
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij]
        constructor <;> linarith
      · by_cases hlj : l = j
        · subst hlj
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hli]
          constructor <;> linarith
        · simp only [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
          constructor <;> linarith
    · have hsum := hpm.2
      simp only [hq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum ⊢
      rw [hsum]
      simp
  have hv := vsub_mem_vectorSpan ℝ hqm hpm
  have he : (Pi.single i (1 : ℝ) - Pi.single j 1 : Fin n → ℝ) = ε⁻¹ • (q -ᵥ p) := by
    rw [vsub_eq_sub, hq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]
  rw [he]
  exact Submodule.smul_mem _ _ hv

/-- For `0 < k < n`, every vector with coordinate sum `0` is a direction of `Δ(k,n)`. -/
theorem ker_le_vectorSpan {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    LinearMap.ker (coordSum n) ≤ vectorSpan ℝ (hypersimplex k n) := by
  intro v hv
  rw [LinearMap.mem_ker, coordSum_apply] at hv
  set i0 : Fin n := ⟨0, by omega⟩
  have hv' : v = ∑ i, v i • (Pi.single i (1 : ℝ) - Pi.single i0 1 : Fin n → ℝ) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
    exact pi_eq_sum_univ' v
  rw [hv']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_sub_single_mem hk hkn i i0)

/-- The hyperplane `Σ v_i = 0` of `ℝ^n` has dimension `n - 1` (rank-nullity), for `n ≥ 1`. -/
theorem finrank_ker_coordSum {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (LinearMap.ker (coordSum n)) = n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (coordSum n)
  have hr : LinearMap.range (coordSum n) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single ⟨0, hn⟩ c, ?_⟩
    simp [coordSum_apply]
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- For `0 < k < n`, the direction of the affine span of `Δ(k,n)` is the hyperplane `Σ v_i = 0`. -/
theorem vectorSpan_eq_ker {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    vectorSpan ℝ (hypersimplex k n) = LinearMap.ker (coordSum n) :=
  le_antisymm (vectorSpan_le_ker k n) (ker_le_vectorSpan hk hkn)

/-- **Bonus (PROOF-6 line 39).** For `0 < k < n` the hypersimplex `Δ(k,n)` has affine dimension
`n - 1`. -/
theorem finrank_vectorSpan {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    Module.finrank ℝ (vectorSpan ℝ (hypersimplex k n)) = n - 1 := by
  rw [vectorSpan_eq_ker hk hkn]
  exact finrank_ker_coordSum (by omega)

/-- The same, with the direction of the affine span. -/
theorem finrank_direction_affineSpan {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    Module.finrank ℝ (affineSpan ℝ (hypersimplex k n)).direction = n - 1 := by
  rw [direction_affineSpan]
  exact finrank_vectorSpan hk hkn

/-- For `k = 0` and `k = n` the hypersimplex has at most one point (PROOF-6 line 1748). -/
theorem hypersimplex_subsingleton {k n : ℕ} (hk : k = 0 ∨ k = n) :
    (hypersimplex k n).Subsingleton := by
  intro x hx y hy
  rw [mem_hypersimplex] at hx hy
  rcases hk with rfl | rfl
  · have hx0 : ∀ i, x i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hx.1 i).1)).mp
        (by exact_mod_cast hx.2)
      exact fun i => this i (Finset.mem_univ i)
    have hy0 : ∀ i, y i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hy.1 i).1)).mp
        (by exact_mod_cast hy.2)
      exact fun i => this i (Finset.mem_univ i)
    funext i
    rw [hx0, hy0]
  · have key : ∀ z : Fin k → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → ∑ i, z i = (k : ℝ) →
        ∀ i, z i = 1 := by
      intro z hz hs
      have h1 : ∑ i, (1 - z i) = 0 := by
        simp [Finset.sum_sub_distrib, hs]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [(hz i).2])).mp h1
      intro i
      linarith [this i (Finset.mem_univ i)]
    funext i
    rw [key x hx.1 hx.2, key y hy.1 hy.2]

/-- **Bonus.** `dimH k n` is the dimension of the affine span of `Δ(k,n)`, for every `k ≤ n`. -/
theorem dimH_eq_finrank {k n : ℕ} (hkn : k ≤ n) :
    dimH k n = Module.finrank ℝ (vectorSpan ℝ (hypersimplex k n)) := by
  by_cases h : k = 0 ∨ k = n
  · rw [dimH, if_pos h, vectorSpan_of_subsingleton ℝ (hypersimplex_subsingleton h), finrank_bot]
  · rw [dimH, if_neg h, finrank_vectorSpan (by omega) (by omega)]

/-! ## (d) The trivial ranks and the symmetry for `hStar` -/

theorem hStar_zero (n : ℕ) : hStar 0 n = 1 := by simp [hStar]

theorem hStar_self (n : ℕ) : hStar n n = 1 := by simp [hStar]

/-- `hStar 1 n = 1` needs `n ≥ 1`: `hStar 1 0 = numerator 1 0 = 0` (see the examples). -/
theorem hStar_one {n : ℕ} (hn : 1 ≤ n) : hStar 1 n = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact hStar_self 1
  · rw [hStar, if_neg (by omega), numerator_one hn]

theorem hStar_pred (n : ℕ) : hStar (n - 1) n = 1 := by
  unfold hStar
  split_ifs with h
  · rfl
  · exact numerator_pred (by omega)

/-- (d) `hStar k n = 1` for `k ∈ {0, 1, n - 1, n}`, `k ≤ n` (PROOF-6 lines 1748 to 1752). -/
theorem hStar_eq_one {k n : ℕ} (hkn : k ≤ n) (hk : k = 0 ∨ k = 1 ∨ k = n - 1 ∨ k = n) :
    hStar k n = 1 := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact hStar_zero n
  · exact hStar_one hkn
  · exact hStar_pred n
  · exact hStar_self _

/-- (d) `hStar k n = hStar (n - k) n` for every `k ≤ n` (PROOF-6 lines 1751 to 1752). -/
theorem hStar_symm {k n : ℕ} (hkn : k ≤ n) : hStar k n = hStar (n - k) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.sub_zero, hStar_zero, hStar_self]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [Nat.sub_self, hStar_zero, hStar_self]
  unfold hStar
  rw [if_neg (by omega), if_neg (by omega)]
  exact numerator_symm (by omega) (by omega)

/-! ## (e) Real-rootedness reduces to the reduced rank -/

/-- `p` has only real roots: read over `ℝ`, it splits. This is the `Splits` predicate of this
Mathlib, the same one that `Criterion.real_rooted_of_grid_signs` returns. -/
def realRooted (p : ℤ[X]) : Prop := (p.map (Int.castRingHom ℝ)).Splits

/-- `realRooted p` says that `p` has `natDegree p` real roots, counted with multiplicity. -/
theorem realRooted_iff_card_roots (p : ℤ[X]) :
    realRooted p ↔ Multiset.card (p.map (Int.castRingHom ℝ)).roots = p.natDegree := by
  rw [realRooted, splits_iff_card_roots,
    natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int]

theorem realRooted_one : realRooted 1 := by
  rw [realRooted, Polynomial.map_one]
  exact Splits.one

/-- (e) For `k ≤ n` with `min k (n - k) ≤ 1`, the h*-polynomial is `1`, so it is real-rooted. -/
theorem realRooted_hStar_of_min_le_one {k n : ℕ} (hkn : k ≤ n) (h : min k (n - k) ≤ 1) :
    realRooted (hStar k n) := by
  rw [hStar_eq_one hkn (by omega)]
  exact realRooted_one

/-- For `2 ≤ min k (n - k)`, `hStar k n` is the numerator at the reduced rank `min k (n - k)`. -/
theorem hStar_eq_numerator_min {k n : ℕ} (h : 2 ≤ min k (n - k)) :
    hStar k n = Numerator.numerator (min k (n - k)) n := by
  unfold hStar
  rw [if_neg (by omega)]
  rcases le_total k (n - k) with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle]
    exact numerator_symm (by omega) (by omega)

/-- (e) For `2 ≤ min k (n - k)`: `hStar k n` is real-rooted if and only if the numerator at the
reduced rank `min k (n - k)` is. (The hypothesis forces `k ≤ n`.) -/
theorem realRooted_hStar_iff {k n : ℕ} (h : 2 ≤ min k (n - k)) :
    realRooted (hStar k n) ↔ realRooted (Numerator.numerator (min k (n - k)) n) := by
  rw [hStar_eq_numerator_min h]

/-- (e) **The reduction of chapter 10** (PROOF-6 line 1753). If the numerator is real-rooted for
every `2 ≤ k ≤ n / 2` (written `2 * k ≤ n`), then the h*-polynomial is real-rooted for every
`0 ≤ k ≤ n`. -/
theorem realRooted_hStar_of_reduced
    (h : ∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → realRooted (Numerator.numerator k n))
    {k n : ℕ} (hkn : k ≤ n) : realRooted (hStar k n) := by
  by_cases hm : min k (n - k) ≤ 1
  · exact realRooted_hStar_of_min_le_one hkn hm
  · rw [realRooted_hStar_iff (by omega)]
    exact h _ _ (by omega) (by omega)

/-! ## (f) The exceptional pair `(k, n) = (2, 4)` -/

/-- At `(k, n) = (2, 4)` the h*-polynomial is `(X + 1)^2` (`Numerator.numerator_two_four`). -/
theorem hStar_two_four : hStar 2 4 = (X + 1) ^ 2 := by
  rw [hStar, if_neg (by decide), Numerator.numerator_two_four]
  ring

/-- (f) The h*-polynomial at `(k, n) = (2, 4)` is real-rooted (PROOF-6 lines 1753 to 1754). -/
theorem realRooted_hStar_two_four : realRooted (hStar 2 4) := by
  rw [hStar_two_four, realRooted, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, ← C_1]
  exact (Splits.X_add_C 1).pow 2

/-- (e) and (f) together (PROOF-6 lines 1744 to 1746): real-rootedness of the numerator for every
`2 ≤ k ≤ n / 2` except `(k, n) = (2, 4)` gives real-rootedness of the h*-polynomial for every
`0 ≤ k ≤ n`. -/
theorem realRooted_hStar_of_reduced_except
    (h : ∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      realRooted (Numerator.numerator k n))
    {k n : ℕ} (hkn : k ≤ n) : realRooted (hStar k n) := by
  refine realRooted_hStar_of_reduced (fun k n hk hkn => ?_) hkn
  by_cases he : (k, n) = (2, 4)
  · rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h24 := realRooted_hStar_two_four
    rwa [hStar, if_neg (by decide)] at h24
  · exact h k n hk hkn he

/-! ## Join with `Criterion.real_rooted_of_grid_signs` -/

/-- The criterion of `Criterion.lean`, read as `realRooted`: if the numerator, read over `ℝ`, has
degree `D ≥ 1`, positive leading coefficient, and the signs `(-1)^j S(x j) > 0` at nodes
`0 < x 1 < ... < x (D-1)`, then it is real-rooted. The hypothesis `H(0) > 0` of the criterion is
discharged by `Numerator.numerator_coeff_zero` (`H(0) = 1` for `1 ≤ k ≤ n`). -/
theorem realRooted_numerator_of_grid_signs {k n D : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hdeg : ((Numerator.numerator k n).map (Int.castRingHom ℝ)).natDegree = D) (hD : 1 ≤ D)
    (hlc : 0 < ((Numerator.numerator k n).map (Int.castRingHom ℝ)).leadingCoeff) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Ico 1 D)) (hx1 : 1 < D → 0 < x 1)
    (hS : ∀ j, 1 ≤ j → j < D →
      0 < (-1) ^ j * Criterion.S ((Numerator.numerator k n).map (Int.castRingHom ℝ)) n (x j)) :
    realRooted (Numerator.numerator k n) := by
  have hH0 : 0 < ((Numerator.numerator k n).map (Int.castRingHom ℝ)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, Numerator.numerator_coeff_zero hk hkn]
    norm_num
  exact (real_rooted_of_grid_signs _ D hdeg hD hH0 hlc n x hx hx1 hS).2.2.2.2.1

/-- A worked case for the join: at `(k, n) = (2, 5)` the numerator is `1 + 5 X + 5 X^2`. -/
theorem numerator_two_five : Numerator.numerator 2 5 = 1 + 5 * X + 5 * X ^ 2 := by
  have hE0 : E 2 5 0 = 1 := by decide
  have hE1 : E 2 5 1 = 10 := by decide
  have hE2 : E 2 5 2 = 45 := by decide
  have hE3 : E 2 5 3 = 135 := by decide
  have hE4 : E 2 5 4 = 320 := by decide
  have hpow : ((1 - PowerSeries.X) ^ 5 * PowerSeries.mk (fun t => E 2 5 t) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) *
        ((1 - PowerSeries.X) * PowerSeries.mk (fun t => E 2 5 t))))) := by
    ring
  ext i
  rw [Numerator.numerator, PowerSeries.coeff_trunc, hpow]
  rcases i with _ | _ | _ | _ | _ | i
  · simp [Numerator.coeff_one_sub_X_mul, hE0]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, coeff_X_pow, coeff_X, Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, hE4, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · rw [if_neg (by omega)]
    simp [coeff_X_pow, coeff_X, Polynomial.coeff_one]

/-! ## Each main theorem at concrete numbers -/

-- (a)
example : Numerator.numerator 2 5 = Numerator.numerator 3 5 :=
  numerator_symm (by norm_num) (by norm_num)
example : Numerator.numerator 3 5 = 1 + 5 * X + 5 * X ^ 2 := by
  rw [← numerator_two_five, numerator_symm (k := 2) (n := 5) (by norm_num) (by norm_num)]

-- (b)
example : Numerator.numerator 1 6 = 1 := numerator_one (by norm_num)
example : Numerator.numerator 5 6 = 1 := numerator_pred (n := 6) (by norm_num)
example : Numerator.numerator 1 0 ≠ 1 := by
  rw [numerator_one_zero]
  exact zero_ne_one
example : Numerator.numerator (1 - 1) 1 ≠ 1 := by
  rw [Nat.sub_self, numerator_zero_one]
  exact zero_ne_one

-- (c)
example : dimH 2 4 = 3 := by decide
example : dimH 0 4 = 0 ∧ dimH 4 4 = 0 := by decide
example : (hStar 2 4 : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH 2 4 + 1) * ehrhartSeries 2 4 :=
  hStar_eq (by norm_num)
example : (hStar 0 3 : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH 0 3 + 1) * ehrhartSeries 0 3 :=
  hStar_eq (by norm_num)
example : (hStar 3 3 : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH 3 3 + 1) * ehrhartSeries 3 3 :=
  hStar_eq le_rfl
example : (hStar 0 0 : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH 0 0 + 1) * ehrhartSeries 0 0 :=
  hStar_eq le_rfl
/-- The count series of `Δ(2,4)` at dilation `2`: 19 points, as in `RankTwo.E4_values`. -/
example : PowerSeries.coeff 2 (ehrhartSeries 2 4) = 19 := by
  rw [ehrhartSeries, PowerSeries.coeff_mk, show (capped 4 2 (2 * 2)).card = 19 by decide]
  rfl
example : (hStar 2 5 : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (dimH 2 5 + 1) *
    PowerSeries.mk (fun t =>
      ({b : Fin 5 → ℤ | (fun i => (b i : ℝ)) ∈ (t : ℝ) • hypersimplex 2 5}.ncard : ℤ)) :=
  hStar_eq_latticePoints (by norm_num)
example : (1 + 2 * X + X ^ 2 : ℤ[X]) = hStar 2 4 :=
  hStar_unique (by norm_num) _ (by rw [← Numerator.numerator_two_four, ← hStar_eq (by norm_num),
    hStar, if_neg (by decide)])
example : Module.finrank ℝ (vectorSpan ℝ (hypersimplex 2 5)) = 4 :=
  finrank_vectorSpan (by norm_num) (by norm_num)
example : Module.finrank ℝ (affineSpan ℝ (hypersimplex 1 3)).direction = 2 :=
  finrank_direction_affineSpan (by norm_num) (by norm_num)
example : dimH 2 5 = Module.finrank ℝ (vectorSpan ℝ (hypersimplex 2 5)) :=
  dimH_eq_finrank (by norm_num)
example : dimH 5 5 = Module.finrank ℝ (vectorSpan ℝ (hypersimplex 5 5)) :=
  dimH_eq_finrank le_rfl

-- (d)
example : hStar 0 5 = 1 ∧ hStar 1 5 = 1 ∧ hStar 4 5 = 1 ∧ hStar 5 5 = 1 :=
  ⟨hStar_eq_one (by norm_num) (by norm_num), hStar_eq_one (by norm_num) (by norm_num),
    hStar_eq_one (by norm_num) (by norm_num), hStar_eq_one (by norm_num) (by norm_num)⟩
example : hStar 1 0 = 0 := by rw [hStar, if_neg (by decide), numerator_one_zero]
example : hStar 2 7 = hStar 5 7 := hStar_symm (by norm_num)
example : hStar 3 5 = 1 + 5 * X + 5 * X ^ 2 := by
  rw [hStar_symm (by norm_num), show 5 - 3 = 2 from rfl, hStar, if_neg (by decide),
    numerator_two_five]

-- (e)
example : realRooted (hStar 6 7) := realRooted_hStar_of_min_le_one (by norm_num) (by norm_num)
example : realRooted (hStar 0 7) := realRooted_hStar_of_min_le_one (by norm_num) (by norm_num)
example : realRooted (hStar 5 7) ↔ realRooted (Numerator.numerator 2 7) :=
  realRooted_hStar_iff (k := 5) (n := 7) (by norm_num)
example (h : ∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → realRooted (Numerator.numerator k n)) :
    realRooted (hStar 7 9) :=
  realRooted_hStar_of_reduced h (by norm_num)
example : realRooted (1 + 2 * X + X ^ 2 : ℤ[X]) ↔
    Multiset.card ((1 + 2 * X + X ^ 2 : ℤ[X]).map (Int.castRingHom ℝ)).roots
      = (1 + 2 * X + X ^ 2 : ℤ[X]).natDegree :=
  realRooted_iff_card_roots _

-- (f)
example : realRooted (hStar 2 4) := realRooted_hStar_two_four
example (h : ∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      realRooted (Numerator.numerator k n)) :
    realRooted (hStar 2 4) ∧ realRooted (hStar 4 6) :=
  ⟨realRooted_hStar_of_reduced_except h (by norm_num),
    realRooted_hStar_of_reduced_except h (by norm_num)⟩

-- The join with the criterion, end to end at `(k, n) = (2, 5)` and, by (d), at `(3, 5)`:
-- `H = 1 + 5 X + 5 X^2`, `D = 2`, one node `x 1 = 1/2`, `S(1/2) = H(-1/2)/(3/2)^5 < 0`.
example : realRooted (hStar 2 5) ∧ realRooted (hStar 3 5) := by
  have hH : (Numerator.numerator 2 5).map (Int.castRingHom ℝ) = C 5 * X ^ 2 + C 5 * X + C 1 := by
    rw [numerator_two_five]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rw [C_1, show (C 5 : ℝ[X]) = 5 from C_ofNat 5]
    ring
  have h25 : realRooted (Numerator.numerator 2 5) := by
    refine realRooted_numerator_of_grid_signs (D := 2) (by norm_num) (by norm_num)
      (by rw [hH]; exact natDegree_quadratic (by norm_num)) (by norm_num)
      (by rw [hH, leadingCoeff_quadratic (by norm_num)]; norm_num) (fun _ => 1 / 2)
      (by
        intro a ha b hb hab
        simp only [Set.mem_Ico] at ha hb
        omega)
      (by intro _; norm_num) ?_
    intro j hj1 hj2
    interval_cases j
    rw [hH]
    norm_num [Criterion.S]
  have h2 : hStar 2 5 = Numerator.numerator 2 5 := by rw [hStar, if_neg (by decide)]
  refine ⟨h2 ▸ h25, ?_⟩
  rw [hStar_symm (by norm_num), show 5 - 3 = 2 from rfl, h2]
  exact h25

end Hypersimplex.Reductions

#print axioms Hypersimplex.Reductions.numerator_symm
#print axioms Hypersimplex.Reductions.numerator_one
#print axioms Hypersimplex.Reductions.numerator_pred
#print axioms Hypersimplex.Reductions.numerator_one_zero
#print axioms Hypersimplex.Reductions.numerator_zero_one
#print axioms Hypersimplex.Reductions.coeff_ehrhartSeries
#print axioms Hypersimplex.Reductions.hStar_eq
#print axioms Hypersimplex.Reductions.hStar_eq_latticePoints
#print axioms Hypersimplex.Reductions.hStar_unique
#print axioms Hypersimplex.Reductions.finrank_vectorSpan
#print axioms Hypersimplex.Reductions.finrank_direction_affineSpan
#print axioms Hypersimplex.Reductions.dimH_eq_finrank
#print axioms Hypersimplex.Reductions.hStar_eq_one
#print axioms Hypersimplex.Reductions.hStar_symm
#print axioms Hypersimplex.Reductions.realRooted_iff_card_roots
#print axioms Hypersimplex.Reductions.realRooted_hStar_of_min_le_one
#print axioms Hypersimplex.Reductions.hStar_eq_numerator_min
#print axioms Hypersimplex.Reductions.realRooted_hStar_iff
#print axioms Hypersimplex.Reductions.realRooted_hStar_of_reduced
#print axioms Hypersimplex.Reductions.hStar_two_four
#print axioms Hypersimplex.Reductions.realRooted_hStar_two_four
#print axioms Hypersimplex.Reductions.realRooted_hStar_of_reduced_except
#print axioms Hypersimplex.Reductions.realRooted_numerator_of_grid_signs
#print axioms Hypersimplex.Reductions.numerator_two_five
