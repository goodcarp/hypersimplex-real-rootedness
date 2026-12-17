import Mathlib
import Hypersimplex.Criterion
import Hypersimplex.GridSign
import Hypersimplex.Numerator
import Hypersimplex.FormulaFAll
import Hypersimplex.Reversal

/-!
# Assembly of chapter 1: from the sign condition at the grid to the roots of the numerator

This file joins the earlier files into the statement of chapter 1 of
`PROOF-6.md` (lines 33 to 113) for the actual numerator: if the sign
condition (G) holds at every sine-grid node, then the Ehrhart numerator `H` of the hypersimplex has
exactly `D` distinct negative real roots. It also states the bridge from the interval certificates
(a dominated remainder, on either half of the grid) to (G). Chapter 10, lines 1753 to 1759, is the
same assembly sentence. Notation: `2 ≤ k`, `2k ≤ n`, `c = n/k`, `m = ⌈c⌉` (`ceilM`),
`D = n - m` (`degD`), `H = numH k n` (the numerator of `Numerator.lean` over `ℝ`),
`r_j = gridR k n j`, `x_j = r_j^k` (`node`), `y_j = r_j^(-k) = 1/x_j` (`nodeRev`).

* (a) `grid` (lines 69-73): at every node `1 ≤ j < D`, `jk + n < nk` (so `GridSign.lean` applies)
  and `x_j > 0`; `x` is strictly increasing on `[1, D)`; `D ≥ 2`.
* (b) `grid_sign_link` (lines 50-60 and 94-95): `rootSum k n x_j` (the root expression of (F)) is
  real and equals `S(x_j) = H(-x_j)/(1+x_j)^n`, so `(-1)^j S(x_j) > 0 ↔ (-1)^j Re rootSum > 0`.
* (c) `real_rooted` (lines 75-88 as hypotheses, 110-113): given `natDegree H = D` and
  `leadingCoeff H > 0` (proved by another unit) and `(-1)^j Re rootSum(x_j) > 0` at every node,
  `H` has exactly `D` roots, distinct, negative and simple, splits over `ℝ`, and every complex root
  of `H` is a negative real.
* (d) `grid_sign_of_dominated`, `rootSum_sub_pairF`, `grid_sign_of_mass_lt` (lines 69-72, 97):
  `P = pairF k n j`, the `q = 0` principal pair, is the real number `(-1)^j (2/k)(sin((j+c)π/n)/
  sin(π/k))^n`. If `‖rootSum - P‖ < ‖P‖` the sign holds; `rootSum - P` is the sum of the terms of
  (F) over all `⟨q, v⟩` other than the two principal roots, so "absolute opposing mass below 1"
  (the sum of their moduli below `‖P‖`) suffices.
* (e) `grid_sign_of_dominatedR`, `sideR_sub_pairR`, `grid_sign_of_massR_lt` (lines 61-68,
  93-97): the same with the right side of (R) at `y_j` and its own `q = 0` pair `P_R`
  (`GridSign.grid_reversed_pair_sign`, sign `(-1)^(D+j)`). This needs no degree hypothesis: by
  `Reversal.rhsF_one_div`, the (R) side is `(-1)^D y_j^(-m)` times `rootSum k n x_j`, and
  `dominatedR_iff` shows the (R) test and the (F) test are the same inequality.
  `grid_Srev_sign_of_dominatedR` is the text's own route (lines 94-96), through
  `Reversal.formulaR_of_formulaF`, `FormulaFAll.rootSum_eq` and `Reversal.sign_bridge`: with
  `natDegree H = D`, the (R) side is `Srev(y_j)`, and the certificate gives
  `(-1)^(D-j) Srev(y_j) > 0` and `(-1)^j S(x_j) > 0`.
* (f) `real_rooted_of_dominated`, `real_rooted_of_mass`: (c) with the hypothesis at each node
  given in either form (d) or (e).
* Examples: the pair `(k, n) = (2, 5)` is carried through end to end (`D = 2`, one node,
  `H = 1 + 5x + 5x²`, rank two as in lines 1457-1461): the forward and reversed certificates are
  proved exactly (`cert_two_five`, `certR_two_five`, opposing mass `(25 + 15√5)/64 < 1`), and
  every main theorem is applied with all its hypotheses discharged.

Hypotheses added openly: (c), (f) and `grid_Srev_sign_of_dominatedR` take `natDegree H = D`
(and (c), (f) also `0 < leadingCoeff H`), as the unit specifies; these are the degree facts of
lines 75-88. `H(0) = 1` is not a hypothesis (`Numerator.numerator_eval_zero`). Several theorems
need less than the unit's `2 ≤ k`, `2k ≤ n`, and are stated with what they need.
-/

open Polynomial Finset

namespace Hypersimplex.Assembly

open Hypersimplex

noncomputable section

/-! ## Notation -/

/-- `m = ⌈n/k⌉`. -/
def ceilM (k n : ℕ) : ℕ := ⌈(n : ℝ) / k⌉₊

/-- `D = n - m`, the degree of the numerator and the size of the grid plus one. -/
def degD (k n : ℕ) : ℕ := n - ⌈(n : ℝ) / k⌉₊

/-- The numerator `H(x) = (1-x)^n Σ_t E(t) x^t` of `Numerator.lean`, read over `ℝ`. -/
def numH (k n : ℕ) : ℝ[X] := (Numerator.numerator k n).map (Int.castRingHom ℝ)

/-- The grid node `x_j = r_j^k`, with `r_j = gridR k n j = sin(jπ/n)/sin((j+c)π/n)`. -/
def node (k n j : ℕ) : ℝ := gridR k n j ^ k

/-! ## (a) The grid -/

/-- (a) At every node `1 ≤ j < D`: `j k + n < n k`, the hypothesis of `GridSign.lean`. -/
theorem node_hyp {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < degD k n) :
    j * k + n < n * k :=
  Reversal.node_mul_lt hk hj (by unfold degD at hjD; omega)

/-- (a) At every node `1 ≤ j < D`: `x_j > 0`. -/
theorem node_pos {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < degD k n) :
    0 < node k n j :=
  pow_pos (gridR_pos hj (node_hyp hk hj hjD)) k

/-- (a) The nodes strictly increase on the indices `1 ≤ j < D`. -/
theorem node_strictMonoOn {k n : ℕ} (hk : 0 < k) :
    StrictMonoOn (node k n) (Set.Ico 1 (degD k n)) := by
  intro a ha b hb hab
  have ha' := node_hyp hk ha.1 ha.2
  have hb' := node_hyp hk hb.1 hb.2
  exact pow_lt_pow_left₀ (gridR_lt_of_lt ha.1 hab hb') (gridR_pos ha.1 ha').le (by omega)

/-- (a), bundled with the unit's hypotheses `2 ≤ k`, `2k ≤ n`: `D ≥ 2`, and at every node
`1 ≤ j < D` we have `j k + n < n k` and `x_j > 0`; and `x` is strictly increasing on `[1, D)`. -/
theorem grid {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    2 ≤ degD k n ∧
    (∀ j, 1 ≤ j → j < degD k n → j * k + n < n * k ∧ 0 < node k n j) ∧
    StrictMonoOn (node k n) (Set.Ico 1 (degD k n)) :=
  ⟨(Reversal.D_facts hk hkn).2.2.1,
    fun _ hj hjD => ⟨node_hyp (by omega) hj hjD, node_pos (by omega) hj hjD⟩,
    node_strictMonoOn (by omega)⟩

/-! ## (b) The sign link -/

/-- The series hypothesis of `FormulaFAll.rootSum_eq` holds for the numerator
(`Numerator.series_eq`). -/
theorem series_hyp {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ x : ℝ, 0 < x → x < 1 →
      ∑' t : ℕ, (E k n t : ℝ) * (-x) ^ t = (numH k n).eval (-x) / (1 + x) ^ n :=
  fun _ h0 h1 => (Numerator.series_eq hk hkn h0 h1).2

/-- (b) For every `x > 0` the root expression of (F) is the real number `S(x)` of the numerator. -/
theorem rootSum_eq_S {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx : 0 < x) :
    FormulaFAll.rootSum k n x = ((Criterion.S (numH k n) n x : ℝ) : ℂ) :=
  FormulaFAll.rootSum_eq_S hk hkn _ (series_hyp hk hkn) hx

/-- (b) For every `x > 0` and every `j`: `0 < (-1)^j S(x) ↔ 0 < (-1)^j Re(rootSum k n x)`. -/
theorem sign_link {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < (-1) ^ j * Criterion.S (numH k n) n x ↔
      0 < (-1) ^ j * (FormulaFAll.rootSum k n x).re := by
  rw [rootSum_eq_S hk hkn hx, Complex.ofReal_re]

/-- (b) at the grid, with the unit's hypotheses: at every node `1 ≤ j < D`, the root expression
of (F) at `x_j` is real (imaginary part `0`), equals `S(x_j)`, and
`0 < (-1)^j S(x_j) ↔ 0 < (-1)^j Re(rootSum k n x_j)`. -/
theorem grid_sign_link {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < degD k n) :
    (FormulaFAll.rootSum k n (node k n j)).im = 0 ∧
    FormulaFAll.rootSum k n (node k n j) = ((Criterion.S (numH k n) n (node k n j) : ℝ) : ℂ) ∧
    (0 < (-1) ^ j * Criterion.S (numH k n) n (node k n j) ↔
      0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re) := by
  have hx := node_pos (by omega) hj hjD
  have h := rootSum_eq_S (k := k) (n := n) (by omega) (by omega) hx
  exact ⟨by rw [h, Complex.ofReal_im], h, sign_link (by omega) (by omega) hx j⟩

/-! ## (c) The main theorem -/

/-- `H(0) = 1 > 0` over `ℝ`. -/
theorem numH_eval_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (numH k n).eval 0 = 1 := by
  rw [numH, eval_zero_map, Numerator.numerator_eval_zero hk hkn, map_one]

/-- **(c) Main theorem, conditional on the degree facts.** Let `2 ≤ k`, `2k ≤ n`,
`D = n - ⌈n/k⌉`, `H` the numerator over `ℝ`, and assume `natDegree H = D` and
`0 < leadingCoeff H` (proved by another unit). If at every node `1 ≤ j < D`
`0 < (-1)^j Re(rootSum k n x_j)`, then `H` has exactly `D` roots; they are distinct, negative and
simple; `H` splits over `ℝ`; its complex roots are its real roots; and every complex root of `H`
is a negative real. -/
theorem real_rooted {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hdeg : (numH k n).natDegree = degD k n) (hlc : 0 < (numH k n).leadingCoeff)
    (hG : ∀ j, 1 ≤ j → j < degD k n →
      0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re) :
    Multiset.card (numH k n).roots = degD k n ∧
      (numH k n).roots.Nodup ∧
      (∀ r ∈ (numH k n).roots, r < 0) ∧
      (∀ r ∈ (numH k n).roots, (numH k n).rootMultiplicity r = 1) ∧
      (numH k n).Splits ∧
      ((numH k n).map (algebraMap ℝ ℂ)).roots = (numH k n).roots.map (algebraMap ℝ ℂ) ∧
      (∀ w : ℂ, ((numH k n).map (algebraMap ℝ ℂ)).IsRoot w →
        ∃ r : ℝ, r < 0 ∧ (numH k n).IsRoot r ∧ w = r) := by
  obtain ⟨hD2, hnode, hmono⟩ := grid hk hkn
  refine real_rooted_of_grid_signs (numH k n) (degD k n) hdeg (by omega)
    (by rw [numH_eval_zero (by omega) (by omega)]; norm_num) hlc n (node k n) hmono
    (fun h => (hnode 1 le_rfl h).2) ?_
  intro j hj hjD
  exact (grid_sign_link hk hkn hj hjD).2.2.mpr (hG j hj hjD)

/-! ## (d) Dominated remainder, forward orientation -/

/-- A complex number `R` closer to a real number `a` than `‖a‖` has real part of the sign of `a`:
`‖R - a‖ < ‖a‖ → 0 < a · Re R`. -/
theorem pos_mul_re_of_norm_sub_lt {R : ℂ} {a : ℝ} (h : ‖R - (a : ℂ)‖ < ‖(a : ℂ)‖) :
    0 < a * R.re := by
  have h1 : |(R - (a : ℂ)).re| ≤ ‖R - (a : ℂ)‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_of_neg ha] at h
    have h2 : R.re - a < -a := lt_of_le_of_lt (le_abs_self _) (h1.trans_lt h)
    exact mul_pos_of_neg_of_neg ha (by linarith)
  · subst ha
    have := norm_nonneg (R - ((0 : ℝ) : ℂ))
    rw [abs_zero] at h
    linarith
  · rw [abs_of_pos ha] at h
    have h2 : -(R.re - a) < a := lt_of_le_of_lt (neg_le_abs _) (h1.trans_lt h)
    exact mul_pos ha (by linarith)

/-- The `q = 0` principal pair of (F) at `x_j = r_j^k`, written character for character as the left
side of `GridSign.grid_principal_pair`:
`(1/k) [(1 - r_j e^{iπ/k})^{-n} + (1 - r_j e^{-iπ/k})^{-n}]`. -/
def pairF (k n j : ℕ) : ℂ :=
  (1 / (k : ℂ)) *
    ((((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)) ^ n)⁻¹ +
      (((1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I))) ^ n)⁻¹)

/-- The modulus of the principal pair, `(2/k) (sin((j+c)π/n)/sin(π/k))^n`. -/
def pairMass (k n j : ℕ) : ℝ :=
  2 / k * (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n

theorem pairMass_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) : 0 < pairMass k n j := by
  have h := grid_ratio_pos hj hjk
  have hk : (0 : ℝ) < k := by exact_mod_cast (grid_pos_of hjk).1
  unfold pairMass
  positivity

/-- The principal pair is the real number `(-1)^j (2/k) (sin((j+c)π/n)/sin(π/k))^n`
(`GridSign.grid_principal_pair`). -/
theorem pairF_eq {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    pairF k n j = (((-1) ^ j * pairMass k n j : ℝ) : ℂ) := by
  rw [pairF, grid_principal_pair hj hjk, pairMass]
  push_cast
  ring

/-- `‖P‖ = (2/k) (sin((j+c)π/n)/sin(π/k))^n`. -/
theorem norm_pairF {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ‖pairF k n j‖ = pairMass k n j := by
  rw [pairF_eq hj hjk, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (pairMass_pos hj hjk)]

/-- (d), abstract form: any complex number `R` with `‖R - P‖ < ‖P‖`, `P` the principal pair at a
grid point, has `0 < (-1)^j Re R`. -/
theorem sign_of_near_pairF {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) {R : ℂ}
    (h : ‖R - pairF k n j‖ < ‖pairF k n j‖) : 0 < (-1) ^ j * R.re := by
  rw [pairF_eq hj hjk] at h
  have h1 := pos_mul_re_of_norm_sub_lt h
  have hA := pairMass_pos hj hjk
  have e : (-1 : ℝ) ^ j * pairMass k n j * R.re = pairMass k n j * ((-1) ^ j * R.re) := by ring
  rw [e] at h1
  exact (mul_pos_iff_of_pos_left hA).mp h1

/-- **(d) Dominated remainder.** At a node `1 ≤ j < D`, if the root expression of (F) at `x_j`
differs from its `q = 0` principal pair `P` by less than `‖P‖`, then `0 < (-1)^j Re(rootSum)`,
which is the hypothesis of the main theorem at `j`. -/
theorem grid_sign_of_dominated {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < degD k n)
    (h : ‖FormulaFAll.rootSum k n (node k n j) - pairF k n j‖ < ‖pairF k n j‖) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re :=
  sign_of_near_pairF hj (node_hyp hk hj hjD) h

/-! ### The remainder as the sum of the other terms of (F) -/

/-- The index set of formula (F) at `x`: the pairs `⟨q, v⟩` with `q < k` and `v^(k-q) = -x`. -/
def idxF (k : ℕ) (x : ℝ) : Finset (Σ _ : ℕ, ℂ) :=
  (range k).sigma fun q => nthRootsFinset (k - q) (-(x : ℂ))

/-- The term of (F) at `⟨q, v⟩`: `(-1)^q C(n,q)/(k-q) · v^q/(1-v)^n`. -/
def termF (k n : ℕ) (p : Σ _ : ℕ, ℂ) : ℂ :=
  (-1 : ℂ) ^ p.1 * (n.choose p.1 : ℂ) / ((k - p.1 : ℕ) : ℂ) * (p.2 ^ p.1 / (1 - p.2) ^ n)

/-- The root expression of (F) is the sum of its terms. -/
theorem rootSum_eq_sum (k n : ℕ) (x : ℝ) :
    FormulaFAll.rootSum k n x = ∑ p ∈ idxF k x, termF k n p := by
  rw [idxF, Finset.sum_sigma, FormulaFAll.rootSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  rfl

/-- The principal root `r_j e^{iπ/k}`. -/
def vPlus (k n j : ℕ) : ℂ := (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)

/-- The principal root `r_j e^{-iπ/k}`. -/
def vMinus (k n j : ℕ) : ℂ :=
  (gridR k n j : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I))

/-- The two principal indices `⟨0, r_j e^{iπ/k}⟩`, `⟨0, r_j e^{-iπ/k}⟩` of (F) at `x_j`. -/
def principalF (k n j : ℕ) : Finset (Σ _ : ℕ, ℂ) := {⟨0, vPlus k n j⟩, ⟨0, vMinus k n j⟩}

/-- Two conjugate points `ρ e^{±iθ}` with `ρ > 0`, `0 < θ < π` are distinct. -/
theorem ne_conj {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠
      (ρ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
  intro h
  have h1 := congrArg Complex.im h
  rw [exp_mul_I_eq, exp_neg_mul_I_eq] at h1
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re,
    Complex.I_im] at h1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  nlinarith [mul_pos hρ hs]

theorem pi_div_lt_pi {k : ℕ} (hk : 2 ≤ k) : 0 < Real.pi / k ∧ Real.pi / k < Real.pi := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem vPlus_ne_vMinus {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    vPlus k n j ≠ vMinus k n j :=
  ne_conj (gridR_pos hj hjk) (pi_div_lt_pi hk).1 (pi_div_lt_pi hk).2

theorem principalF_subset {k n j : ℕ} (hk : 2 ≤ k) (hjk : j * k + n < n * k) :
    principalF k n j ⊆ idxF k (node k n j) := by
  have hr := grid_roots (k := k) (n := n) (j := j) hjk
  intro p hp
  rw [principalF, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [idxF, Finset.mem_sigma, Finset.mem_range]
  rcases hp with rfl | rfl <;> dsimp only
  · refine ⟨by omega, ?_⟩
    rw [Nat.sub_zero, mem_nthRootsFinset (by omega), vPlus, hr.1, node]
  · refine ⟨by omega, ?_⟩
    rw [Nat.sub_zero, mem_nthRootsFinset (by omega), vMinus, hr.2, node]

/-- The two principal terms of (F) add up to the principal pair `P`. -/
theorem sum_principalF {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ∑ p ∈ principalF k n j, termF k n p = pairF k n j := by
  have hne : (⟨0, vPlus k n j⟩ : Σ _ : ℕ, ℂ) ≠ ⟨0, vMinus k n j⟩ := by
    intro h
    exact vPlus_ne_vMinus hk hj hjk (by simpa using h)
  rw [principalF, Finset.sum_pair hne, termF, termF, pairF, vPlus, vMinus]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, one_div]
  ring

/-- **(d), the remainder written out.** At a grid point, `rootSum - P` is the sum of the terms of
(F) over all indices `⟨q, v⟩` other than the two principal roots `⟨0, r_j e^{±iπ/k}⟩`. -/
theorem rootSum_sub_pairF {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    FormulaFAll.rootSum k n (node k n j) - pairF k n j =
      ∑ p ∈ idxF k (node k n j) \ principalF k n j, termF k n p := by
  rw [rootSum_eq_sum, ← Finset.sum_sdiff (principalF_subset hk hjk),
    sum_principalF hk hj hjk]
  ring

/-- **(d), certificate form.** At a node `1 ≤ j < D`, if the sum of the moduli of all terms of (F)
at `x_j` other than the two principal roots is below `‖P‖` (absolute opposing mass below `1`), then
`0 < (-1)^j Re(rootSum k n x_j)`. -/
theorem grid_sign_of_mass_lt {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjD : j < degD k n)
    (h : ∑ p ∈ idxF k (node k n j) \ principalF k n j, ‖termF k n p‖ < ‖pairF k n j‖) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  have hjk := node_hyp (by omega) hj hjD
  apply sign_of_near_pairF hj hjk
  rw [rootSum_sub_pairF hk hj hjk]
  exact lt_of_le_of_lt (norm_sum_le _ _) h

/-- (d), certificate form, as a ratio: opposing mass divided by
`‖P‖ = (2/k)(sin((j+c)π/n)/sin(π/k))^n` below `1`. -/
theorem grid_sign_of_ratio_lt {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjD : j < degD k n)
    (h : (∑ p ∈ idxF k (node k n j) \ principalF k n j, ‖termF k n p‖) / pairMass k n j < 1) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  have hjk := node_hyp (by omega) hj hjD
  apply grid_sign_of_mass_lt hk hj hjD
  rw [norm_pairF hj hjk]
  rwa [div_lt_one (pairMass_pos hj hjk)] at h

/-! ## (e) The reversed half -/

/-- `y_j = r_j^(-k)`, the argument of formula (R) that corresponds to `x_j`: `1/y_j = x_j`. -/
def nodeRev (k n j : ℕ) : ℝ := (gridR k n j)⁻¹ ^ k

theorem one_div_nodeRev (k n j : ℕ) : 1 / nodeRev k n j = node k n j := by
  rw [nodeRev, node, inv_pow, one_div, inv_inv]

theorem one_div_node (k n j : ℕ) : 1 / node k n j = nodeRev k n j := by
  rw [← one_div_nodeRev, one_div_one_div]

theorem nodeRev_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) : 0 < nodeRev k n j :=
  pow_pos (inv_pos.mpr (gridR_pos hj hjk)) k

/-- The right side of formula (R) at `y`, with its prefactor:
`(-1)^(D+n) y^(-m) Σ_q (-1)^q C(n,q)/(k-q) Σ_{v^(k-q) = -y} v^(n-q)/(1-v)^n`. -/
def sideR (k n D m : ℕ) (y : ℝ) : ℂ :=
  (-1 : ℂ) ^ (D + n) * (((y ^ m)⁻¹ : ℝ) : ℂ) * Reversal.sumR k n y

/-- The `q = 0` principal pair of (R) at `y_j = r_j^(-k)` with its prefactor, written character
for character as the left side of `GridSign.grid_reversed_pair_sign`. -/
def pairR (k n D m j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (D + n) * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k : ℝ)) *
    ((((gridR k n j)⁻¹ : ℝ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I))) ^ n /
        ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) *
          Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I))) ^ n +
      (((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)) ^ n /
        ((1 : ℂ) - ((gridR k n j)⁻¹ : ℝ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)) ^ n)

/-- The modulus of the (R) pair: `2 (y_j^m)⁻¹/k · (sin((j+c)π/n)/sin(π/k))^n`. -/
def pairMassR (k n m j : ℕ) : ℝ :=
  2 * ((((gridR k n j)⁻¹ ^ k) ^ m)⁻¹ / k) *
    (Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) / Real.sin (Real.pi / k)) ^ n

theorem pairMassR_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    0 < pairMassR k n m j :=
  (grid_reversed_pair_sign hj hjk D m).2

/-- The (R) pair is the real number `(-1)^(D+j)` times its modulus
(`GridSign.grid_reversed_pair_sign`). -/
theorem pairR_eq {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    pairR k n D m j = (((-1) ^ (D + j) * pairMassR k n m j : ℝ) : ℂ) := by
  rw [pairR, (grid_reversed_pair_sign hj hjk D m).1, pairMassR]
  push_cast
  ring

theorem norm_pairR {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    ‖pairR k n D m j‖ = pairMassR k n m j := by
  rw [pairR_eq hj hjk, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (pairMassR_pos hj hjk D m)]

/-- The (R) side at `y` is `(-1)^D y^(-m)` times the root expression of (F) at `1/y`
(`Reversal.rhsF_one_div`; `Reversal.rhsF` and `FormulaFAll.rootSum` have the same body). -/
theorem sideR_eq {k n D m : ℕ} (hkn : k ≤ n) {y : ℝ} (hy : 0 < y) :
    sideR k n D m y =
      (((-1) ^ D * (y ^ m)⁻¹ : ℝ) : ℂ) * FormulaFAll.rootSum k n (1 / y) := by
  have h : FormulaFAll.rootSum k n (1 / y) = (-1) ^ n * Reversal.sumR k n y :=
    Reversal.rhsF_one_div hkn hy
  rw [sideR, h, pow_add]
  push_cast
  ring

/-- (e), general prefactor: for any naturals `D`, `m`, if the (R) side at `y_j` is within
`‖P_R‖` of its principal pair `P_R`, then `0 < (-1)^j Re(rootSum k n x_j)`. (The prefactor
`(-1)^(D+n) y^(-m)` is common to both, so its exact value plays no role in the sign.) -/
theorem sign_of_near_pairR {k n j : ℕ} (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D m : ℕ) (h : ‖sideR k n D m (nodeRev k n j) - pairR k n D m j‖ < ‖pairR k n D m j‖) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  have hy := nodeRev_pos hj hjk
  have hA := pairMassR_pos hj hjk D m
  rw [pairR_eq hj hjk] at h
  have h1 := pos_mul_re_of_norm_sub_lt h
  rw [sideR_eq hkn hy, Complex.re_ofReal_mul, one_div_nodeRev] at h1
  have hym : 0 < (nodeRev k n j ^ m)⁻¹ := inv_pos.mpr (pow_pos hy m)
  have hsq : ((-1 : ℝ) ^ D) * (-1) ^ D = 1 := by rw [← mul_pow]; norm_num
  have e : (-1 : ℝ) ^ (D + j) * pairMassR k n m j *
      ((-1) ^ D * (nodeRev k n j ^ m)⁻¹ * (FormulaFAll.rootSum k n (node k n j)).re) =
      (pairMassR k n m j * (nodeRev k n j ^ m)⁻¹) *
        ((-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re) := by
    rw [pow_add]
    linear_combination (pairMassR k n m j * (nodeRev k n j ^ m)⁻¹ * (-1) ^ j *
      (FormulaFAll.rootSum k n (node k n j)).re) * hsq
  rw [e] at h1
  exact (mul_pos_iff_of_pos_left (mul_pos hA hym)).mp h1

/-- The (R) pair is the (F) pair times the real number `(-1)^D y_j^(-m)`. -/
theorem pairR_eq_mul {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    pairR k n D m j = (((-1) ^ D * (nodeRev k n j ^ m)⁻¹ : ℝ) : ℂ) * pairF k n j := by
  rw [pairR_eq hj hjk, pairF_eq hj hjk, pairMassR, pairMass, nodeRev]
  push_cast
  ring

/-- The (R)-side test is the (F)-side test rescaled: `sideR - P_R = a (rootSum - P)` and
`P_R = a P` with the real number `a = (-1)^D y_j^(-m) ≠ 0`, so the two inequalities are
equivalent, for any `D`, `m`. -/
theorem dominatedR_iff {k n j : ℕ} (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D m : ℕ) :
    ‖sideR k n D m (nodeRev k n j) - pairR k n D m j‖ < ‖pairR k n D m j‖ ↔
      ‖FormulaFAll.rootSum k n (node k n j) - pairF k n j‖ < ‖pairF k n j‖ := by
  have hy := nodeRev_pos hj hjk
  have hS := sideR_eq (D := D) (m := m) hkn hy
  rw [one_div_nodeRev] at hS
  have ha : 0 < ‖((((-1) ^ D * (nodeRev k n j ^ m)⁻¹ : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_pos.mpr (inv_pos.mpr (pow_pos hy m)).ne'
  rw [pairR_eq_mul hj hjk, hS, ← mul_sub, norm_mul, norm_mul, mul_lt_mul_iff_right₀ ha]

/-- **(e) The reversed half.** At a node `1 ≤ j < D` (with `m = ⌈n/k⌉`, `D = n - m`), if the
right side of (R) at `y_j = 1/x_j` differs from its `q = 0` principal pair `P_R` by less than
`‖P_R‖`, then `0 < (-1)^j Re(rootSum k n x_j)`. -/
theorem grid_sign_of_dominatedR {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < degD k n)
    (h : ‖sideR k n (degD k n) (ceilM k n) (nodeRev k n j) - pairR k n (degD k n) (ceilM k n) j‖ <
      ‖pairR k n (degD k n) (ceilM k n) j‖) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re :=
  sign_of_near_pairR (by omega) hj (node_hyp (by omega) hj hjD) _ _ h

/-- **(e) through `Srev`, in the text's form (lines 94-96).** With the degree fact
`natDegree H = D`: the (R) side at `y_j` is the real number `Srev(y_j)` (formula (R), from
`Reversal.formulaR_of_formulaF` and `FormulaFAll.rootSum_eq`); if it is within `‖P_R‖` of `P_R`,
then `0 < (-1)^(D-j) Srev(y_j)`, and by `Reversal.sign_bridge`, `0 < (-1)^j S(x_j)`. -/
theorem grid_Srev_sign_of_dominatedR {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hdeg : (numH k n).natDegree = degD k n) (hj : 1 ≤ j) (hjD : j < degD k n)
    (h : ‖sideR k n (degD k n) (ceilM k n) (nodeRev k n j) - pairR k n (degD k n) (ceilM k n) j‖ <
      ‖pairR k n (degD k n) (ceilM k n) j‖) :
    sideR k n (degD k n) (ceilM k n) (nodeRev k n j) =
        ((Criterion.S (numH k n).reverse n (nodeRev k n j) : ℝ) : ℂ) ∧
      0 < (-1) ^ (degD k n - j) * Criterion.S (numH k n).reverse n (nodeRev k n j) ∧
      0 < (-1) ^ j * Criterion.S (numH k n) n (node k n j) := by
  have hjk := node_hyp (by omega) hj hjD
  have hy := nodeRev_pos hj hjk
  have hx := node_pos (by omega) hj hjD
  have hDm : degD k n + ceilM k n = n := (Reversal.D_facts hk hkn).2.2.2.2.1
  -- formula (F) at `1/y_j = x_j` (every `x > 0`), in the form `formulaR_of_formulaF` asks for
  have hF : (Criterion.S (numH k n) n (1 / nodeRev k n j) : ℂ) =
      Reversal.rhsF k n (1 / nodeRev k n j) :=
    (rootSum_eq_S (by omega) (by omega) (by positivity)).symm
  have hR := Reversal.formulaR_of_formulaF hdeg hDm (by omega) hy hF
  have hside : sideR k n (degD k n) (ceilM k n) (nodeRev k n j) =
      ((Criterion.S (numH k n).reverse n (nodeRev k n j) : ℝ) : ℂ) := by
    rw [hR, sideR]
  have hA := pairMassR_pos hj hjk (degD k n) (ceilM k n)
  rw [pairR_eq hj hjk, hside] at h
  have h1 := pos_mul_re_of_norm_sub_lt h
  rw [Complex.ofReal_re] at h1
  have e : (-1 : ℝ) ^ (degD k n + j) * pairMassR k n (ceilM k n) j *
      Criterion.S (numH k n).reverse n (nodeRev k n j) =
      pairMassR k n (ceilM k n) j *
        ((-1) ^ (degD k n - j) * Criterion.S (numH k n).reverse n (nodeRev k n j)) := by
    rw [neg_one_pow_sub_eq_add hjD.le]
    ring
  rw [e] at h1
  have h2 := (mul_pos_iff_of_pos_left hA).mp h1
  refine ⟨hside, h2, ?_⟩
  rw [← one_div_node] at h2
  exact (Reversal.sign_bridge hdeg hjD.le hx).mp h2

/-! ### The (R) remainder as the sum of the other terms of (R) -/

/-- The term of (R) at `⟨q, v⟩` with its prefactor:
`(-1)^(D+n) y^(-m) · (-1)^q C(n,q)/(k-q) · v^(n-q)/(1-v)^n`. -/
def termR (k n D m : ℕ) (y : ℝ) (p : Σ _ : ℕ, ℂ) : ℂ :=
  (-1 : ℂ) ^ (D + n) * (((y ^ m)⁻¹ : ℝ) : ℂ) *
    ((-1 : ℂ) ^ p.1 * (n.choose p.1 : ℂ) / ((k - p.1 : ℕ) : ℂ) * (p.2 ^ (n - p.1) / (1 - p.2) ^ n))

/-- The (R) side is the sum of its terms over the same index set as (F). -/
theorem sideR_eq_sum (k n D m : ℕ) (y : ℝ) :
    sideR k n D m y = ∑ p ∈ idxF k y, termR k n D m y p := by
  rw [sideR, Reversal.sumR, idxF, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  rfl

/-- The principal root `r_j^(-1) e^{-iπ/k}` of (R). -/
def wMinus (k n j : ℕ) : ℂ :=
  (((gridR k n j)⁻¹ : ℝ) : ℂ) * Complex.exp (-(((Real.pi / k : ℝ) : ℂ) * Complex.I))

/-- The principal root `r_j^(-1) e^{iπ/k}` of (R). -/
def wPlus (k n j : ℕ) : ℂ :=
  (((gridR k n j)⁻¹ : ℝ) : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)

/-- The two principal indices of (R) at `y_j`. -/
def principalR (k n j : ℕ) : Finset (Σ _ : ℕ, ℂ) := {⟨0, wMinus k n j⟩, ⟨0, wPlus k n j⟩}

theorem principalR_subset {k n j : ℕ} (hk : 2 ≤ k) (hjk : j * k + n < n * k) :
    principalR k n j ⊆ idxF k (nodeRev k n j) := by
  have hr := grid_reversed_roots (k := k) (n := n) (j := j) hjk
  intro p hp
  rw [principalR, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [idxF, Finset.mem_sigma, Finset.mem_range]
  rcases hp with rfl | rfl <;> dsimp only
  · refine ⟨by omega, ?_⟩
    rw [Nat.sub_zero, mem_nthRootsFinset (by omega), wMinus, hr.2, nodeRev]
  · refine ⟨by omega, ?_⟩
    rw [Nat.sub_zero, mem_nthRootsFinset (by omega), wPlus, hr.1, nodeRev]

theorem sum_principalR {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D m : ℕ) :
    ∑ p ∈ principalR k n j, termR k n D m (nodeRev k n j) p = pairR k n D m j := by
  have hne : (⟨0, wMinus k n j⟩ : Σ _ : ℕ, ℂ) ≠ ⟨0, wPlus k n j⟩ := by
    intro h
    have h' : wMinus k n j = wPlus k n j := by simpa using h
    exact ne_conj (inv_pos.mpr (gridR_pos hj hjk)) (pi_div_lt_pi hk).1 (pi_div_lt_pi hk).2 h'.symm
  rw [principalR, Finset.sum_pair hne, termR, termR, pairR, wMinus, wPlus, nodeRev]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
  push_cast
  ring

/-- **(e), the remainder written out.** `sideR - P_R` is the sum of the terms of (R) at `y_j`
over all indices other than the two principal roots `⟨0, r_j^(-1) e^{∓iπ/k}⟩`. -/
theorem sideR_sub_pairR {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D m : ℕ) :
    sideR k n D m (nodeRev k n j) - pairR k n D m j =
      ∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j, termR k n D m (nodeRev k n j) p := by
  rw [sideR_eq_sum, ← Finset.sum_sdiff (principalR_subset hk hjk), sum_principalR hk hj hjk]
  ring

/-- **(e), certificate form.** At a node `1 ≤ j < D`, if the moduli of all terms of (R) at `y_j`
other than the two principal roots add up to less than `‖P_R‖`, then
`0 < (-1)^j Re(rootSum k n x_j)`. -/
theorem grid_sign_of_massR_lt {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < degD k n)
    (h : ∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j,
        ‖termR k n (degD k n) (ceilM k n) (nodeRev k n j) p‖ <
      ‖pairR k n (degD k n) (ceilM k n) j‖) :
    0 < (-1) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  have hjk := node_hyp (by omega) hj hjD
  apply grid_sign_of_dominatedR hk hkn hj hjD
  rw [sideR_sub_pairR hk hj hjk]
  exact lt_of_le_of_lt (norm_sum_le _ _) h

/-! ## (f) The main theorem with certificates of either orientation -/

/-- **(f) Corollary.** Let `2 ≤ k`, `2k ≤ n`, and assume the degree facts `natDegree H = D`,
`0 < leadingCoeff H`. If at every node `1 ≤ j < D` either the (F) root expression at `x_j` is within
`‖P‖` of its principal pair `P`, or the (R) side at `y_j = 1/x_j` is within `‖P_R‖` of its
principal pair `P_R`, then `H` has exactly `D` roots, distinct, negative and simple, splits over
`ℝ`, and every complex root is a negative real. -/
theorem real_rooted_of_dominated {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hdeg : (numH k n).natDegree = degD k n) (hlc : 0 < (numH k n).leadingCoeff)
    (hcert : ∀ j, 1 ≤ j → j < degD k n →
      ‖FormulaFAll.rootSum k n (node k n j) - pairF k n j‖ < ‖pairF k n j‖ ∨
      ‖sideR k n (degD k n) (ceilM k n) (nodeRev k n j) - pairR k n (degD k n) (ceilM k n) j‖ <
        ‖pairR k n (degD k n) (ceilM k n) j‖) :
    Multiset.card (numH k n).roots = degD k n ∧
      (numH k n).roots.Nodup ∧
      (∀ r ∈ (numH k n).roots, r < 0) ∧
      (∀ r ∈ (numH k n).roots, (numH k n).rootMultiplicity r = 1) ∧
      (numH k n).Splits ∧
      ((numH k n).map (algebraMap ℝ ℂ)).roots = (numH k n).roots.map (algebraMap ℝ ℂ) ∧
      (∀ w : ℂ, ((numH k n).map (algebraMap ℝ ℂ)).IsRoot w →
        ∃ r : ℝ, r < 0 ∧ (numH k n).IsRoot r ∧ w = r) := by
  refine real_rooted hk hkn hdeg hlc fun j hj hjD => ?_
  rcases hcert j hj hjD with h | h
  · exact grid_sign_of_dominated (by omega) hj hjD h
  · exact grid_sign_of_dominatedR hk hkn hj hjD h

/-- **(f) Corollary, certificate form.** The same with the hypothesis at each node given as an
absolute opposing mass below `1`: the moduli of the non-principal terms of (F) at `x_j` add up to
less than `‖P‖`, or those of (R) at `y_j` add up to less than `‖P_R‖`. -/
theorem real_rooted_of_mass {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hdeg : (numH k n).natDegree = degD k n) (hlc : 0 < (numH k n).leadingCoeff)
    (hcert : ∀ j, 1 ≤ j → j < degD k n →
      ∑ p ∈ idxF k (node k n j) \ principalF k n j, ‖termF k n p‖ < ‖pairF k n j‖ ∨
      ∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j,
          ‖termR k n (degD k n) (ceilM k n) (nodeRev k n j) p‖ <
        ‖pairR k n (degD k n) (ceilM k n) j‖) :
    Multiset.card (numH k n).roots = degD k n ∧
      (numH k n).roots.Nodup ∧
      (∀ r ∈ (numH k n).roots, r < 0) ∧
      (∀ r ∈ (numH k n).roots, (numH k n).rootMultiplicity r = 1) ∧
      (numH k n).Splits ∧
      ((numH k n).map (algebraMap ℝ ℂ)).roots = (numH k n).roots.map (algebraMap ℝ ℂ) ∧
      (∀ w : ℂ, ((numH k n).map (algebraMap ℝ ℂ)).IsRoot w →
        ∃ r : ℝ, r < 0 ∧ (numH k n).IsRoot r ∧ w = r) := by
  refine real_rooted hk hkn hdeg hlc fun j hj hjD => ?_
  rcases hcert j hj hjD with h | h
  · exact grid_sign_of_mass_lt hk hj hjD h
  · exact grid_sign_of_massR_lt hk hkn hj hjD h

/-! ## Non-vacuity: the pair `(k, n) = (2, 5)` carried through end to end

At `(k, n) = (2, 5)`: `m = 3`, `D = 2`, one node `j = 1`, `r_1 = tan(π/5)`, `x_1 = tan²(π/5)`, and
`H = 1 + 5x + 5x²`. The only non-principal term of (F) at `x_1` is the `q = 1` term `5x/(1+x)^5`,
and the principal pair has modulus `cos(π/5)^5`; with `cos(π/5) = (1+√5)/4` the opposing mass is
`(25 + 15√5)/64 ≈ 0.915 < 1`. This discharges every hypothesis of (c), (d), (e), (f) at a real
node. -/

section Examples

/-- At rank two, once the two roots `a ≠ b` of `v^2 = -y` are removed, the only index of (F) or
(R) left is `⟨1, -y⟩` (the section `q = 1`). -/
theorem idxF_two_sdiff {y : ℝ} (hy : 0 < y) {a b : ℂ} (hab : a ≠ b) (ha : a ^ 2 = -(y : ℂ))
    (hb : b ^ 2 = -(y : ℂ)) :
    idxF 2 y \ {⟨0, a⟩, ⟨0, b⟩} = {⟨1, -(y : ℂ)⟩} := by
  have hy0 : (-(y : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hy.ne')
  have hroots : nthRootsFinset 2 (-(y : ℂ)) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [mem_nthRootsFinset (by norm_num)]
      rcases hv with rfl | rfl
      · exact ha
      · exact hb
    · rw [card_nthRootsFinset_of_ne_zero (by norm_num) hy0, Finset.card_pair hab]
  ext ⟨q, v⟩
  simp only [Finset.mem_sdiff, idxF, Finset.mem_sigma, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hq, hv⟩, hnot⟩
    interval_cases q
    · exfalso
      rw [Nat.sub_zero, hroots, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hnot (Or.inl rfl)
      · exact hnot (Or.inr rfl)
    · simp only [show (2 : ℕ) - 1 = 1 from rfl, FormulaFAll.nthRootsFinset_one_eq,
        Finset.mem_singleton] at hv
      rw [hv]
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    rw [heq_iff_eq] at h2
    subst h2
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · simp only [show (2 : ℕ) - 1 = 1 from rfl, FormulaFAll.nthRootsFinset_one_eq,
        Finset.mem_singleton]
    · rintro (h | h) <;> exact absurd (Sigma.mk.inj_iff.mp h).1 (by norm_num)

/-- At `(k, n) = (2, 5)` the numerator is `1 + 5X + 5X²`. -/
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
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · simp [Numerator.coeff_one_sub_X_mul, hE0, hE1, hE2, hE3, hE4, coeff_X_pow, coeff_X,
      Polynomial.coeff_one]
  · rw [if_neg (by omega)]
    simp [coeff_X_pow, coeff_X, Polynomial.coeff_one]

theorem numH_two_five : numH 2 5 = C 5 * X ^ 2 + C 5 * X + C 1 := by
  rw [numH, numerator_two_five, Polynomial.map_add, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, show (C 5 : ℝ[X]) = 5 from map_ofNat C 5,
    show (C 1 : ℝ[X]) = 1 from map_one C]
  ring

theorem ceil_five_halves : ⌈((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem degD_two_five : degD 2 5 = 2 := by rw [degD, ceil_five_halves]

theorem ceilM_two_five : ceilM 2 5 = 3 := ceil_five_halves

theorem hjk_two_five : 1 * 2 + 5 < 5 * 2 := by norm_num

theorem hjD_two_five : 1 < degD 2 5 := by rw [degD_two_five]; norm_num

theorem node_two_five : node 2 5 1 = Real.tan (Real.pi / 5) ^ 2 := by
  rw [node, (rank_two_pair (n := 5) (j := 1) le_rfl (by norm_num)).1]
  norm_num

theorem pairF_two_five : pairF 2 5 1 = (-1) ^ 1 * ((Real.cos (Real.pi / 5) ^ 5 : ℝ) : ℂ) := by
  rw [pairF, (rank_two_pair (n := 5) (j := 1) le_rfl (by norm_num)).2]
  norm_num

theorem norm_pairF_two_five : ‖pairF 2 5 1‖ = Real.cos (Real.pi / 5) ^ 5 := by
  have hc : 0 < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]; positivity
  rw [pairF_two_five, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (pow_pos hc 5)]

/-- The rank-two `q = 1` term of (F): `‖termF 2 n ⟨1, -x⟩‖ = n x / (1+x)^n`. -/
theorem norm_termF_two_one (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖termF 2 n ⟨1, -(x : ℂ)⟩‖ = n * x / (1 + x) ^ n := by
  have e : termF 2 n ⟨1, -(x : ℂ)⟩ = ((n * x / (1 + x) ^ n : ℝ) : ℂ) := by
    simp only [termF, Nat.choose_one_right, show (2 : ℕ) - 1 = 1 from rfl, Nat.cast_one,
      pow_one, div_one, sub_neg_eq_add]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The (R) `q = 1` term at `(k, n, D, m) = (2, 5, 2, 3)`: `‖termR ⟨1, -y⟩‖ = 5 y / (1+y)^5`. -/
theorem norm_termR_two_five {y : ℝ} (hy : 0 < y) :
    ‖termR 2 5 2 3 y ⟨1, -(y : ℂ)⟩‖ = 5 * y / (1 + y) ^ 5 := by
  have e : termR 2 5 2 3 y ⟨1, -(y : ℂ)⟩ = ((5 * y / (1 + y) ^ 5 : ℝ) : ℂ) := by
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have h1y : (1 + (y : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + y := by linarith
      exact_mod_cast this.ne'
    simp only [termR, Nat.choose_one_right, show (2 : ℕ) - 1 = 1 from rfl, Nat.cast_one,
      pow_one, div_one, sub_neg_eq_add, show (5 : ℕ) - 1 = 4 from rfl]
    push_cast
    field_simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The exact inequality at `(2, 5, 1)`: `5x/(1+x)^5 < cos(π/5)^5` with `x = tan²(π/5)`; it
reduces to `5 (1 - c²) c³ = (25 + 15√5)/64 < 1` with `c = cos(π/5) = (1+√5)/4`. -/
theorem mass_two_five : 5 * node 2 5 1 / (1 + node 2 5 1) ^ 5 < Real.cos (Real.pi / 5) ^ 5 := by
  have hcv : Real.cos (Real.pi / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < √5 := by positivity
  have hs : √5 < 2.6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set c := Real.cos (Real.pi / 5) with hc
  have hcpos : 0 < c := by rw [hcv]; positivity
  have hsc : Real.sin (Real.pi / 5) ^ 2 = 1 - c ^ 2 := Real.sin_sq _
  have hxc : node 2 5 1 * c ^ 2 = 1 - c ^ 2 := by
    rw [node_two_five, Real.tan_eq_sin_div_cos, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcpos.ne'),
      hsc]
  set x := node 2 5 1 with hxdef
  have hxpos : 0 ≤ x := by rw [hxdef, node_two_five]; positivity
  have h1x : (1 + x) * c ^ 2 = 1 := by linear_combination hxc
  have hc2 : c ^ 2 = (3 + √5) / 8 := by rw [hcv]; linear_combination (1 / 16) * h5
  have hc3 : c ^ 3 = (2 + √5) / 8 := by rw [hcv]; linear_combination ((3 + √5) / 64) * h5
  have key : 5 * (1 - c ^ 2) * c ^ 3 < 1 := by
    rw [hc2, hc3]
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  have hc10 : 0 < c ^ 10 := by positivity
  refine lt_of_mul_lt_mul_left ?_ hc10.le
  have e1 : c ^ 10 * (5 * x) = c ^ 5 * (5 * (1 - c ^ 2) * c ^ 3) := by
    have : c ^ 10 * (5 * x) = 5 * (x * c ^ 2) * c ^ 8 := by ring
    rw [this, hxc]
    ring
  have e2 : c ^ 10 * (c ^ 5 * (1 + x) ^ 5) = c ^ 5 * 1 := by
    have : c ^ 10 * (c ^ 5 * (1 + x) ^ 5) = c ^ 5 * ((1 + x) * c ^ 2) ^ 5 := by ring
    rw [this, h1x, one_pow]
  rw [e1, e2]
  exact mul_lt_mul_of_pos_left key (pow_pos hcpos 5)

/-- The forward certificate at `(k, n, j) = (2, 5, 1)`: absolute opposing mass below `1`. -/
theorem cert_two_five :
    ∑ p ∈ idxF 2 (node 2 5 1) \ principalF 2 5 1, ‖termF 2 5 p‖ < ‖pairF 2 5 1‖ := by
  have hjk := hjk_two_five
  have hx : 0 < node 2 5 1 := pow_pos (gridR_pos le_rfl hjk) 2
  have hr := grid_roots (k := 2) (n := 5) (j := 1) hjk
  have hset : idxF 2 (node 2 5 1) \ principalF 2 5 1 = {⟨1, -((node 2 5 1 : ℝ) : ℂ)⟩} :=
    idxF_two_sdiff hx (vPlus_ne_vMinus le_rfl le_rfl hjk) hr.1 hr.2
  rw [hset, Finset.sum_singleton, norm_termF_two_one 5 hx, norm_pairF_two_five]
  exact_mod_cast mass_two_five

/-- The forward test at `(2, 5, 1)` in the form `‖rootSum - P‖ < ‖P‖`. -/
theorem dominated_two_five :
    ‖FormulaFAll.rootSum 2 5 (node 2 5 1) - pairF 2 5 1‖ < ‖pairF 2 5 1‖ := by
  rw [rootSum_sub_pairF le_rfl le_rfl hjk_two_five]
  exact lt_of_le_of_lt (norm_sum_le _ _) cert_two_five

/-- The reversed certificate at `(k, n, j) = (2, 5, 1)` with `D = 2`, `m = 3`: the moduli of the
non-principal terms of (R) at `y_1 = 1/x_1` add up to less than `‖P_R‖`. -/
theorem certR_two_five :
    ∑ p ∈ idxF 2 (nodeRev 2 5 1) \ principalR 2 5 1,
        ‖termR 2 5 (degD 2 5) (ceilM 2 5) (nodeRev 2 5 1) p‖ <
      ‖pairR 2 5 (degD 2 5) (ceilM 2 5) 1‖ := by
  have hjk := hjk_two_five
  have hy : 0 < nodeRev 2 5 1 := nodeRev_pos le_rfl hjk
  have hx : 0 < node 2 5 1 := pow_pos (gridR_pos le_rfl hjk) 2
  have hr := grid_reversed_roots (k := 2) (n := 5) (j := 1) hjk
  have hne : wMinus 2 5 1 ≠ wPlus 2 5 1 := fun h =>
    ne_conj (inv_pos.mpr (gridR_pos le_rfl hjk)) (pi_div_lt_pi le_rfl).1 (pi_div_lt_pi le_rfl).2
      h.symm
  have hset : idxF 2 (nodeRev 2 5 1) \ principalR 2 5 1 =
      {⟨1, -((nodeRev 2 5 1 : ℝ) : ℂ)⟩} :=
    idxF_two_sdiff hy hne hr.2 hr.1
  rw [hset, Finset.sum_singleton, degD_two_five, ceilM_two_five, norm_termR_two_five hy,
    pairR_eq_mul le_rfl hjk, norm_mul, norm_pairF_two_five, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hy 3))]
  -- `y = 1/x`: `5y/(1+y)^5 = y^(-3) · 5x/(1+x)^5`
  have hyx : nodeRev 2 5 1 = 1 / node 2 5 1 := (one_div_node 2 5 1).symm
  have e : 5 * nodeRev 2 5 1 / (1 + nodeRev 2 5 1) ^ 5 =
      (nodeRev 2 5 1 ^ 3)⁻¹ * (5 * node 2 5 1 / (1 + node 2 5 1) ^ 5) := by
    rw [hyx]
    field_simp
    ring
  rw [e]
  exact mul_lt_mul_of_pos_left mass_two_five (inv_pos.mpr (pow_pos hy 3))

/-- The degree facts at `(2, 5)`. -/
theorem hdeg_two_five : (numH 2 5).natDegree = degD 2 5 := by
  rw [numH_two_five, degD_two_five]
  exact natDegree_quadratic (by norm_num)

theorem hlc_two_five : 0 < (numH 2 5).leadingCoeff := by
  rw [numH_two_five, leadingCoeff_quadratic (by norm_num)]
  norm_num

/-- (a) at `(k, n) = (2, 5)`: `D = 2`, the node `j = 1` satisfies `jk + n < nk`, and `x_1 > 0`. -/
example : 2 ≤ degD 2 5 ∧ 1 * 2 + 5 < 5 * 2 ∧ 0 < node 2 5 1 :=
  ⟨(grid (k := 2) (n := 5) le_rfl (by norm_num)).1,
    ((grid (k := 2) (n := 5) le_rfl (by norm_num)).2.1 1 le_rfl hjD_two_five).1,
    ((grid (k := 2) (n := 5) le_rfl (by norm_num)).2.1 1 le_rfl hjD_two_five).2⟩

/-- (a) at `(k, n) = (3, 7)` (`D = 4`): the nodes increase, `x_1 < x_3`. -/
example : node 3 7 1 < node 3 7 3 := by
  have hD : degD 3 7 = 4 := by rw [degD, Reversal.ceil_seven_thirds]
  exact (grid (k := 3) (n := 7) (by norm_num) (by norm_num)).2.2
    (by rw [hD]; exact ⟨le_rfl, by norm_num⟩) (by rw [hD]; exact ⟨by norm_num, by norm_num⟩)
    (by norm_num)

/-- (b) at `(k, n, j) = (2, 5, 1)`: the root expression is real and equals `S(x_1)`. -/
example : (FormulaFAll.rootSum 2 5 (node 2 5 1)).im = 0 ∧
    FormulaFAll.rootSum 2 5 (node 2 5 1) = ((Criterion.S (numH 2 5) 5 (node 2 5 1) : ℝ) : ℂ) :=
  ⟨(grid_sign_link le_rfl (by norm_num) le_rfl hjD_two_five).1,
    (grid_sign_link le_rfl (by norm_num) le_rfl hjD_two_five).2.1⟩

/-- (d) at `(2, 5, 1)`, both forms, from the certificate. -/
example : 0 < (-1) ^ 1 * (FormulaFAll.rootSum 2 5 (node 2 5 1)).re :=
  grid_sign_of_dominated (by norm_num) le_rfl hjD_two_five dominated_two_five

example : 0 < (-1) ^ 1 * (FormulaFAll.rootSum 2 5 (node 2 5 1)).re :=
  grid_sign_of_mass_lt le_rfl le_rfl hjD_two_five cert_two_five

/-- (e) at `(2, 5, 1)`: the reversed certificate gives the forward sign, and, with the degree
fact, the sign of `Srev(y_1)` and of `S(x_1)`. -/
example : 0 < (-1) ^ 1 * (FormulaFAll.rootSum 2 5 (node 2 5 1)).re :=
  grid_sign_of_massR_lt le_rfl (by norm_num) le_rfl hjD_two_five certR_two_five

example : 0 < (-1) ^ 1 * (FormulaFAll.rootSum 2 5 (node 2 5 1)).re :=
  grid_sign_of_dominatedR le_rfl (by norm_num) le_rfl hjD_two_five
    ((dominatedR_iff (by norm_num) le_rfl hjk_two_five _ _).mpr dominated_two_five)

example : 0 < (-1) ^ (degD 2 5 - 1) * Criterion.S (numH 2 5).reverse 5 (nodeRev 2 5 1) ∧
    0 < (-1) ^ 1 * Criterion.S (numH 2 5) 5 (node 2 5 1) :=
  (grid_Srev_sign_of_dominatedR le_rfl (by norm_num) hdeg_two_five le_rfl hjD_two_five
    ((dominatedR_iff (by norm_num) le_rfl hjk_two_five _ _).mpr dominated_two_five)).2

/-- (c) at `(k, n) = (2, 5)`, every hypothesis discharged: `H = 1 + 5x + 5x²` has exactly two
roots, distinct and negative, and every complex root is a negative real. -/
example : Multiset.card (numH 2 5).roots = 2 ∧ (numH 2 5).roots.Nodup ∧
    (∀ r ∈ (numH 2 5).roots, r < 0) ∧
    ∀ w : ℂ, ((numH 2 5).map (algebraMap ℝ ℂ)).IsRoot w →
      ∃ r : ℝ, r < 0 ∧ (numH 2 5).IsRoot r ∧ w = r := by
  obtain ⟨hcard, hnodup, hneg, -, -, -, hall⟩ :=
    real_rooted (k := 2) (n := 5) le_rfl (by norm_num) hdeg_two_five hlc_two_five
      (fun j hj hjD => by
        rw [degD_two_five] at hjD
        obtain rfl : j = 1 := by omega
        exact grid_sign_of_mass_lt le_rfl le_rfl hjD_two_five cert_two_five)
  exact ⟨hcard.trans degD_two_five, hnodup, hneg, hall⟩

/-- (f) at `(2, 5)` with the reversed form of the hypothesis at the node. -/
example : Multiset.card (numH 2 5).roots = 2 :=
  (real_rooted_of_dominated (k := 2) (n := 5) le_rfl (by norm_num) hdeg_two_five hlc_two_five
    (fun j hj hjD => by
      rw [degD_two_five] at hjD
      obtain rfl : j = 1 := by omega
      exact Or.inr ((dominatedR_iff (by norm_num) le_rfl hjk_two_five _ _).mpr
        dominated_two_five))).1.trans degD_two_five

/-- (f), certificate form, at `(2, 5)` with the reversed mass certificate at the node. -/
example : ∀ w : ℂ, ((numH 2 5).map (algebraMap ℝ ℂ)).IsRoot w →
    ∃ r : ℝ, r < 0 ∧ (numH 2 5).IsRoot r ∧ w = r :=
  (real_rooted_of_mass (k := 2) (n := 5) le_rfl (by norm_num) hdeg_two_five hlc_two_five
    (fun j hj hjD => by
      rw [degD_two_five] at hjD
      obtain rfl : j = 1 := by omega
      exact Or.inr certR_two_five)).2.2.2.2.2.2

end Examples

end

end Hypersimplex.Assembly

#print axioms Hypersimplex.Assembly.node_hyp
#print axioms Hypersimplex.Assembly.node_pos
#print axioms Hypersimplex.Assembly.node_strictMonoOn
#print axioms Hypersimplex.Assembly.grid
#print axioms Hypersimplex.Assembly.rootSum_eq_S
#print axioms Hypersimplex.Assembly.sign_link
#print axioms Hypersimplex.Assembly.grid_sign_link
#print axioms Hypersimplex.Assembly.numH_eval_zero
#print axioms Hypersimplex.Assembly.real_rooted
#print axioms Hypersimplex.Assembly.pos_mul_re_of_norm_sub_lt
#print axioms Hypersimplex.Assembly.pairF_eq
#print axioms Hypersimplex.Assembly.norm_pairF
#print axioms Hypersimplex.Assembly.sign_of_near_pairF
#print axioms Hypersimplex.Assembly.grid_sign_of_dominated
#print axioms Hypersimplex.Assembly.rootSum_eq_sum
#print axioms Hypersimplex.Assembly.rootSum_sub_pairF
#print axioms Hypersimplex.Assembly.grid_sign_of_mass_lt
#print axioms Hypersimplex.Assembly.grid_sign_of_ratio_lt
#print axioms Hypersimplex.Assembly.pairR_eq
#print axioms Hypersimplex.Assembly.norm_pairR
#print axioms Hypersimplex.Assembly.sideR_eq
#print axioms Hypersimplex.Assembly.pairR_eq_mul
#print axioms Hypersimplex.Assembly.dominatedR_iff
#print axioms Hypersimplex.Assembly.sign_of_near_pairR
#print axioms Hypersimplex.Assembly.grid_sign_of_dominatedR
#print axioms Hypersimplex.Assembly.grid_Srev_sign_of_dominatedR
#print axioms Hypersimplex.Assembly.sideR_eq_sum
#print axioms Hypersimplex.Assembly.sideR_sub_pairR
#print axioms Hypersimplex.Assembly.grid_sign_of_massR_lt
#print axioms Hypersimplex.Assembly.real_rooted_of_dominated
#print axioms Hypersimplex.Assembly.real_rooted_of_mass
#print axioms Hypersimplex.Assembly.idxF_two_sdiff
#print axioms Hypersimplex.Assembly.numerator_two_five
#print axioms Hypersimplex.Assembly.mass_two_five
#print axioms Hypersimplex.Assembly.cert_two_five
#print axioms Hypersimplex.Assembly.certR_two_five
#print axioms Hypersimplex.Assembly.hdeg_two_five
#print axioms Hypersimplex.Assembly.hlc_two_five
