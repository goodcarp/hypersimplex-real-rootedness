import Mathlib

/-!
# From alternating signs to roots

The last step of `PROOF-6.md` (chapter 1, lines 110-113; chapter 10, lines 1752-1759): if the
numerator takes alternating signs on an ordered grid starting at zero, it has as many distinct
negative real roots as its degree.

* `roots_of_alternating_signs`: a real polynomial `p` of degree `D ≥ 1` with positive leading
  coefficient and nodes `0 = y 0 > y 1 > ... > y (D-1)` with `(-1)^j p(y j) > 0` has roots
  `z 1 > ... > z D`, `z j ∈ (y j, y (j-1))` for `j ≤ D-1` and `z D < y (D-1)` (intermediate value
  theorem, plus the sign of `p` at minus infinity). As `p` has at most `D` roots, these are all of
  them: exactly `D` roots, distinct, negative, simple, and `p` splits over `ℝ`.
* `real_rooted_of_grid_signs`: the same in the terms of the proof, with the hypothesis
  `(-1)^j S(x j) > 0` at nodes `0 < x 1 < ... < x (D-1)`, `S(x) = H(-x)/(1+x)^n` (line 52 and
  condition (G), lines 93-95), `H(0) > 0` and positive leading coefficient (lines 86-88). It adds
  that every complex root of `H` is a negative real number.
* `roots_eq_zero_of_natDegree_eq_zero`, `not_isRoot_of_natDegree_eq_zero`: a polynomial of
  degree `0` has no roots, which covers the constant numerator `1` (chapter 10, lines 1748-1750).

Nothing about hypersimplices is assumed here: the nodes and the signs are hypotheses.
-/

open Polynomial Filter

namespace Hypersimplex

namespace Criterion

/-- Intermediate value theorem for a real polynomial: opposite signs at `a < b` give a root in the
open interval `(a, b)`. -/
lemma exists_root_of_mul_neg (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases lt_trichotomy (p.eval a) 0 with ha | ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨c, hc, hc0⟩
  · rw [ha, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · have hb : p.eval b < 0 := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨c, hc, hc0⟩

/-- The sign at minus infinity: a real polynomial of degree `D ≥ 1` with positive leading
coefficient has sign `(-1)^D` at all sufficiently negative arguments; in particular below any
given bound `b`. -/
lemma exists_sign_atBot (p : ℝ[X]) (hD : 1 ≤ p.natDegree) (hlc : 0 < p.leadingCoeff) (b : ℝ) :
    ∃ w < b, 0 < (-1) ^ p.natDegree * p.eval w := by
  have hne : ((-1 : ℝ) ^ p.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- `r(x) = (-1)^D p(-x)` has the same degree and the same leading coefficient as `p`.
  set r : ℝ[X] := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) with hr
  have hnat : (p.comp (-X)).natDegree = p.natDegree := by
    rw [natDegree_comp]; simp
  have hlcq : (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
    rw [leadingCoeff_comp (by simp)]; simp
  have hdeg : 0 < r.degree := by
    rw [← natDegree_pos_iff_degree_pos, hr, natDegree_C_mul hne, hnat]; omega
  have hlcr : 0 ≤ r.leadingCoeff := by
    rw [hr, leadingCoeff_mul, leadingCoeff_C, hlcq]
    rcases neg_one_pow_eq_or ℝ p.natDegree with h | h <;> rw [h] <;> linarith
  have ht := r.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlcr
  obtain ⟨x, hx1, hx2⟩ := ((ht.eventually_gt_atTop 0).and (eventually_gt_atTop (-b))).exists
  refine ⟨-x, by linarith, ?_⟩
  simpa [r, eval_comp] using hx1

/-- The sign function `S(x) = H(-x) / (1+x)^n` (PROOF-6.md, line 52). -/
noncomputable def S (H : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ := H.eval (-x) / (1 + x) ^ n

end Criterion

open Criterion

/-- **From alternating signs to roots.** A real polynomial `p` of degree `D ≥ 1` with positive
leading coefficient, and nodes `0 = y 0 > y 1 > ... > y (D-1)` with `(-1)^j p(y j) > 0` for all
`j < D`. Then there are roots `z 1 > ... > z D` of `p` with `z j ∈ (y j, y (j-1))` for
`1 ≤ j ≤ D-1` and `z D < y (D-1)`; these are all the roots of `p`; `p` has exactly `D` roots,
distinct, negative and simple; and `p` splits over `ℝ`. -/
theorem roots_of_alternating_signs (p : ℝ[X]) (D : ℕ) (hdeg : p.natDegree = D) (hD : 1 ≤ D)
    (hlc : 0 < p.leadingCoeff) (y : ℕ → ℝ) (hy : StrictAntiOn y (Set.Iio D)) (hy0 : y 0 = 0)
    (hsign : ∀ j < D, 0 < (-1) ^ j * p.eval (y j)) :
    ∃ z : ℕ → ℝ,
      StrictAntiOn z (Set.Icc 1 D) ∧
      (∀ j, 1 ≤ j → j < D → y j < z j ∧ z j < y (j - 1)) ∧
      z D < y (D - 1) ∧
      (∀ j ∈ Set.Icc 1 D, p.IsRoot (z j)) ∧
      p.roots.toFinset = (Finset.Icc 1 D).image z ∧
      Multiset.card p.roots = D ∧
      p.roots.Nodup ∧
      (∀ r ∈ p.roots, r < 0) ∧
      (∀ r ∈ p.roots, p.rootMultiplicity r = 1) ∧
      p.Splits := by
  -- consecutive nodes carry opposite signs
  have hcons : ∀ i, i + 1 < D → p.eval (y (i + 1)) * p.eval (y i) < 0 := by
    intro i hi
    have h1 := hsign i (by omega)
    have h2 := hsign (i + 1) hi
    rw [pow_succ] at h2
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] at h1 h2 <;> nlinarith
  -- a root in each open interval `(y j, y (j-1))`, `1 ≤ j ≤ D-1`
  have hint : ∀ j, 1 ≤ j → j < D → ∃ c ∈ Set.Ioo (y j) (y (j - 1)), p.eval c = 0 := by
    intro j hj1 hjD
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact exists_root_of_mul_neg p
      (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by omega)) (hcons i hjD)
  -- a root below the last node, from the sign at minus infinity
  have hlast : ∃ c < y (D - 1), p.eval c = 0 := by
    obtain ⟨w, hw, hw0⟩ := exists_sign_atBot p (hdeg ▸ hD) hlc (y (D - 1))
    rw [hdeg] at hw0
    have h1 := hsign (D - 1) (by omega)
    have hpw : p.eval w * p.eval (y (D - 1)) < 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, D = i + 1 := ⟨D - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ] at hw0
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] at h1 hw0 <;> nlinarith
    obtain ⟨c, hc, hc0⟩ := exists_root_of_mul_neg p hw hpw
    exact ⟨c, hc.2, hc0⟩
  have hchoice : ∀ j : ℕ, ∃ c : ℝ, p.eval c = 0 ∧ (1 ≤ j → j < D → y j < c ∧ c < y (j - 1)) ∧
      (D ≤ j → c < y (D - 1)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j < D
    · obtain ⟨c, hc, hc0⟩ := hint j hj.1 hj.2
      exact ⟨c, hc0, fun _ _ => hc, fun h => absurd h (by omega)⟩
    · obtain ⟨c, hc, hc0⟩ := hlast
      exact ⟨c, hc0, fun a b => absurd ⟨a, b⟩ hj, fun _ => hc⟩
  choose z hz0 hzI hzD using hchoice
  have hp0 : p ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  have hzup : ∀ j, 1 ≤ j → j ≤ D → z j < y (j - 1) := by
    intro j hj1 hjD
    rcases lt_or_eq_of_le hjD with h | h
    · exact (hzI j hj1 h).2
    · subst h; exact hzD _ le_rfl
  -- the roots are strictly decreasing, hence distinct
  have hzanti : StrictAntiOn z (Set.Icc 1 D) := by
    intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have h1 : z b < y (b - 1) := hzup b hb.1 hb.2
    have h2 : y (b - 1) ≤ y a := by
      rcases lt_or_eq_of_le (show a ≤ b - 1 by omega) with h | h
      · exact (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h).le
      · rw [h]
    have h3 : y a < z a := (hzI a ha.1 (by omega)).1
    linarith
  have hroot : ∀ j ∈ Set.Icc 1 D, p.IsRoot (z j) := fun j _ => hz0 j
  -- counting: `D` distinct roots against at most `D` roots
  set Z := (Finset.Icc 1 D).image z with hZ
  have hZcard : Z.card = D := by
    rw [hZ, Finset.card_image_of_injOn (by simpa using hzanti.injOn)]; simp
  have hZsub : Z ⊆ p.roots.toFinset := by
    intro r hr
    rw [hZ, Finset.mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    rw [Multiset.mem_toFinset, mem_roots hp0]
    exact hz0 j
  have hle1 : Z.card ≤ p.roots.toFinset.card := Finset.card_le_card hZsub
  have hle2 : p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
  have hle3 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have hcard : Multiset.card p.roots = D := by omega
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hZeq : p.roots.toFinset = Z := (Finset.eq_of_subset_of_card_le hZsub (by omega)).symm
  have hneg : ∀ r ∈ p.roots, r < 0 := by
    intro r hr
    have : r ∈ Z := by rw [← hZeq]; exact Multiset.mem_toFinset.mpr hr
    rw [hZ, Finset.mem_image] at this
    obtain ⟨j, hj, rfl⟩ := this
    rw [Finset.mem_Icc] at hj
    have h1 := hzup j hj.1 hj.2
    have h2 : y (j - 1) ≤ y 0 := by
      rcases Nat.eq_zero_or_pos (j - 1) with h | h
      · rw [h]
      · exact (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h).le
    linarith
  refine ⟨z, hzanti, hzI, hzD D le_rfl, hroot, hZeq, hcard, hnodup, hneg, ?_, ?_⟩
  · intro r hr
    classical
    rw [← count_roots]; exact Multiset.count_eq_one_of_mem hnodup hr
  · rw [splits_iff_card_roots, hcard, hdeg]

/-- **The criterion in the terms of the proof.** Let `H` be a real polynomial of degree `D ≥ 1` with
`H(0) > 0` and positive leading coefficient, `n` a natural number, and `0 < x 1 < ... < x (D-1)`
reals with `(-1)^j S(x j) > 0` for `1 ≤ j ≤ D-1`. Then `H` has exactly `D` roots, distinct,
negative and simple; `H` splits over `ℝ`; and its complex roots are exactly its real roots (with
multiplicity), so every complex root of `H` is a negative real number. -/
theorem real_rooted_of_grid_signs (H : ℝ[X]) (D : ℕ) (hdeg : H.natDegree = D) (hD : 1 ≤ D)
    (hH0 : 0 < H.eval 0) (hlc : 0 < H.leadingCoeff) (n : ℕ) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Ico 1 D)) (hx1 : 1 < D → 0 < x 1)
    (hS : ∀ j, 1 ≤ j → j < D → 0 < (-1) ^ j * Criterion.S H n (x j)) :
    Multiset.card H.roots = D ∧
      H.roots.Nodup ∧
      (∀ r ∈ H.roots, r < 0) ∧
      (∀ r ∈ H.roots, H.rootMultiplicity r = 1) ∧
      H.Splits ∧
      (H.map (algebraMap ℝ ℂ)).roots = H.roots.map (algebraMap ℝ ℂ) ∧
      (∀ w : ℂ, (H.map (algebraMap ℝ ℂ)).IsRoot w → ∃ r : ℝ, r < 0 ∧ H.IsRoot r ∧ w = r) := by
  have hxpos : ∀ j, 1 ≤ j → j < D → 0 < x j := by
    intro j hj1 hjD
    rcases eq_or_lt_of_le hj1 with h | h
    · subst h; exact hx1 hjD
    · exact lt_trans (hx1 (by omega))
        (hx (Set.mem_Ico.mpr ⟨le_rfl, by omega⟩) (Set.mem_Ico.mpr ⟨hj1, hjD⟩) h)
  -- the nodes `y 0 = 0` and `y j = -x j`
  let y : ℕ → ℝ := fun j => if j = 0 then 0 else -(x j)
  have hy : StrictAntiOn y (Set.Iio D) := by
    intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    have hb0 : b ≠ 0 := by omega
    simp only [y, if_neg hb0]
    by_cases ha0 : a = 0
    · simp only [ha0, if_true]; have := hxpos b (by omega) hb; linarith
    · simp only [if_neg ha0]
      have := hx (Set.mem_Ico.mpr ⟨by omega, ha⟩) (Set.mem_Ico.mpr ⟨by omega, hb⟩) hab
      linarith
  have hsign : ∀ j < D, 0 < (-1) ^ j * H.eval (y j) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simpa [y] using hH0
    · have h1 := hS j (by omega) hj
      have hpos : 0 < (1 + x j) ^ n := pow_pos (by linarith [hxpos j (by omega) hj]) n
      simp only [Criterion.S] at h1
      simp only [y, if_neg hj0]
      have heq : (-1) ^ j * H.eval (-x j) =
          ((-1) ^ j * (H.eval (-x j) / (1 + x j) ^ n)) * (1 + x j) ^ n := by
        field_simp
      rw [heq]; exact mul_pos h1 hpos
  obtain ⟨z, -, -, -, -, -, hcard, hnodup, hneg, hmult, hsplit⟩ :=
    roots_of_alternating_signs H D hdeg hD hlc y hy (by simp [y]) hsign
  have hmap : (H.map (algebraMap ℝ ℂ)).roots = H.roots.map (algebraMap ℝ ℂ) :=
    hsplit.roots_map_of_injective (RingHom.injective _)
  refine ⟨hcard, hnodup, hneg, hmult, hsplit, hmap, ?_⟩
  intro w hw
  have hp0 : H ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  have hm0 : H.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hp0
  have hw' : w ∈ (H.map (algebraMap ℝ ℂ)).roots := (mem_roots hm0).mpr hw
  rw [hmap, Multiset.mem_map] at hw'
  obtain ⟨r, hr, rfl⟩ := hw'
  exact ⟨r, hneg r hr, (mem_roots hp0).mp hr, rfl⟩

/-- **Degenerate case.** A polynomial of degree `0` over a domain has no roots: its multiset of
roots is empty. (For the zero polynomial this is Mathlib's convention `roots 0 = 0`.) -/
theorem roots_eq_zero_of_natDegree_eq_zero {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (h : p.natDegree = 0) : p.roots = 0 := by
  rw [eq_C_of_natDegree_eq_zero h, roots_C]

/-- **Degenerate case, pointwise.** A nonzero polynomial of degree `0` over a domain vanishes
nowhere. -/
theorem not_isRoot_of_natDegree_eq_zero {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (h : p.natDegree = 0) (hp : p ≠ 0) (a : R) : ¬ p.IsRoot a := by
  intro ha
  have hmem := (mem_roots hp).mpr ha
  rw [roots_eq_zero_of_natDegree_eq_zero p h] at hmem
  simp at hmem

/-! ## Non-vacuity checks -/

/-- `roots_of_alternating_signs` at `p = 5x² + 5x + 1` (the numerator of the hypersimplex
`Δ(2,5)`, degree `D = 2`) with nodes `y 0 = 0`, `y 1 = -1/2`: `p(0) = 1 > 0`, `p(-1/2) = -1/4`. -/
example : Multiset.card (C 5 * X ^ 2 + C 5 * X + C 1 : ℝ[X]).roots = 2 ∧
    (C 5 * X ^ 2 + C 5 * X + C 1 : ℝ[X]).roots.Nodup := by
  obtain ⟨z, -, -, -, -, -, hcard, hnodup, -⟩ :=
    roots_of_alternating_signs (C 5 * X ^ 2 + C 5 * X + C 1) 2
      (natDegree_quadratic (by norm_num)) (by norm_num)
      (by rw [leadingCoeff_quadratic (by norm_num)]; norm_num) (fun j => -(j : ℝ) / 2)
      (by
        intro a _ b _ hab
        have : (a : ℝ) < b := by exact_mod_cast hab
        simp only; linarith)
      (by simp)
      (by intro j hj; interval_cases j <;> norm_num)
  exact ⟨hcard, hnodup⟩

/-- `real_rooted_of_grid_signs` at `H = 5x² + 5x + 1`, `n = 5`, `D = 2` and the node `x 1 = 1/2`:
`S(1/2) = H(-1/2)/(3/2)^5 < 0`. -/
example : ∀ w : ℂ, ((C 5 * X ^ 2 + C 5 * X + C 1 : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot w →
    ∃ r : ℝ, r < 0 ∧ (C 5 * X ^ 2 + C 5 * X + C 1 : ℝ[X]).IsRoot r ∧ w = r := by
  obtain ⟨-, -, -, -, -, -, hall⟩ :=
    real_rooted_of_grid_signs (C 5 * X ^ 2 + C 5 * X + C 1) 2
      (natDegree_quadratic (by norm_num)) (by norm_num) (by simp)
      (by rw [leadingCoeff_quadratic (by norm_num)]; norm_num) 5 (fun _ => 1 / 2)
      (by
        intro a ha b hb hab
        simp only [Set.mem_Ico] at ha hb
        omega)
      (by intro _; norm_num)
      (by
        intro j hj1 hj2
        interval_cases j
        norm_num [Criterion.S])
  exact hall

/-- The degenerate lemma at the constant numerator `1`. -/
example : (1 : ℝ[X]).roots = 0 ∧ ∀ w : ℂ, ¬ ((1 : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot w :=
  ⟨roots_eq_zero_of_natDegree_eq_zero 1 natDegree_one,
    not_isRoot_of_natDegree_eq_zero _ (by simp) (by simp)⟩

#print axioms roots_of_alternating_signs
#print axioms real_rooted_of_grid_signs
#print axioms roots_eq_zero_of_natDegree_eq_zero
#print axioms not_isRoot_of_natDegree_eq_zero

end Hypersimplex
