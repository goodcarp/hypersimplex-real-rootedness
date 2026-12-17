import Hypersimplex

/-!
# One zero per interval

An extension of the original capstone. The grid and rank convention are
those of Theorem 1. Only the same proposition `Supplied` is assumed.
The auxiliary result retains the witnesses of `roots_of_alternating_signs`.
The public theorem uses positive magnitudes and the extended endpoint ⊤.
-/

namespace Hypersimplex.Capstone

/-- The test points on the negative axis, used only for j < D. -/
noncomputable def negativeNode (k n j : ℕ) : ℝ :=
  if j = 0 then 0 else -(gridR k n j ^ k)

/-- The negative roots z₁ > ⋯ > z_D, with their locations.
    For magnitudes put ρ_j = -z_j. The unbounded last interval is separate. -/
theorem bracketed_roots {k n : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) (hne : (k,n) ≠ (2,4)) (signs : Main.CondG k n) :
    let D := n - ⌈(n : ℝ) / k⌉₊
    let p := (Reductions.hStar k n).map (Int.castRingHom ℝ)
    Main.SimpleNegativeRoots p D ∧
    ∃ z : ℕ → ℝ, StrictAntiOn z (Set.Icc 1 D) ∧
      (∀ j, 1 ≤ j → j < D → negativeNode k n j < z j ∧ z j < negativeNode k n (j-1)) ∧
      z D < negativeNode k n (D-1) ∧
      (∀ j ∈ Set.Icc 1 D, p.IsRoot (z j)) ∧
      p.roots.toFinset = (Finset.Icc 1 D).image z := by
  let D := n - ⌈(n : ℝ) / k⌉₊
  let p := (Reductions.hStar k n).map (Int.castRingHom ℝ)
  have roots : Main.SimpleNegativeRoots p D := Main.reduced_pair hk hkn hne (fun _ => signs)
  refine ⟨roots, ?_⟩
  have hd : 0 < p.leadingCoeff ∧ p.eval 0 = 1 := by
    unfold p
    rw [Main.hStar_eq_numerator (by omega) (by omega)]
    exact (Degree.numerator_real hk hkn).2
  have hy : StrictAntiOn (negativeNode k n) (Set.Iio D) := by
    intro a ha b hb hab
    change a < D at ha
    change b < D at hb
    have hb0 : b ≠ 0 := by omega
    by_cases ha0 : a = 0
    · simp only [negativeNode, ha0, if_true, if_neg hb0]
      have hp := Main.node_pos hk (show 1 ≤ b by omega) hb
      linarith
    · simp only [negativeNode, if_neg ha0, if_neg hb0]
      apply neg_lt_neg
      exact (Assembly.grid hk hkn).2.2
        (Set.mem_Ico.mpr ⟨by omega, ha⟩) (Set.mem_Ico.mpr ⟨by omega, hb⟩) hab
  have hs : ∀ j < D, 0 < (-1 : ℝ)^j * p.eval (negativeNode k n j) := by
    intro j hj
    by_cases hz : j = 0
    · subst j
      simp [negativeNode, hd.2]
    · rw [negativeNode, if_neg hz]
      exact signs j (by omega) hj
  obtain ⟨z, hz, hin, hlast, hr, hall, _⟩ :=
    roots_of_alternating_signs p D roots.1 (Degree.ceil_facts hk hkn).2.2 hd.1
      (negativeNode k n) hy (by simp [negativeNode]) hs
  exact ⟨z, hz, hin, hlast, hr, hall⟩

/-- The cut points for root magnitudes. The finite ones are 0 and r_j^k,
    and the last cut point x_D is positive infinity. -/
noncomputable def intervalGrid (k n j : ℕ) : WithTop ℝ :=
  if j = n - ⌈(n : ℝ) / k⌉₊ then ⊤
  else if j = 0 then 0 else ↑(gridR k n j ^ k)

theorem intervalGrid_finite {k n j : ℕ} (hj : j < n - ⌈(n : ℝ) / k⌉₊) :
    intervalGrid k n j = ↑(-negativeNode k n j) := by
  rw [intervalGrid, if_neg hj.ne]
  by_cases h : j = 0 <;> simp [negativeNode, h]

/-- The interval conclusion in the reduced, nonexceptional range. The list
    is exhaustive and has no repetitions. The final comparison uses ⊤. -/
theorem one_zero_per_interval {k n : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) (hne : (k, n) ≠ (2, 4)) (signs : Main.CondG k n) :
    let D := n - ⌈(n : ℝ) / k⌉₊
    let p := (Reductions.hStar k n).map (Int.castRingHom ℝ)
    Main.SimpleNegativeRoots p D ∧
      ∃ ρ : ℕ → ℝ, StrictMonoOn ρ (Set.Icc 1 D) ∧
        (∀ j ∈ Set.Icc 1 D, intervalGrid k n (j - 1) < ↑(ρ j) ∧
          ↑(ρ j) < intervalGrid k n j ∧ p.IsRoot (-(ρ j))) ∧
        p.roots.toFinset = (Finset.Icc 1 D).image (fun j => -(ρ j)) := by
  let D := n - ⌈(n : ℝ) / k⌉₊
  obtain ⟨hs, z, hz, hin, hlast, hr, hall⟩ := bracketed_roots hk hkn hne signs
  refine ⟨hs, fun j => -z j, ?_, ?_, ?_⟩
  · exact fun a ha b hb hab => neg_lt_neg (hz ha hb hab)
  · intro j hj
    obtain ⟨hj1, hjD⟩ := Set.mem_Icc.mp hj
    change j ≤ D at hjD
    have hprev : j - 1 < D := by omega
    rw [intervalGrid_finite hprev, WithTop.coe_lt_coe, neg_lt_neg_iff, neg_neg]
    refine ⟨?_, ?_, hr j hj⟩
    · rcases hjD.eq_or_lt with h | h
      · subst j
        exact hlast
      · exact (hin j hj1 h).2
    · rcases hjD.eq_or_lt with h | h
      · subst j
        rw [intervalGrid, if_pos (show D = n - ⌈(n : ℝ) / k⌉₊ from rfl)]
        exact WithTop.coe_lt_top _
      · rw [intervalGrid_finite h, WithTop.coe_lt_coe, neg_lt_neg_iff]
        exact (hin j hj1 h).1
  · simpa only [neg_neg] using hall

/-- The real affine map takes the entire integer lattice into the integer lattice. -/
def PreservesLattice {m n : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ x : Fin m → ℤ, ∃ y : Fin n → ℤ, f (fun i => (x i : ℝ)) = fun j => (y j : ℝ)

/-- An integral affine copy of the standard simplex of dimension n-1.
The left inverse on the whole parameter space ensures that the embedding
identifies the integer lattice with the full lattice in its affine image. -/
def UnimodularSimplex {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ (p : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n - 1) → ℝ))
    (q : (Fin (n - 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
    PreservesLattice p ∧ PreservesLattice q ∧ Function.LeftInverse p q ∧
      q '' {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} = P

theorem rankOne_eq_stdSimplex (n : ℕ) :
    LatticeCount.hypersimplex 1 n = stdSimplex ℝ (Fin n) := by
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨fun i => (hx i).1, by simpa using hs⟩
  · intro hx
    exact ⟨mem_Icc_of_mem_stdSimplex hx, by simpa using hx.2⟩

/-- Delete the first coordinate. Its inverse inserts 1 minus the sum of the others. -/
theorem rankOne_unimodular {n : ℕ} (hn : 1 ≤ n) :
    UnimodularSimplex (LatticeCount.hypersimplex 1 n) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [rankOne_eq_stdSimplex]
  let p : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    AffineMap.pi fun i : Fin d => AffineMap.proj i.succ
  let total : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin d, LinearMap.proj i
  let q : (Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
    AffineMap.pi (Fin.cons (α := fun _ => (Fin d → ℝ) →ᵃ[ℝ] ℝ)
      (AffineMap.const ℝ _ 1 - total.toAffineMap) (fun i : Fin d => AffineMap.proj i))
  have head (y : Fin d → ℝ) : q y 0 = 1 - ∑ i, y i := by
    change 1 - total y = _
    simp [total, LinearMap.sum_apply]
  have tail (y : Fin d → ℝ) (i : Fin d) : q y i.succ = y i := by
    simp [q]
  refine ⟨p, q, fun x => ⟨fun i => x i.succ, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    refine ⟨Fin.cons (α := fun _ => ℤ) (1 - ∑ i, x i) x, ?_⟩
    funext i
    cases i using Fin.cases <;> simp [head, tail]
  · intro y
    exact funext (tail y)
  · ext x
    constructor
    · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
      refine ⟨fun i => ?_, ?_⟩
      · cases i using Fin.cases
        · rw [head]
          exact sub_nonneg.mpr hs
        · rw [tail]
          exact hy _
      · rw [Fin.sum_univ_succ, head]
        simp [tail]
    · rintro ⟨hx, hs⟩
      rw [Fin.sum_univ_succ] at hs
      refine ⟨fun i => x i.succ, ⟨fun i => hx i.succ,
        (le_add_of_nonneg_left (hx 0)).trans_eq hs⟩, ?_⟩
      funext i
      cases i using Fin.cases
      · rw [head]
        exact (eq_sub_of_add_eq hs).symm
      · exact tail _ _

/-- Theorem 1, including the octahedron and the rank-one slice.
The rank-two proof and both special cases are independent of S. -/
theorem capstone_intervals (S : Supplied) :
    (∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      let D := n - ⌈(n : ℝ) / k⌉₊
      let p := (Reductions.hStar k n).map (Int.castRingHom ℝ)
      Main.SimpleNegativeRoots p D ∧
        ∃ ρ : ℕ → ℝ, StrictMonoOn ρ (Set.Icc 1 D) ∧
          (∀ j ∈ Set.Icc 1 D, intervalGrid k n (j - 1) < ↑(ρ j) ∧
            ↑(ρ j) < intervalGrid k n j ∧ p.IsRoot (-(ρ j))) ∧
          p.roots.toFinset = (Finset.Icc 1 D).image (fun j => -(ρ j))) ∧
    Reductions.hStar 2 4 = (1 + Polynomial.X) ^ 2 ∧
    (∀ n : ℕ, 1 ≤ n → UnimodularSimplex (LatticeCount.hypersimplex 1 n) ∧
      Reductions.hStar 1 n = 1) := by
  refine ⟨?_, ?_, fun n hn => ⟨rankOne_unimodular hn, Reductions.hStar_one hn⟩⟩
  · intro k n hk hkn hne
    apply one_zero_per_interval hk hkn hne
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      have h4 : n ≠ 4 := fun h4 => hne (by rw [h4])
      exact Main.condG_two (by omega)
    · exact capstone_signG S k n h hkn
  · rw [Reductions.hStar_two_four, add_comm]

end Hypersimplex.Capstone
