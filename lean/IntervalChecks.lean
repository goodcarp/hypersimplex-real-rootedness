import HypersimplexIntervals

/- Regression checks for Theorem 1. This file is separate from the original core. -/
open Hypersimplex Hypersimplex.Capstone

#check @Hypersimplex.Capstone.capstone_intervals
#print Hypersimplex.Capstone.intervalGrid
#print Hypersimplex.Capstone.UnimodularSimplex
#print Hypersimplex.Capstone.PreservesLattice
#print axioms Hypersimplex.Capstone.capstone_intervals
#print axioms Hypersimplex.Capstone.one_zero_per_interval
#print axioms Hypersimplex.Capstone.rankOne_unimodular

-- The four intervals in the opening example, without Supplied.
example : ∃ ρ : ℕ → ℝ,
    (∀ j ∈ Set.Icc 1 4,
      ((Reductions.hStar 3 6).map (Int.castRingHom ℝ)).IsRoot (-(ρ j))) ∧
    0 < ρ 1 ∧ ρ 1 < 1/8 ∧ 1/8 < ρ 2 ∧ ρ 2 < 1 ∧
    1 < ρ 3 ∧ ρ 3 < 8 ∧ 8 < ρ 4 := by
  have h := one_zero_per_interval (k := 3) (n := 6)
    (by decide) (by decide) (by decide) Main.condG_three_six
  dsimp only at h
  rw [Main.ceil_six_three] at h
  obtain ⟨_, ρ, _, hρ, _⟩ := h
  refine ⟨ρ, fun j hj => (hρ j hj).2.2, ?_⟩
  have h₁ := hρ 1 (by decide)
  have h₂ := hρ 2 (by decide)
  have h₃ := hρ 3 (by decide)
  have h₄ := hρ 4 (by decide)
  norm_num [intervalGrid, Main.ceil_six_three, Main.gridR_three_six_one,
    Main.gridR_three_six_two, Main.gridR_three_six_three] at h₁ h₂ h₃ h₄
  have h38 : ρ 3 < 8 := by
    apply WithTop.coe_lt_coe.mp
    norm_num
    exact h₃.2.1
  have h84 : 8 < ρ 4 := by
    apply WithTop.coe_lt_coe.mp
    norm_num
    exact h₄.1
  exact ⟨h₁.1, h₁.2.1, h₂.1, h₂.2.1, h₃.1, h38, h84⟩

-- A nonintegral n/k. In particular the last cut point is really infinity.
example : intervalGrid 3 7 4 = ⊤ := by
  rw [intervalGrid, Reversal.ceil_seven_thirds]
  rfl

example (S : Supplied) :
    ∃ ρ : ℕ → ℝ, ∀ j ∈ Set.Icc 1 4,
      intervalGrid 3 7 (j - 1) < ↑(ρ j) ∧ ↑(ρ j) < intervalGrid 3 7 j ∧
      ((Reductions.hStar 3 7).map (Int.castRingHom ℝ)).IsRoot (-(ρ j)) := by
  have h := (capstone_intervals S).1 3 7 (by decide) (by decide) (by decide)
  dsimp only at h
  rw [Reversal.ceil_seven_thirds] at h
  obtain ⟨_, ρ, _, hρ, _⟩ := h
  exact ⟨ρ, hρ⟩

-- The small ranks use no supplied estimates.
example : UnimodularSimplex (LatticeCount.hypersimplex 1 2) ∧
    Reductions.hStar 1 2 = 1 := ⟨rankOne_unimodular (by decide), Reductions.hStar_one (by decide)⟩
example : Reductions.hStar 2 4 = (1 + Polynomial.X)^2 ∧ ¬ Main.CondG 2 4 := by
  exact ⟨by rw [Reductions.hStar_two_four, add_comm], Main.not_condG_two_four⟩
example : Main.CondG 2 5 := Main.condG_two (by decide)
