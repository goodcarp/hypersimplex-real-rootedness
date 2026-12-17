import HypersimplexCounting

/- Check the interface, the endpoints of the index ranges and both orientations. -/
open Hypersimplex Hypersimplex.Capstone Hypersimplex.Ownership

#check @Hypersimplex.Capstone.lowCounting
#check @Hypersimplex.Capstone.count65
#check @Hypersimplex.Capstone.capstone_intervals_after_counting
#print axioms Hypersimplex.Capstone.lowCounting
#print axioms Hypersimplex.Capstone.count65
#print axioms Hypersimplex.Capstone.lowCounting_signG
#print axioms Hypersimplex.Capstone.count65_signG
#print axioms Hypersimplex.Capstone.remaining_iff_supplied
#print axioms Hypersimplex.Capstone.capstone_intervals_after_counting

-- Type checking these equalities compares the new and old propositions.
-- Lean's proof irrelevance then discharges the equalities.
example (S : Supplied) : S.lowCounting = lowCounting := rfl
example (S : Supplied) : S.count65 = count65 := rfl
example (R : RemainingAfterCounting) :
    capstone_intervals_after_counting R = capstone_intervals R.toSupplied := rfl

-- At the first ranks where the two low counting indices occur.
example : SignG 5 110 1 := by
  apply lowCounting_signG
  · refine ⟨⟨by decide, by decide, le_rfl, ?_⟩, by decide, by decide, by decide⟩
    have h : ⌈((110 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)⌉₊ = 22 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [degD, h]; decide
  · exact ⟨by decide, by decide⟩

example : SignG 10 220 2 := by
  apply lowCounting_signG
  · refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide, by decide⟩
    have h : ⌈((220 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)⌉₊ = 22 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [degD, h]; decide
  · exact ⟨by decide, by decide⟩

-- The lower endpoint of count65, on the forward side.
example : SignG 65 1430 1 := count65_signG _ _ _ CountBridge.count65_dom_example

-- At n = 22k + 1 the reversed shift is k − 1, its largest possible value.
private theorem ceil_shift : ⌈((1431 : ℕ) : ℝ) / ((65 : ℕ) : ℝ)⌉₊ = 23 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

example : Elementary.offset 65 1431 = 64 := by rw [Elementary.offset, ceil_shift]

private theorem shifted_node : Owner.count65.dom 65 1431 1407 := by
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide, by decide, Or.inl ?_⟩
  · rw [degD, ceil_shift]; decide
  · rw [jAct, if_neg (by unfold Forward; norm_num), degD, ceil_shift]

example : SignG 65 1431 1407 := count65_signG _ _ _ shifted_node

-- Select the reversed implication itself, ruling out a vacuous test.
example :
    CountBridge.oppSum (fun s => (CountBridge.Ehat 65 1431 s : ℝ) *
      (1 / gridR 65 1431 1407 ^ 65) ^ s) 1 <
    (CountBridge.Ehat 65 1431 1 : ℝ) * (1 / gridR 65 1431 1407 ^ 65) ^ 1 := by
  have hr : 1 < gridR 65 1431 1407 :=
    (CountBridge.one_lt_gridR_iff (by decide) (by decide) shifted_node.1.2.2.2).mpr (by decide)
  have h := (count65 65 1431 1407 shifted_node).2 hr
  rw [show degD 65 1431 - 1407 = 1 by rw [degD, ceil_shift]] at h
  exact h

-- The largest possible active index, admitted by the curvature condition alone.
example : SignG 128 25600 10 := by
  apply count65_signG
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, by decide, by decide, by decide,
    Or.inr (Or.inr ?_)⟩
  · have h : ⌈((25600 : ℕ) : ℝ) / ((128 : ℕ) : ℝ)⌉₊ = 200 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [degD, h]; decide
  · norm_num [lam, uAct, Forward, ratio]
