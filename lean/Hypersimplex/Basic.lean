/-
This file only checks that the project builds against the pinned Mathlib.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Hypersimplex

/-- A placeholder statement: a nonzero real polynomial has at most `natDegree` roots. -/
theorem card_roots_le (p : Polynomial ℝ) : Multiset.card p.roots ≤ p.natDegree :=
  Polynomial.card_roots' p

end Hypersimplex
