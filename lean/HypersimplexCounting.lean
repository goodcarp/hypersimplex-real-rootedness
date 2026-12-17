import HypersimplexIntervals

/-!
# The lowCounting and count65 fields of the hypersimplex proof

The two entry points are `Hypersimplex.Capstone.lowCounting` and
`Hypersimplex.Capstone.count65`. Each has exactly the corresponding
field type in `SuppliedWith`, without taking that structure as an argument.
`capstone_intervals_after_counting` uses the other twenty fields.

Replace each capped composition count by its uncapped majorant. Bound
the two tails there, then pay for the cap only at the centre. A finite
rational check at N = 22 k works for every n ≥ N. In reverse we keep
the actual degree shift k ⌈n/k⌉ − n through the comparison.
-/

/-! ## Counts before and after imposing the coordinate caps -/

namespace Hypersimplex.Elementary
noncomputable section

/-- Number of weak compositions into n parts, as a real number. -/
def U (n v : ℕ) : ℝ := ((n + v - 1).choose (n - 1) : ℝ)

/-- Number of such compositions with every coordinate at most t. -/
def C (n t v : ℕ) : ℝ := ((LatticeCount.capped n t v).card : ℝ)

/-- The offset a is zero forward and k⌈n/k⌉−n in reverse. -/
def W (k n a : ℕ) (r : ℝ) (s : ℕ) : ℝ := U n (k*s+a) * (r^k)^s

/-- Upper bound on the ratio toward larger indices. -/
def up (k N A B : ℕ) (S : ℝ) : ℝ :=
  ((B : ℝ) / (S * (N + A))) ^ k *
    ((N + A).ascFactorial k / ((B + 1).ascFactorial k : ℝ))

/-- Upper bound on the ratio toward smaller indices. -/
def down (k N A B : ℕ) : ℝ :=
  (((N : ℝ) + A) / B) ^ k *
    (B.descFactorial k / ((N + A - 1).descFactorial k : ℝ))

end
end Hypersimplex.Elementary

/-! ## The range of the active index and monotonicity of the loss -/

namespace Hypersimplex.Elementary
open Ownership

/-- The active index is integral, but the reversed coordinate need not be. -/
lemma active_le_coordinate {k n j : ℕ} (hj : j < degD k n) :
    (jAct k n j : ℝ) ≤ uAct k n j := by
  by_cases h : Forward k n j
  · exact (uAct_forward h).ge
  rw [uAct_reversed h hj]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (Nat.le_ceil _))

/-- Every actual count65 node gives an index in the finite budget check. -/
theorem count65_range {k n j : ℕ} (hd : Owner.count65.dom k n j) :
    65 ≤ k ∧ k ≤ 128 ∧ 1 ≤ jAct k n j ∧ 12 * jAct k n j < k := by
  obtain ⟨⟨_, _, hj, hjD⟩, hk, hk', h22, hc⟩ := hd
  refine ⟨hk, hk', one_le_jAct hj hjD, ?_⟩
  rcases hc with h | h | h
  · omega
  · omega
  have hk0 : 0 < k := by omega
  have hc22 : 22 ≤ ratio k n := (le_ratio_iff hk0 22).mpr (by exact_mod_cast h22)
  have hc0 : 0 < ratio k n := by linarith
  have hu := (curvature_node hk0 hj hjD).1
  have hbig : 12 * (uAct k n j * (uAct k n j + ratio k n)) ≤ (n : ℝ) :=
    (le_div_iff₀ (mul_pos hu (add_pos hu hc0))).mp h
  have hmul := mul_le_mul_of_nonneg_right (active_le_coordinate hjD) hc0.le
  have hi : 12 * (jAct k n j : ℝ) < (k : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hc0.le
    rw [← n_eq_mul_ratio hk0]
    nlinarith [mul_pos hu hu]
  exact_mod_cast hi

/-- In the union bound the loss decreases with n. The first two powers
absorb the factor n and all remaining factors decrease separately. -/
theorem loss_decreases {N n B : ℝ} (hB : 1 ≤ B) (hBN : B ≤ N) (hN : N ≤ n)
    (d : ℕ) :
    n * (B / (n + B - 1)) ^ (d + 2) ≤ N * (B / (N + B - 1)) ^ (d + 2) := by
  have hN0 : 0 < N + B - 1 := by linarith
  have hn0 : 0 < n + B - 1 := by linarith
  have hprod : (B - 1) ^ 2 ≤ n * N := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcross : n * (N + B - 1) ^ 2 ≤ N * (n + B - 1) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hprod)]
  have hbase : n * (B / (n + B - 1)) ^ 2 ≤ N * (B / (N + B - 1)) ^ 2 := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀
      (pow_pos hn0 2) (pow_pos hN0 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hcross (sq_nonneg B)]
  rw [Nat.add_comm d 2, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  have hb : 0 < B := by linarith
  have hnpos : 0 < N := by linarith
  exact mul_le_mul hbase (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hb.le hN0 (by linarith)) _) (by positivity) (by positivity)

end Hypersimplex.Elementary

/-!
## The finite numerical step in the small-rank counting argument

For the 115 possible pairs of reduced rank k and counting
index i. We bound π² by 10 in the sine correction to make every constant
rational. The theorem `all_budgets` checks the adverse-end constants at
N = 22 k by ordinary kernel computation. `sincFloor_le` checks the direction
of the replacement.

The comparison below transfers these bounds to the actual counts.
-/

namespace Hypersimplex.Elementary.LowBudget

/-- The rational lower bound for the sine correction. -/
def sincFloor (k i : ℕ) : ℚ := 1 - 10 * (22 + (i : ℚ)) ^ 2 / (6 * (22 * (k : ℚ)) ^ 2)

theorem sincFloor_le {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (sincFloor k i : ℝ) ≤ 1 - (Real.pi * (1 + (i : ℝ) / 22) / k) ^ 2 / 6 := by
  have hpi := Real.pi_lt_d2
  norm_num at hpi
  have hsq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold sincFloor
  push_cast
  apply sub_le_sub_left
  calc
    _ = Real.pi ^ 2 * (22 + (i : ℝ)) ^ 2 / (6 * (22 * (k : ℝ)) ^ 2) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      (by positivity)

/-- Upper neighbor, written as a quotient of rising factorials.
The product over h = 1,…,k has factors M/(M+h) · (N+M+h−1)/(N+M).
The sine correction contributes an additional factor S^(−k). -/
def P (k i : ℕ) : ℚ :=
  let M := k * i
  let N := 22 * k
  ((M : ℚ) / (sincFloor k i * (N + M))) ^ k *
    ((N + M).ascFactorial k / ((M + 1).ascFactorial k : ℚ))

/-- Lower neighbor. The product has factors
(M−h+1)/M · (N+M)/(N+M−h) for h = 1,…,k. -/
def Q (k i : ℕ) : ℚ :=
  let M := k * i
  let N := 22 * k
  (((N : ℚ) + M) / M) ^ k *
    (M.descFactorial k / ((N + M - 1).descFactorial k : ℚ))

/-- Central cap correction. The second branch is used only at i = 2. -/
def L (k i : ℕ) : ℚ :=
  let M := k * i
  let N := 22 * k
  if i = 1 then (N.ascFactorial k : ℚ) / N.descFactorial k
  else 1 / (1 - N * ((M : ℚ) / (N + M - 1 : ℚ)) ^ 3)

/-- Sum of the two geometric tail bounds relative to the central term. -/
def budget (k i : ℕ) : ℚ :=
  L k i * (P k i / (1 - P k i) + Q k i / (1 - Q k i))

abbrev Good (k i : ℕ) : Prop :=
  0 < sincFloor k i ∧ sincFloor k i < 1 ∧ 0 < P k i ∧ P k i < 1 ∧
    0 < Q k i ∧ Q k i < 1 ∧ 0 < L k i ∧ budget k i < 3 / 10

set_option maxHeartbeats 3000000 in
private theorem first : ∀ t : Fin 60, Good (t.val + 5) 1 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem second : ∀ t : Fin 55, Good (t.val + 10) 2 := by
  decide +kernel

/-- All 60 first-index and 55 second-index budgets satisfy the strict bound. -/
theorem all_budgets {k i : ℕ} (hk : k ≤ 64) (hi : 1 ≤ i) (hj : i ≤ MassBridge.Jk k) :
    Good k i := by
  unfold MassBridge.Jk at hj
  have hcases : (5 ≤ k ∧ i = 1) ∨ (10 ≤ k ∧ i = 2) := by
    split_ifs at hj <;> omega
  rcases hcases with ⟨hk', rfl⟩ | ⟨hk', rfl⟩
  · simpa only [Nat.sub_add_cancel hk'] using first ⟨k - 5, by omega⟩
  · simpa only [Nat.sub_add_cancel hk'] using second ⟨k - 10, by omega⟩

/-- The numerical conclusion applied directly to a node of the lowCounting field. -/
theorem budget_at_node {k n i : ℕ} (hd : Ownership.Owner.low.dom k n i)
    (hc : MassBridge.LowCount k n i) : Good k i :=
  all_budgets hd.2.2.1 hd.1.2.2.1 hc.2

-- A check on the scale at the first allowed pair.
example : 29094 / 100000 < budget 5 1 ∧ budget 5 1 < 29095 / 100000 := by
  decide +kernel

end Hypersimplex.Elementary.LowBudget

/-!
## Rational bounds for the elementary comparison at ranks 65–128

Write i for the active index. Set N = 22k, A = ki and B = k(i+e), where e = 0
forward and e = 1 in reverse. Thus the uncapped central degree M is A forward
and A + k⌈n/k⌉ − n in reverse. These formulas use M ≤ B and N+A ≤ n+M.
The rational checks here feed into the uniform comparison below.
-/

namespace Hypersimplex.Elementary.LowMidBudget

def S (k i e : ℕ) : ℚ :=
  1 - 10 * (22 + (i : ℚ) + e) ^ 2 / (6 * (22 * (k : ℚ)) ^ 2)

/-- Upper ratio bound. Evaluate M/(M+h) at B and 1+(h−1)/(n+M) at N+A. -/
def P (k i e : ℕ) : ℚ :=
  let A := k * i
  let B := k * (i+e)
  let N := 22 * k
  ((B : ℚ) / (S k i e * (N + A))) ^ k *
    ((N + A).ascFactorial k / ((B + 1).ascFactorial k : ℚ))

/-- Lower ratio bound. Use (1−(h−1)/B)/(1−h/(N+A)) for h = 1,…,k. -/
def Q (k i e : ℕ) : ℚ :=
  let A := k * i
  let B := k * (i+e)
  let N := 22 * k
  (((N : ℚ) + A) / B) ^ k *
    (B.descFactorial k / ((N + A - 1).descFactorial k : ℚ))

/-- Cap correction. Count 0–1 vectors in the first two forward cases.
Otherwise use a union bound with exponent i+1 forward, 22 in reverse. -/
def L (k i e : ℕ) : ℚ :=
  let B := k * (i+e)
  let N := 22 * k
  if e = 0 ∧ i ≤ 2 then (N.ascFactorial B : ℚ) / N.descFactorial B
  else 1 / (1 - N * ((B : ℚ) / (N + B - 1 : ℚ)) ^ (if e = 0 then i+1 else 22))

def budget (k i e : ℕ) : ℚ :=
  L k i e * (P k i e / (1 - P k i e) + Q k i e / (1 - Q k i e))

abbrev Good (k i e : ℕ) : Prop :=
  0 < S k i e ∧ S k i e < 1 ∧ 0 < P k i e ∧ P k i e < 1 ∧
    0 < Q k i e ∧ Q k i e < 1 ∧ 0 < L k i e ∧
    budget k i e < (if e = 0 then 31 / 100 else 57 / 1000)

set_option maxHeartbeats 4000000 in
private theorem row1 : ∀ t : Fin 64, 12 * 1 < t.val + 65 →
    (Good (t.val + 65) 1 0 ∧ Good (t.val + 65) 1 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row2 : ∀ t : Fin 64, 12 * 2 < t.val + 65 →
    (Good (t.val + 65) 2 0 ∧ Good (t.val + 65) 2 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row3 : ∀ t : Fin 64, 12 * 3 < t.val + 65 →
    (Good (t.val + 65) 3 0 ∧ Good (t.val + 65) 3 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row4 : ∀ t : Fin 64, 12 * 4 < t.val + 65 →
    (Good (t.val + 65) 4 0 ∧ Good (t.val + 65) 4 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row5 : ∀ t : Fin 64, 12 * 5 < t.val + 65 →
    (Good (t.val + 65) 5 0 ∧ Good (t.val + 65) 5 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row6 : ∀ t : Fin 64, 12 * 6 < t.val + 65 →
    (Good (t.val + 65) 6 0 ∧ Good (t.val + 65) 6 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row7 : ∀ t : Fin 64, 12 * 7 < t.val + 65 →
    (Good (t.val + 65) 7 0 ∧ Good (t.val + 65) 7 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row8 : ∀ t : Fin 64, 12 * 8 < t.val + 65 →
    (Good (t.val + 65) 8 0 ∧ Good (t.val + 65) 8 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row9 : ∀ t : Fin 64, 12 * 9 < t.val + 65 →
    (Good (t.val + 65) 9 0 ∧ Good (t.val + 65) 9 1) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem row10 : ∀ t : Fin 64, 12 * 10 < t.val + 65 →
    (Good (t.val + 65) 10 0 ∧ Good (t.val + 65) 10 1) := by
  decide +kernel

/-- 480 possible (rank,index) pairs in each orientation. -/
theorem all_budgets {k i : ℕ} (hk : 65 ≤ k) (hk' : k ≤ 128) (hi : 1 ≤ i)
    (h : 12 * i < k) : Good k i 0 ∧ Good k i 1 := by
  have top : i ≤ 10 := by omega
  let t : Fin 64 := ⟨k - 65, by omega⟩
  have ht : t.val + 65 = k := Nat.sub_add_cancel hk
  interval_cases i
  · simpa only [ht] using row1 t (by omega)
  · simpa only [ht] using row2 t (by omega)
  · simpa only [ht] using row3 t (by omega)
  · simpa only [ht] using row4 t (by omega)
  · simpa only [ht] using row5 t (by omega)
  · simpa only [ht] using row6 t (by omega)
  · simpa only [ht] using row7 t (by omega)
  · simpa only [ht] using row8 t (by omega)
  · simpa only [ht] using row9 t (by omega)
  · simpa only [ht] using row10 t (by omega)

end Hypersimplex.Elementary.LowMidBudget

/-!
## The active radius between its rational bounds

Put M = k u, where u is the active (possibly nonintegral) coordinate.
The same estimate applies to the radius in the forward expansion and to
its reciprocal in the reversed expansion. Only the upper bound u ≤ b
enters the sine correction. No upper bound on n is needed.
-/

namespace Hypersimplex.Elementary

open Real

private theorem ratio_upper {x y S : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < S) (hc : S ≤ 1 - y ^ 2 / 6) :
    sin x / sin y ≤ x / (S * y) := by
  have hsy : S * y ≤ sin y := by
    have h := mul_le_mul_of_nonneg_right hc hy.le
    nlinarith only [h, Real.sin_gt_sub_cube hy]
  exact (div_le_div_of_nonneg_right (Real.sin_le hx.le)
    ((mul_pos hs hy).le.trans hsy)).trans
      (div_le_div_of_nonneg_left hx.le (mul_pos hs hy) hsy)

/-- Both estimates use the same actual degree M, before any rounding of
the shifted reverse coordinate to an integer bound. -/
theorem radius_bounds {k n M b : ℕ} {u r S : ℝ}
    (hk : 1 ≤ k) (hn : 22 * k ≤ n)
    (hu : 0 < u) (huc : u + n / k < (n : ℝ))
    (hM : (M : ℝ) = k * u) (hb : M ≤ k * b)
    (hr : r = Curvature.sineRatio n ((n : ℝ) / k) u)
    (hs : 0 < S) (hc : S ≤ 1 - (π * (1 + (b : ℝ) / 22) / k) ^ 2 / 6) :
    0 < r ∧ (M : ℝ) / (n + (M : ℝ)) ≤ r ∧
      r ≤ (M : ℝ) / (S * (n + (M : ℝ))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn22 : 22 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : 0 < (n : ℝ) / k := by positivity
  have hub : u ≤ b := by
    apply le_of_mul_le_mul_left _ hk0
    rw [← hM]
    exact_mod_cast hb
  have hang : (u + n / k) * π / n ≤ π * (1 + (b : ℝ) / 22) / k := by
    have hu' : u / n ≤ (b : ℝ) / (22 * k) :=
      (div_le_div_of_nonneg_right hub hn0.le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hn22)
    calc
      _ = π * (u / n + 1 / k) := by field_simp
      _ ≤ π * ((b : ℝ) / (22 * k) + 1 / k) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hu' _) pi_pos.le
      _ = _ := by field_simp; ring
  have hy : 0 < (u + n / k) * π / n := by positivity
  have hc' : S ≤ 1 - ((u + n / k) * π / n) ^ 2 / 6 := by
    have hsq := pow_le_pow_left₀ hy.le hang 2
    linarith only [hc, hsq]
  subst r
  refine ⟨Curvature.sineRatio_pos hu hc0 huc, ?_, ?_⟩
  · rw [hM]
    calc
      _ = u / (u + n / k) := by field_simp; ring
      _ ≤ _ := (Curvature.div_lt_sineRatio hu hc0 huc).le
  · rw [hM]
    unfold Curvature.sineRatio
    calc
      _ ≤ u * π / n / (S * ((u + n / k) * π / n)) :=
        ratio_upper (by positivity) hy hs hc'
      _ = _ := by field_simp; ring

end Hypersimplex.Elementary

/-!
## Identifying the two count sequences

At a reversed node the active degree is k (D − j) + (k ⌈n/k⌉ − n).
The shift in parentheses persists at index zero. It gives exactly the
coordinate used by the reciprocal sine ratio.
-/

namespace Hypersimplex.Elementary

open Ownership

/-- Degree shift after subtracting one from every interior coordinate. -/
noncomputable def offset (k n : ℕ) : ℕ := k * ⌈(n : ℝ) / k⌉₊ - n

theorem offset_lt {k n : ℕ} (hk : 1 ≤ k) : offset k n < k := by
  have h := LatticeCount.mul_ceil_lt (n := n) hk
  unfold offset
  omega

theorem forward_counts {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (s : ℕ) :
    (E k n s : ℝ) = C n s (k*s+0) := by
  rw [(CountBridge.capped_count_forward hk hkn s).2, C, Nat.add_zero]
  norm_cast

theorem reverse_counts {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (s : ℕ) :
    (CountBridge.Ehat k n s : ℝ) =
      C n (s + ⌈(n : ℝ) / k⌉₊ - 2) (k*s + offset k n) := by
  have hm := Reversal.two_le_ceil hk hkn
  have hmn := LatticeCount.le_mul_ceil (n := n) hk
  have hv : n ≤ k * (s + ⌈(n : ℝ) / k⌉₊) := by rw [Nat.mul_add]; omega
  rw [CountBridge.Ehat_eq_card hk hkn,
    LatticeCount.card_interior_eq_card_capped (by omega) hv,
    Nat.mul_add, Nat.add_sub_assoc hmn, C, offset]
  norm_cast

theorem reverse_degree {k n j : ℕ} (hk : 1 ≤ k) (hjD : j < degD k n) :
    ((k * (degD k n - j) + offset k n : ℕ) : ℝ) =
      k * ((n : ℝ) - n / k - j) := by
  have hmn := LatticeCount.le_mul_ceil (n := n) hk
  have hm : ⌈(n : ℝ) / k⌉₊ ≤ n := by unfold degD at hjD; omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjD.le, degD, Nat.cast_sub hm,
    offset, Nat.cast_sub hmn, Nat.cast_mul]
  field_simp
  ring

/-- The cap on reversed tuples is at least 21 at the central term.
Removing 22 units therefore overcounts the forbidden tuples. -/
theorem reverse_cap {k n i : ℕ} (hk : 1 ≤ k) (hn : 22*k ≤ n) (hi : 1 ≤ i) :
    22 ≤ (i + ⌈(n : ℝ) / k⌉₊ - 2) + 1 := by
  have h : (22 : ℝ) ≤ (n : ℝ) / k :=
    (le_ratio_iff hk 22).mpr (by exact_mod_cast hn)
  have hh := h.trans (Nat.le_ceil _)
  have h22 : 22 ≤ ⌈(n : ℝ) / k⌉₊ := by exact_mod_cast hh
  omega

end Hypersimplex.Elementary

/-!
## From the finite rational checks to real bounds

For each active index i let b be i forward or i+1 reversed. The unknown
degree lies between k i and k b. The neighboring ratios and central loss
are evaluated at N = 22 k, with no dependence on n.
-/

namespace Hypersimplex.Elementary
noncomputable section

def correction (k b : ℕ) : ℝ := (LowBudget.sincFloor k b : ℝ)

def binaryFactor (N v : ℕ) : ℝ := (N.ascFactorial v : ℝ) / N.descFactorial v

def lossFactor (N B d : ℕ) : ℝ :=
  1 / (1 - (N : ℝ) * ((B : ℝ) / (N + B - 1 : ℝ)) ^ d)

/-- The real inequalities needed by the two geometric series. -/
def Valid (k i b : ℕ) (L : ℝ) : Prop :=
  let P := up k (22*k) (k*i) (k*b) (correction k b)
  let Q := down k (22*k) (k*i) (k*b)
  0 < correction k b ∧ 0 < P ∧ P < 1 ∧ 0 < Q ∧ Q < 1 ∧ 0 < L ∧
    L * (P / (1-P) + Q / (1-Q)) < 1

private theorem from_rat {k i b : ℕ} {S P Q L : ℚ}
    (hS : (S : ℝ) = correction k b)
    (hP : (P : ℝ) = up k (22*k) (k*i) (k*b) (correction k b))
    (hQ : (Q : ℝ) = down k (22*k) (k*i) (k*b))
    (hs : 0 < S) (hp : 0 < P) (hp1 : P < 1) (hq : 0 < Q) (hq1 : Q < 1)
    (hl : 0 < L) (ht : L * (P / (1-P) + Q / (1-Q)) < 1) :
    Valid k i b (L : ℝ) := by
  unfold Valid
  dsimp only
  rw [← hP, ← hQ, ← hS]
  exact_mod_cast (show 0 < S ∧ 0 < P ∧ P < 1 ∧ 0 < Q ∧ Q < 1 ∧ 0 < L ∧
    L * (P / (1-P) + Q / (1-Q)) < 1 from ⟨hs, hp, hp1, hq, hq1, hl, ht⟩)

theorem low_valid {k i : ℕ} (h : LowBudget.Good k i) :
    Valid k i i (LowBudget.L k i : ℝ) := by
  obtain ⟨hs, _, hp, hp1, hq, hq1, hl, ht⟩ := h
  refine from_rat (S := LowBudget.sincFloor k i) (P := LowBudget.P k i)
    (Q := LowBudget.Q k i) rfl ?_ ?_ hs hp hp1 hq hq1 hl ?_
  · simp [LowBudget.P, up, correction]
  · simp [LowBudget.Q, down]
  · exact lt_trans ht (by norm_num)

theorem mid_valid {k i e : ℕ} (h : LowMidBudget.Good k i e) :
    Valid k i (i+e) (LowMidBudget.L k i e : ℝ) := by
  obtain ⟨hs, _, hp, hp1, hq, hq1, hl, ht⟩ := h
  have heq : (LowMidBudget.S k i e : ℝ) = correction k (i+e) := by
    simp [LowMidBudget.S, correction, LowBudget.sincFloor, add_assoc]
  refine from_rat (P := LowMidBudget.P k i e) (Q := LowMidBudget.Q k i e)
    heq ?_ ?_ hs hp hp1 hq hq1 hl ?_
  · simp [LowMidBudget.P, up, heq]
  · simp [LowMidBudget.Q, down]
  · exact lt_trans ht (by split <;> norm_num)

theorem low_L (k i : ℕ) : (LowBudget.L k i : ℝ) =
    if i = 1 then binaryFactor (22*k) (k*i) else lossFactor (22*k) (k*i) 3 := by
  by_cases hi : i = 1
  · subst i
    simp [LowBudget.L, binaryFactor]
  · simp [LowBudget.L, hi, lossFactor]

theorem mid_L_forward (k i : ℕ) : (LowMidBudget.L k i 0 : ℝ) =
    if i ≤ 2 then binaryFactor (22*k) (k*i) else lossFactor (22*k) (k*i) (i+1) := by
  by_cases hi : i ≤ 2 <;> simp [LowMidBudget.L, hi, binaryFactor, lossFactor]

theorem mid_L_reverse (k i : ℕ) : (LowMidBudget.L k i 1 : ℝ) =
    lossFactor (22*k) (k*(i+1)) 22 := by
  simp [LowMidBudget.L, lossFactor]

end
end Hypersimplex.Elementary

/-!
## Uncapped compositions and the cost of coordinate caps

All bounds hold uniformly in the number of coordinates. The two lower
bounds on the capped count use binary vectors and a union bound, respectively.
-/

namespace Hypersimplex.Elementary

open LatticeCount Finset

/-- Every coordinate of a composition is at most the total. -/
private theorem le_total {n v : ℕ} {a : Fin n → ℕ} (ha : ∑ j, a j = v)
    (i : Fin n) : a i ≤ v := by
  rw [← ha]
  exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem cap_le {n t v : ℕ} (hn : 1 ≤ n) : C n t v ≤ U n v := by
  unfold C U
  rw [← card_capped_one hn v]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨_, hsum⟩ := mem_capped.mp ha
  exact mem_capped.mpr ⟨le_total hsum, hsum⟩

/-- When t is positive, the binary vectors of weight v survive the cap. -/
private theorem binary_le {n t v : ℕ} (ht : 1 ≤ t) :
    (n.choose v : ℝ) ≤ C n t v := by
  have hcard : ((capped n 1 v).card : ℝ) = n.choose v := by
    rw [card_capped_eq_coeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  rw [← hcard]
  unfold C
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨h, hsum⟩ := mem_capped.mp ha
  exact mem_capped.mpr ⟨fun i => (h i).trans ht, hsum⟩

/-- The ratio of rising and falling factorials decreases with n. -/
private theorem factorial_cross {n N v : ℕ} (hv : v ≤ N) (hn : N ≤ n) :
    n.ascFactorial v * N.descFactorial v ≤ N.ascFactorial v * n.descFactorial v := by
  induction v with
  | zero => simp
  | succ i ih =>
    have hi : i ≤ N := by omega
    have hx : (n + i) * (N - i) ≤ (N + i) * (n - i) := by
      have h₁ : N = N - i + i := by omega
      have h₂ : n = n - i + i := by omega
      have h₃ : N - i ≤ n - i := by omega
      nlinarith only [congrArg (fun z => z * (n - i)) h₁,
        congrArg (fun z => z * (N - i)) h₂, Nat.mul_le_mul_left i h₃]
    rw [Nat.ascFactorial_succ, Nat.descFactorial_succ, Nat.ascFactorial_succ,
      Nat.descFactorial_succ, mul_mul_mul_comm, mul_mul_mul_comm (N+i)]
    exact Nat.mul_le_mul hx (ih hi)

theorem central_binary {n N t v : ℕ} (ht : 1 ≤ t) (hv : v ≤ N) (hN : 1 ≤ N)
    (hn : N ≤ n) :
    U n v ≤ ((N.ascFactorial v : ℝ) / N.descFactorial v) * C n t v := by
  have hnn : 1 ≤ n := hN.trans hn
  have hcross := factorial_cross hv hn
  rw [Nat.ascFactorial_eq_factorial_mul_choose' n, Nat.descFactorial_eq_factorial_mul_choose n,
    mul_assoc, mul_left_comm (N.ascFactorial v)] at hcross
  have hnat := Nat.le_of_mul_le_mul_left hcross (Nat.factorial_pos v)
  have hp : (0 : ℝ) < N.descFactorial v := by exact_mod_cast Nat.descFactorial_pos.mpr hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (binary_le ht) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  unfold U
  rw [Nat.choose_symm_of_eq_add (show n + v - 1 = (n - 1) + v by omega)]
  exact_mod_cast hnat

/-- Add d units in coordinate i. -/
private def restore {n : ℕ} (d : ℕ) (i : Fin n) (a : Fin n → ℕ) : Fin n → ℕ :=
  fun j => a j + if j = i then d else 0

/-- Every violating vector occurs in at least one of the n images obtained by
adding d units in one coordinate to a composition of v−d. -/
private theorem composition_cover {n t v d : ℕ} (ht : d ≤ t + 1) :
    capped n v v ⊆ capped n t v ∪
      univ.biUnion (fun i : Fin n => (capped n (v-d) (v-d)).image (restore d i)) := by
  intro a ha
  have hsum := (mem_capped.mp ha).2
  by_cases h : ∀ i, a i ≤ t
  · exact mem_union.mpr (.inl (mem_capped.mpr ⟨h, hsum⟩))
  push Not at h
  obtain ⟨i, hi⟩ := h
  let b : Fin n → ℕ := fun j => a j - if j = i then d else 0
  have hab : restore d i b = a := by
    funext j
    dsimp [restore, b]
    split_ifs with hji
    · subst j
      omega
    · omega
  have htotal : (∑ j, b j) + d = v := by
    have he : ∑ j, restore d i b j = v := by rw [hab, hsum]
    simpa [restore, sum_add_distrib] using he
  have hb : ∑ j, b j = v - d := by omega
  exact mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨i, mem_univ i, mem_image.mpr ⟨b, mem_capped.mpr ⟨le_total hb, hb⟩, hab⟩⟩))

/-- Dropping the cap and covering every bad vector by a choice of coordinate. -/
private theorem composition_union {n t v d : ℕ} (hn : 1 ≤ n) (ht : d ≤ t + 1) :
    U n v ≤ C n t v + n * U n (v-d) := by
  have hcover := (card_le_card (composition_cover (n := n) (v := v) ht)).trans
    (card_union_le _ _)
  have hsum : (univ.biUnion (fun i : Fin n =>
      (capped n (v-d) (v-d)).image (restore d i))).card ≤
      n * (capped n (v-d) (v-d)).card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : Fin n, (capped n (v-d) (v-d)).card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp
  unfold U C
  rw [← card_capped_one hn v, ← card_capped_one hn (v-d)]
  exact_mod_cast hcover.trans (Nat.add_le_add_left hsum _)

/-- Removing one unit reduces the number of uncapped vectors by a factor
at most B/(n+B−1), provided the old total is at most B. -/
private theorem remove_one {n B w : ℕ} (hn : 1 ≤ n) (hw : w + 1 ≤ B) :
    U n w ≤ ((B : ℝ) / (n + B - 1 : ℝ)) * U n (w+1) := by
  have hstep : U n w * (n + (w : ℝ)) = U n (w+1) * ((w : ℝ) + 1) := by
    have h := Nat.choose_mul_succ_eq (n + w - 1) (n - 1)
    rw [show n + w - 1 + 1 = n + w by omega,
      show n + w - (n - 1) = w + 1 by omega] at h
    unfold U
    rw [show n + (w+1) - 1 = n + w by omega]
    exact_mod_cast h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw' : (w : ℝ) + 1 ≤ B := by exact_mod_cast hw
  have hden : 0 < (n : ℝ) + w := by linarith [show (0 : ℝ) ≤ w from Nat.cast_nonneg _]
  calc
    U n w = (((w : ℝ) + 1) / (n + w : ℝ)) * U n (w+1) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden.ne', hstep, mul_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold U; positivity)
      rw [div_le_div_iff₀ hden (by linarith [show (0 : ℝ) ≤ w from Nat.cast_nonneg _])]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hw')]

private theorem remove_many {n B v d : ℕ} (hn : 1 ≤ n) (hv : v ≤ B) (hdv : d ≤ v) :
    U n (v-d) ≤ ((B : ℝ) / (n + B - 1 : ℝ)) ^ d * U n v := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ ((B : ℝ) / (n + B - 1 : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg _])
  induction d with
  | zero => simp
  | succ d ih =>
    have he : v - (d + 1) + 1 = v - d := by omega
    refine (remove_one (w := v - (d + 1)) (B := B) hn (by omega)).trans ?_
    rw [he, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) hq

/-- Bound the loss from vectors having a coordinate above t. The condition
d ≤ t + 1 allows the threshold d to stay fixed as the cap grows. -/
theorem central_loss {n N t v B d : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) (hv : v ≤ B)
    (hB : B ≤ N) (hd : 2 ≤ d) (hdv : d ≤ v) (ht : d ≤ t + 1)
    (hp : 0 < 1 / (1 - (N:ℝ) * ((B:ℝ) / (N+B-1 : ℝ)) ^ d)) :
    U n v ≤ (1 / (1 - (N:ℝ) * ((B:ℝ) / (N+B-1 : ℝ)) ^ d)) * C n t v := by
  have hdec := loss_decreases (B := (B:ℝ)) (N := (N:ℝ)) (n := (n:ℝ))
    (by exact_mod_cast (show 1 ≤ B by omega)) (by exact_mod_cast hB)
    (by exact_mod_cast hn) (d-2)
  rw [Nat.sub_add_cancel hd] at hdec
  have hnn := hN.trans hn
  have hcost : (n:ℝ) * U n (v-d) ≤
      ((N:ℝ) * ((B:ℝ) / (N+B-1 : ℝ)) ^ d) * U n v := by
    refine (mul_le_mul_of_nonneg_left (remove_many hnn hv hdv) (Nat.cast_nonneg n)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdec (by unfold U; positivity)
  have hu := composition_union (v := v) hnn ht
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (one_div_pos.mp hp)]
  linarith only [hu, hcost]

end Hypersimplex.Elementary

/-!
## Two geometric bounds for the uncapped weights

Write M = k i + a. The active radius is compared with M / (n + M)
before replacing M by its upper bound B and n + M by its lower bound N + A.
This order of operations keeps the two bounds valid for a variable offset.
-/

namespace Hypersimplex.Elementary
open Finset
noncomputable section

private theorem step_U {n : ℕ} (hn : 1 ≤ n) (v : ℕ) :
    U n (v+1) * ((v:ℝ)+1) = U n v * (n+(v:ℝ)) := by
  have h := Nat.choose_mul_succ_eq (n+v-1) (n-1)
  rw [show n+v-1+1 = n+v by omega, show n+v-(n-1) = v+1 by omega] at h
  unfold U
  rw [show n+(v+1)-1 = n+v by omega]
  exact_mod_cast h.symm

private theorem U_right {n : ℕ} (hn : 1 ≤ n) (v k : ℕ) :
    U n (v+k) = (∏ t ∈ range k, ((n:ℝ)+v+t)/((v:ℝ)+1+(t:ℝ))) * U n v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_right_comm, ← ih, ← Nat.add_assoc]
    rw [← mul_div_assoc]
    apply (eq_div_iff (by positivity : (v:ℝ)+1+k ≠ 0)).mpr
    have h := step_U hn (v+k)
    push_cast at h
    rwa [show (v:ℝ)+1+k = v+k+1 by ring, add_assoc (n:ℝ)]

private theorem U_left {n : ℕ} (hn : 1 ≤ n) (v k : ℕ) (hkv : k ≤ v) :
    U n (v-k) = (∏ t ∈ range k, ((v:ℝ)-t)/((n:ℝ)+v-1-(t:ℝ))) * U n v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_right_comm, ← ih (by omega)]
    have h : 0 < (n:ℝ)+v-1-k := by
      have hnv : (k:ℝ)+1 < (n:ℝ)+v := by exact_mod_cast (show k+1 < n+v by omega)
      linarith
    rw [← mul_div_assoc]
    apply (eq_div_iff h.ne').mpr
    have hs := step_U hn (v-(k+1))
    rw [show v-(k+1)+1 = v-k by omega, Nat.cast_sub hkv] at hs
    push_cast at hs
    rw [show (n:ℝ)+v-1-k = n+(v-(k+1):ℝ) by ring,
        show (v:ℝ)-k = (v:ℝ)-(k+1)+1 by ring]
    exact hs.symm

/-- The factor at an index to the right is largest at the centre.
After cancellation the two residual factors can be bounded separately. -/
private theorem right_factor {n m v b d r S t : ℝ}
    (hn : 1 ≤ n) (hm : 0 < m) (hv : m ≤ v) (hb : m ≤ b)
    (hd : 0 < d) (hd' : d ≤ n+m) (hr : r ≤ m/(S*(n+m)))
    (hS : 0 < S) (ht : 0 ≤ t) :
    r * ((n+v+t)/(v+1+t)) ≤ b/(S*d) * ((d+t)/(b+1+t)) := by
  have hv' : 0 < v := hm.trans_le hv
  have hb' : 0 < b := hm.trans_le hb
  have hn' : 0 < n := by linarith
  have h₁ : (n+v+t)/(v+1+t) ≤ (n+m+t)/(m+1+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hv)]
  have h₂ : m/(m+1+t) ≤ b/(b+1+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hb, mul_le_mul_of_nonneg_right hb ht]
  have h₃ : 1 + t/(n+m) ≤ 1 + t/d :=
    add_le_add_right (div_le_div_of_nonneg_left ht hd hd') _
  calc
    _ ≤ m/(S*(n+m)) * ((n+m+t)/(m+1+t)) :=
      mul_le_mul hr h₁ (by positivity) (by positivity)
    _ = m/(m+1+t) * (1 + t/(n+m)) / S := by field_simp
    _ ≤ b/(b+1+t) * (1 + t/d) / S :=
      div_le_div_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by positivity)) hS.le
    _ = _ := by field_simp

/-- The ratio in the opposite direction increases as one approaches the centre.
All subtractions are of strictly smaller positive quantities, except possibly t = 0. -/
private theorem left_factor {n m v b d r t : ℝ}
    (hn : 1 ≤ n) (ht : 0 ≤ t) (hv : t < v) (hvm : v ≤ m) (hb : m ≤ b)
    (hd : 1+t < d) (hd' : d ≤ n+m) (hr : 0 < r) (hrl : m/(n+m) ≤ r) :
    1/r * ((v-t)/(n+v-1-t)) ≤ d/b * ((b-t)/(d-1-t)) := by
  have hm : 0 < m := (ht.trans_lt hv).trans_le hvm
  have hb' : 0 < b := hm.trans_le hb
  have hn' : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hwn : 0 < n+v-1-t := by linarith
  have hmn : 0 < n+m-1-t := by linarith
  have hdn : 0 < d-1-t := by linarith
  have h₀ : 1/r ≤ (n+m)/m := by
    rw [div_le_div_iff₀ hr hm, one_mul, mul_comm (n+m)]
    exact (div_le_iff₀ (by positivity)).mp hrl
  have h₁ : (v-t)/(n+v-1-t) ≤ (m-t)/(n+m-1-t) := by
    rw [div_le_div_iff₀ hwn hmn]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hvm)]
  have h₂ : (m-t)/m ≤ (b-t)/b := by
    rw [div_le_div_iff₀ hm hb']
    nlinarith only [mul_le_mul_of_nonneg_left hb ht]
  have h₃ : (n+m)/(n+m-1-t) ≤ d/(d-1-t) := by
    rw [div_le_div_iff₀ hmn hdn]
    nlinarith only [hd', mul_le_mul_of_nonneg_left hd' ht]
  calc
    _ ≤ (n+m)/m * ((m-t)/(n+m-1-t)) :=
      mul_le_mul h₀ h₁ (div_nonneg (by linarith) hwn.le) (by positivity)
    _ = (m-t)/m * ((n+m)/(n+m-1-t)) := by ring
    _ ≤ (b-t)/b * (d/(d-1-t)) :=
      mul_le_mul h₂ h₃ (by positivity) (div_nonneg (by linarith) hb'.le)
    _ = _ := by ring

private theorem up_product (k N A B : ℕ) (S : ℝ) :
    up k N A B S =
      ∏ t ∈ range k, (B:ℝ)/(S*(N+A)) * (((N:ℝ)+A+t)/((B:ℝ)+1+t)) := by
  rw [up, Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, prod_mul_distrib, prod_const, card_range, prod_div_distrib]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem down_product {k N A B : ℕ} (hN : 1 ≤ N) (hA : k ≤ A)
    (hB : k ≤ B) :
    down k N A B =
      ∏ t ∈ range k, ((N:ℝ)+A)/B * (((B:ℝ)-t)/((N:ℝ)+A-1-t)) := by
  rw [down, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, prod_mul_distrib, prod_const, card_range, ← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [Nat.cast_sub (show t ≤ B by omega), Nat.cast_sub (show t ≤ N+A-1 by omega),
    Nat.cast_sub (show 1 ≤ N+A by omega), Nat.cast_add, Nat.cast_one]

private theorem W_right {n : ℕ} (hn : 1 ≤ n) (k a : ℕ) (r : ℝ) (s : ℕ) :
    W k n a r (s+1) =
      (∏ t ∈ range k, r * (((n:ℝ)+↑(k*s+a : ℕ)+t)/((↑(k*s+a : ℕ):ℝ)+1+t))) * W k n a r s := by
  unfold W
  rw [show k*(s+1)+a = (k*s+a)+k by ring, U_right hn, pow_succ,
      prod_mul_distrib, prod_const, card_range]
  ring

private theorem W_left {n : ℕ} (hn : 1 ≤ n) (k a : ℕ) {r : ℝ} (hr : 0 < r) (s : ℕ) :
    W k n a r s =
      (∏ t ∈ range k, 1/r * (((↑(k*(s+1)+a : ℕ):ℝ)-t)/((n:ℝ)+↑(k*(s+1)+a : ℕ)-1-t))) *
        W k n a r (s+1) := by
  have hv : k ≤ k*(s+1)+a := by rw [Nat.mul_succ]; omega
  have hu := U_left hn _ _ hv
  rw [show k*(s+1)+a-k = k*s+a by rw [Nat.mul_succ]; omega] at hu
  unfold W
  rw [hu, pow_succ, prod_mul_distrib, prod_const, card_range, div_pow, one_pow]
  field_simp

/-- Bound the uncapped weights in both directions from i. When these
two multipliers are below one the tails decay geometrically. -/
theorem neighbor_bounds {k n a i N A B : ℕ} {r S : ℝ}
    (hk : 1 ≤ k) (hi : 1 ≤ i) (hN : 1 ≤ N) (hn : N ≤ n)
    (ha : A ≤ k*i+a) (hb : k*i+a ≤ B) (hA : k ≤ A) (hr : 0 < r) (hS : 0 < S)
    (hrl : ((k*i+a : ℕ):ℝ) / (n + ((k*i+a : ℕ):ℝ)) ≤ r)
    (hru : r ≤ ((k*i+a : ℕ):ℝ) / (S * (n + ((k*i+a : ℕ):ℝ)))) :
    (∀ s, i ≤ s → W k n a r (s+1) ≤ up k N A B S * W k n a r s) ∧
    (∀ s, s < i → W k n a r s ≤ down k N A B * W k n a r (s+1)) := by
  have hn₁ := hN.trans hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have hm' : 0 < ((k*i+a : ℕ):ℝ) := by positivity
  have hd' : (N:ℝ)+A ≤ n+((k*i+a : ℕ):ℝ) := by exact_mod_cast Nat.add_le_add hn ha
  have hB' : ((k*i+a : ℕ):ℝ) ≤ B := by exact_mod_cast hb
  have hW : ∀ s, 0 ≤ W k n a r s := by intro s; unfold W U; positivity
  constructor
  · intro s hs
    rw [W_right hn₁, up_product]
    apply mul_le_mul_of_nonneg_right _ (hW _)
    apply prod_le_prod (by intros; positivity)
    intro t _
    have hv : ((k*i+a : ℕ):ℝ) ≤ ((k*s+a : ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left k hs) (le_refl a)
    exact right_factor hn' hm' hv hB' (by positivity) hd' hru hS (by positivity)
  · intro s hs
    rw [W_left hn₁ k a hr s, down_product hN hA (by omega)]
    apply mul_le_mul_of_nonneg_right _ (hW _)
    have hv : k ≤ k*(s+1)+a := by rw [Nat.mul_succ]; omega
    have ht' : ∀ t ∈ range k, (t:ℝ) < ((k*(s+1)+a : ℕ):ℝ) := by
      intro t ht
      exact_mod_cast (mem_range.mp ht).trans_le hv
    apply prod_le_prod
    · intro t ht
      have := ht' t ht
      exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
    intro t ht
    have hm : ((k*(s+1)+a : ℕ):ℝ) ≤ ((k*i+a : ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left k hs) (le_refl a)
    have hd : 1 + (t:ℝ) < (N:ℝ)+A := by
      have := mem_range.mp ht
      exact_mod_cast (show 1+t < N+A by omega)
    exact left_factor hn' (by positivity) (ht' t ht) hm hB' hd hd' hr hrl

end
end Hypersimplex.Elementary

/-!
## A two-sided ratio test for the counting argument

The majorant may exceed the true count at the central index. Charge that
loss only once, after summing the two tails. Every off-centre term is
charged, so this version works without a parity refinement.
-/

namespace Hypersimplex.Elementary

open Finset

/-- A common geometric bound for forward and reversed counts.
The left tail stops at zero. The right tail is summable by comparison. -/
theorem geometric_opposite {F V : ℕ → ℝ} {P Q L : ℝ} {i : ℕ}
    (hf : ∀ s, 0 ≤ F s) (hc : 0 < F i) (hmaj : ∀ s, F s ≤ V s)
    (hl : V i ≤ L * F i)
    (hup : ∀ s, i ≤ s → V (s+1) ≤ P * V s)
    (hdn : ∀ s, s < i → V s ≤ Q * V (s+1))
    (hp : 0 < P) (hp1 : P < 1) (hq : 0 < Q) (hq1 : Q < 1)
    (hbudget : L * (P / (1-P) + Q / (1-Q)) < 1) :
    CountBridge.oppSum F i < F i := by
  let A (s : ℕ) := if Odd (s + i) then F s else 0
  have hv (s : ℕ) : 0 ≤ V s := (hf s).trans (hmaj s)
  have ha (s : ℕ) : 0 ≤ A s := by
    unfold A
    split
    · exact hf s
    · exact le_rfl
  have hav (s : ℕ) : A s ≤ V s := by
    unfold A
    split
    · exact hmaj s
    · exact hv s
  have hai : A i = 0 := if_neg (Nat.not_odd_iff_even.mpr ⟨i, rfl⟩)
  -- Transport the bound on the finite prefix to the next index.
  have hleft (m : ℕ) (hm : m ≤ i) : ∑ s ∈ range m, A s ≤ V m * (Q / (1-Q)) := by
    induction m with
    | zero =>
      rw [sum_range_zero]
      exact mul_nonneg (hv 0) (div_nonneg hq.le (sub_nonneg.mpr hq1.le))
    | succ m ih =>
      rw [sum_range_succ]
      calc
        _ ≤ V m * (Q / (1-Q)) + V m := add_le_add (ih (by omega)) (hav m)
        _ = V m / (1-Q) := by
          field_simp [(sub_pos.mpr hq1).ne']
          ring
        _ ≤ (Q * V (m+1)) / (1-Q) :=
          div_le_div_of_nonneg_right (hdn m hm) (sub_nonneg.mpr hq1.le)
        _ = V (m+1) * (Q / (1-Q)) := by ring
  -- Compare the right tail, beginning one step past the centre.
  have hright (s : ℕ) : V (s + (i+1)) ≤ (V i * P) * P ^ s := by
    induction s with
    | zero =>
      rw [zero_add, pow_zero, mul_one, mul_comm]
      exact hup i le_rfl
    | succ s ih =>
      rw [Nat.succ_add]
      calc
        _ ≤ P * V (s + (i+1)) := hup _ (by omega)
        _ ≤ P * (V i * P * P ^ s) := mul_le_mul_of_nonneg_left ih hp.le
        _ = _ := by rw [pow_succ]; ring
  have hg : Summable (fun s : ℕ => (V i * P) * P ^ s) :=
    (summable_geometric_of_lt_one hp.le hp1).mul_left _
  have hterm (s : ℕ) : A (s + (i+1)) ≤ (V i * P) * P ^ s :=
    (hav _).trans (hright s)
  have ht : Summable (fun s => A (s + (i+1))) :=
    Summable.of_nonneg_of_le (fun s => ha _) hterm hg
  have hs : Summable A := (summable_nat_add_iff (i+1)).mp ht
  have htail : ∑' s, A (s + (i+1)) ≤ ∑' s : ℕ, (V i * P) * P ^ s :=
    ht.tsum_le_tsum hterm hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hp.le hp1] at htail
  change ∑' s, A s < F i
  rw [← hs.sum_add_tsum_nat_add (i+1), sum_range_succ, hai, add_zero]
  calc
    _ ≤ V i * (Q / (1-Q)) + (V i * P) * (1-P)⁻¹ :=
      add_le_add (hleft i le_rfl) htail
    _ = V i * (P / (1-P) + Q / (1-Q)) := by simp only [div_eq_mul_inv]; ring
    _ ≤ L * F i * (P / (1-P) + Q / (1-Q)) :=
      mul_le_mul_of_nonneg_right hl (add_nonneg
        (div_nonneg hp.le (sub_nonneg.mpr hp1.le))
        (div_nonneg hq.le (sub_nonneg.mpr hq1.le)))
    _ = L * (P / (1-P) + Q / (1-Q)) * F i := by ring
    _ < F i := (mul_lt_mul_of_pos_right hbudget hc).trans_eq (one_mul _)

end Hypersimplex.Elementary

/-!
## A common central-term comparison for the two counting fields

The rational checks depend only on rank and active index. This section
transfers them to the actual lattice counts for every n ≥ 22 k.
-/

namespace Hypersimplex.Elementary
open Ownership CountBridge

/-- A capped sequence with the prescribed central loss is dominated off
centre by the two geometric tails of the uncapped sequence. -/
theorem comparison {k n i a b : ℕ} {u r L : ℝ} {t : ℕ → ℕ} {f : ℕ → ℝ}
    (hk : 1 ≤ k) (hn : 22*k ≤ n) (hi : 1 ≤ i)
    (hu : 0 < u) (huc : u + n / k < (n : ℝ))
    (hM : ((k*i+a : ℕ) : ℝ) = k * u) (hb : k*i+a ≤ k*b)
    (hr : r = Curvature.sineRatio n ((n : ℝ) / k) u)
    (hf : ∀ s, f s = C n (t s) (k*s+a)) (hfi : 1 ≤ f i)
    (hv : Valid k i b L)
    (hcenter : 0 < L → U n (k*i+a) ≤ L * C n (t i) (k*i+a)) :
    oppSum (fun s => f s * (r^k)^s) i < f i * (r^k)^i := by
  obtain ⟨hs, hp, hp1, hq, hq1, hl, ht⟩ := hv
  obtain ⟨hr0, hrl, hru⟩ := radius_bounds hk hn hu huc hM hb hr hs
    (LowBudget.sincFloor_le hk b)
  have hN : 1 ≤ 22*k := by omega
  have hA : k ≤ k*i := by simpa using Nat.mul_le_mul_left k hi
  obtain ⟨hup, hdn⟩ := neighbor_bounds hk hi hN hn (Nat.le_add_right (k*i) a)
    hb hA hr0 hs hrl hru
  refine geometric_opposite (V := W k n a r) ?_ ?_ ?_ ?_ hup hdn hp hp1 hq hq1 ht
  · intro s
    rw [hf s, C]
    positivity
  · exact mul_pos (lt_of_lt_of_le zero_lt_one hfi) (pow_pos (pow_pos hr0 _) _)
  · intro s
    rw [hf s, W]
    exact mul_le_mul_of_nonneg_right (cap_le (hN.trans hn)) (by positivity)
  · rw [hf i, W, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcenter hl) (by positivity)

/-- In the forward expansion the shift vanishes and the cap is the index. -/
theorem forward_comparison {k n i : ℕ} {L : ℝ} (hk : 1 ≤ k) (hn : 22*k ≤ n)
    (hi : 1 ≤ i) (hiD : i < degD k n) (hv : Valid k i i L)
    (hcenter : 0 < L → U n (k*i) ≤ L * C n i (k*i)) :
    oppSum (fun s => (E k n s : ℝ) * (gridR k n i ^ k) ^ s) i <
      (E k n i : ℝ) * (gridR k n i ^ k) ^ i := by
  have hkn : k ≤ n := by omega
  have huc := Reversal.node_add_c_lt (k := k) (n := n) hi
    (by unfold degD at hiD; omega)
  exact comparison (u := (i : ℝ)) (a := 0) (t := id)
    (f := fun s => (E k n s : ℝ)) (r := gridR k n i)
    hk hn hi (by exact_mod_cast hi) huc (by simp) (by simp) rfl
    (forward_counts hk hkn) (by exact_mod_cast one_le_E hk hkn i) hv hcenter

/-- The larger value i+1 is used only as an upper bound on u. The actual
counts keep the shift k⌈n/k⌉−n even at the first term. -/
theorem reverse_comparison {k n j : ℕ} {L : ℝ} (hk : 2 ≤ k) (hn : 22*k ≤ n)
    (hj : 1 ≤ j) (hjD : j < degD k n)
    (hv : Valid k (degD k n - j) (degD k n - j + 1) L)
    (hcenter : 0 < L →
      U n (k*(degD k n - j) + offset k n) ≤ L *
        C n (degD k n - j + ⌈(n : ℝ) / k⌉₊ - 2) (k*(degD k n - j) + offset k n)) :
    oppSum (fun s => (Ehat k n s : ℝ) * (1 / gridR k n j ^ k) ^ s) (degD k n - j) <
      (Ehat k n (degD k n - j) : ℝ) * (1 / gridR k n j ^ k) ^ (degD k n - j) := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k < n := by omega
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have huc := Reversal.node_add_c_lt (k := k) (n := n) hj
    (by unfold degD at hjD; omega)
  have hb : k*(degD k n - j) + offset k n ≤ k*(degD k n - j + 1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (le_refl _) (offset_lt hk1).le
  have h := comparison (u := (n : ℝ) - n/k - j) (a := offset k n)
    (t := fun s => s + ⌈(n : ℝ) / k⌉₊ - 2)
    (f := fun s => (Ehat k n s : ℝ)) (r := 1 / gridR k n j)
    hk1 hn (show 1 ≤ degD k n - j by omega)
    (by linarith) (by linarith) (reverse_degree hk1 hjD) hb
    (Reversal.one_div_gridR (by omega) j) (reverse_counts hk1 hkn)
    (by exact_mod_cast one_le_Ehat hk (by omega : 2*k ≤ n) (degD k n - j)) hv hcenter
  simpa only [div_pow, one_pow] using h

end Hypersimplex.Elementary

/-! ## Discharging the two original fields -/

namespace Hypersimplex.Capstone
open Elementary Ownership

private theorem degree_bound {i : ℕ} (k : ℕ) (hi : i ≤ 22) : k*i ≤ 22*k := by
  rw [Nat.mul_comm 22]
  exact Nat.mul_le_mul_left k hi

/-- The complete low-rank counting field. The first index uses binary
vectors. At the second index a forbidden coordinate costs three units. -/
theorem lowCounting : ∀ k n j, Ownership.Owner.low.dom k n j → MassBridge.LowCount k n j →
    CountBridge.oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
      (E k n j : ℝ) * (gridR k n j ^ k) ^ j := by
  intro k n j hd hc
  have hn := hd.2.2.2
  have hk := hd.2.1
  have hj := hd.1.2.2.1
  have hjD := hd.1.2.2.2
  have hj2 : j ≤ 2 := by
    have h := hc.2
    unfold MassBridge.Jk at h
    split_ifs at h <;> omega
  have hB : k*j ≤ 22*k := degree_bound k (by omega)
  have hki : k ≤ k*j := by simpa using Nat.mul_le_mul_left k hj
  have hv := low_valid (LowBudget.budget_at_node hd hc)
  refine forward_comparison (by omega : 1 ≤ k) hn hj hjD hv ?_
  rw [low_L]
  split
  · intro _
    exact central_binary hj hB (by omega) hn
  · intro hp
    exact central_loss (by omega : 1 ≤ 22*k) hn (le_refl (k*j)) hB
      (by decide : 2 ≤ 3) (by omega) (by omega) hp

/-- The complete counting field at ranks 65 through 128. Both orientations
use the same comparison, with a separate central estimate in reverse. -/
theorem count65 : ∀ k n j, Ownership.Owner.count65.dom k n j → CountBridge.CountIneq k n j := by
  intro k n j hd
  obtain ⟨hk, hk', hi, hi'⟩ := Elementary.count65_range hd
  have hn := hd.2.2.2.1
  have hj := hd.1.2.2.1
  have hjD := hd.1.2.2.2
  have hk1 : 1 ≤ k := by omega
  have hten : jAct k n j ≤ 10 := by omega
  constructor
  · intro hr
    have he := CountBridge.jAct_of_lt_one hk1 hj hjD hr
    rw [he] at hi hi' hten
    have hv := mid_valid (LowMidBudget.all_budgets hk hk' hi hi').1
    have hki : k ≤ k*j := by simpa using Nat.mul_le_mul_left k hi
    have hB : k*j ≤ 22*k := degree_bound k (by omega)
    refine forward_comparison hk1 hn hi hjD hv ?_
    rw [mid_L_forward]
    split
    · intro _
      exact central_binary hi hB (by omega) hn
    · intro hp
      exact central_loss (by omega : 1 ≤ 22*k) hn (le_refl (k*j)) hB
        (by omega : 2 ≤ j+1) (by omega) le_rfl hp
  · intro hr
    have he := CountBridge.jAct_of_one_lt hk1 hj hjD hr
    rw [he] at hi hi' hten
    have hv := mid_valid (LowMidBudget.all_budgets hk hk' hi hi').2
    refine reverse_comparison (by omega : 2 ≤ k) hn hj hjD hv ?_
    rw [mid_L_reverse]
    intro hp
    let i := degD k n - j
    have hki : k ≤ k*i := by simpa using Nat.mul_le_mul_left k hi
    have hb : k*i + offset k n ≤ k*(i+1) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add (le_refl _) (offset_lt hk1).le
    have hB : k*(i+1) ≤ 22*k := degree_bound k (by unfold i; omega)
    have hl : 22 ≤ k*i + offset k n :=
      le_trans (by omega : 22 ≤ k) (hki.trans (Nat.le_add_right _ _))
    exact central_loss (by omega : 1 ≤ 22*k) hn hb hB (by decide : 2 ≤ 22)
      hl (reverse_cap hk1 hn hi) hp

/-- The low counting nodes satisfy the grid sign condition. -/
theorem lowCounting_signG {k n j : ℕ} (hd : Owner.low.dom k n j)
    (hc : MassBridge.LowCount k n j) : SignG k n j :=
  low_counting_signG hd hc (lowCounting k n j hd hc)

/-- Every node assigned to count65 satisfies the grid sign condition. -/
theorem count65_signG : ∀ k n j, Owner.count65.dom k n j → SignG k n j :=
  CountBridge.owner_count65 count65

/-! ## The original capstone with twenty remaining inputs -/

/-- Exactly the fields of Supplied for which proofs are still required
after applying the two counting theorems in this module. -/
structure RemainingAfterCounting : Prop where
  lowSections : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ MassBridge.LowCount k n j →
    MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1
  machineLow : ∀ k n j, Ownership.Owner.machineLow.dom k n j → Ownership.SignG k n j
  machineMid : ∀ k n j, Ownership.Owner.machineMid.dom k n j → Ownership.SignG k n j
  sparse : ∀ k n j, Ownership.Owner.sparse.dom k n j →
    MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1
  count129 : ∀ k n j, Ownership.Owner.count129.dom k n j → CountBridge.CountIneq k n j
  prismLow : ∀ k n j, Ownership.Owner.prismLow.dom k n j → ContourFact k n j
  prismMid : ∀ k n j, Ownership.Owner.prismMid.dom k n j → ContourFact k n j
  prismSix : ∀ k n j, Ownership.Owner.prismSix.dom k n j → ContourFact k n j
  prismSixHalf : ∀ k n j, Ownership.Owner.prismSixHalf.dom k n j → ContourFact k n j
  prismSeven : ∀ k n j, Ownership.Owner.prismSeven.dom k n j → ContourFact k n j
  prismSevenHalf : ∀ k n j, Ownership.Owner.prismSevenHalf.dom k n j → ContourFact k n j
  prismEight : ∀ k n j, Ownership.Owner.prismEight.dom k n j → ContourFact k n j
  prismNine : ∀ k n j, Ownership.Owner.prismNine.dom k n j → ContourFact k n j
  prismTen : ∀ k n j, Ownership.Owner.prismTen.dom k n j → ContourFact k n j
  prismForward : ∀ k n j, Ownership.Owner.prismForward.dom k n j → ContourFact k n j
  zoneSix : ∀ k n j, Ownership.Owner.zoneSix.dom k n j → ZoneFact k n j
  zoneSeven : ∀ k n j, Ownership.Owner.zoneSeven.dom k n j → ZoneFact k n j
  zoneNine : ∀ k n j, Ownership.Owner.zoneNine.dom k n j → ZoneFact k n j
  zoneHigh : ∀ k n j, Ownership.Owner.zoneHigh.dom k n j → ZoneFact k n j
  density : ∀ k n j, Ownership.Owner.density.dom k n j → ContourFact k n j

/-- Fill the two counting fields by their proofs. -/
theorem RemainingAfterCounting.toSupplied (R : RemainingAfterCounting) : Supplied where
  lowCounting := Hypersimplex.Capstone.lowCounting
  count65 := Hypersimplex.Capstone.count65
  lowSections := R.lowSections
  machineLow := R.machineLow
  machineMid := R.machineMid
  sparse := R.sparse
  count129 := R.count129
  prismLow := R.prismLow
  prismMid := R.prismMid
  prismSix := R.prismSix
  prismSixHalf := R.prismSixHalf
  prismSeven := R.prismSeven
  prismSevenHalf := R.prismSevenHalf
  prismEight := R.prismEight
  prismNine := R.prismNine
  prismTen := R.prismTen
  prismForward := R.prismForward
  zoneSix := R.zoneSix
  zoneSeven := R.zoneSeven
  zoneNine := R.zoneNine
  zoneHigh := R.zoneHigh
  density := R.density

/-- Forgetting the two proved fields preserves the proposition. -/
theorem remaining_iff_supplied : RemainingAfterCounting ↔ Supplied := by
  refine ⟨RemainingAfterCounting.toSupplied, fun S => ?_⟩
  exact {
    lowSections := S.lowSections
    machineLow := S.machineLow
    machineMid := S.machineMid
    sparse := S.sparse
    count129 := S.count129
    prismLow := S.prismLow
    prismMid := S.prismMid
    prismSix := S.prismSix
    prismSixHalf := S.prismSixHalf
    prismSeven := S.prismSeven
    prismSevenHalf := S.prismSevenHalf
    prismEight := S.prismEight
    prismNine := S.prismNine
    prismTen := S.prismTen
    prismForward := S.prismForward
    zoneSix := S.zoneSix
    zoneSeven := S.zoneSeven
    zoneNine := S.zoneNine
    zoneHigh := S.zoneHigh
    density := S.density
  }

/-- Theorem 1 with the same conclusion as capstone_intervals. -/
theorem capstone_intervals_after_counting (R : RemainingAfterCounting) :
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
      Reductions.hStar 1 n = 1) :=
  capstone_intervals R.toSupplied

end Hypersimplex.Capstone
