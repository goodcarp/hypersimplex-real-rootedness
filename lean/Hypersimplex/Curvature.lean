import Mathlib

/-!
# The sine ratio bound and the curvature bound

This file proves, in plain words, the analytic facts stated in chapter 1 of `PROOF-6.md`,
lines 105 to 108, together with the
small consequences that the contour chapters and the low-rank chapter use.

1. `sin x / x` is strictly decreasing on `(0, π]`
   (`sin_div_lt_sin_div`, `sin_div_self_strictAntiOn`). The text proves this with
   `sin x - x cos x = ∫₀ˣ v sin v dv > 0`; here it follows from the strict concavity of `sin`
   on `[0, π]` and `sin 0 = 0`.
2. For `a > 0`, `d > 0` with `a + d < π`: `a / (a + d) < sin a / sin (a + d)`
   (`div_lt_sin_div_sin`).
3. The active radius. For real `u > 0`, `c > 0` with `u + c < N` (so `N > 0`), the sine ratio
   `r = sin (u π / N) / sin ((u + c) π / N)` (`sineRatio N c u`) satisfies
   `r > u / (u + c) > 0` (`div_lt_sineRatio`). On the active half `2 u + c ≤ N` also `r ≤ 1`
   (`sineRatio_le_one`). When `r ≤ 1` and `w = - log r` (`logRadius N c u`):
   `w ≥ 0`, `exp w < 1 + c / u`, `4 sinh (w / 2) ^ 2 ≤ c ^ 2 / (u (u + c))` (even `<`), and
   `w ^ 2 ≤ 4 sinh (w / 2) ^ 2` (this last one for every real `w`). Collected in `active_radius`.
4. The curvature bound (`curvature_bound`): with `N = c k`, `a = k w` and
   `λ = N / (u (u + c))`: `a ^ 2 / N ≤ λ` and `|a| / √N ≤ √λ`. `curvature_bound_active` is the
   same bound on the active half `2 u + c ≤ N`, where `u + c < N` and `r ≤ 1` are automatic.
5. The low-rank consequence (`lowRank_bound`): `Z = N r` satisfies `Z ≥ k u (1 - r)`, and
   `Z ≥ 22 k r` when `N ≥ 22 k`.

In 4 and 5 the hypothesis `k > 0` of the text is not assumed separately: it follows from
`N = c k`, `c > 0` and `N > u + c > 0`.

Everything is stated for a real coordinate `u`, because on the reversed half the coordinate
`u = n - c - j` is not an integer. At an integer grid index `u = j`, with `N = n` and
`c = n / k`, `sineRatio n c j` is the sine radius `r_j` of the text and `k * logRadius n c j`
is `a = - k log r_j`.
-/

namespace Hypersimplex.Curvature

open Real Set

/-! ### (1) `sin x / x` is strictly decreasing on `(0, π]` -/

/-- For `0 < a < b ≤ π`: `sin b / b < sin a / a`. -/
theorem sin_div_lt_sin_div {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π) :
    sin b / b < sin a / a := by
  have hb0 : 0 < b := ha.trans hab
  have ht : 0 < a / b := div_pos ha hb0
  have ht1 : 0 < 1 - a / b := by
    rw [sub_pos, div_lt_one hb0]; exact hab
  have h := strictConcaveOn_sin_Icc.2 (x := 0) (y := b) ⟨le_rfl, pi_pos.le⟩ ⟨hb0.le, hb⟩
    hb0.ne ht1 ht (by ring)
  simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at h
  rw [div_mul_cancel₀ a hb0.ne'] at h
  -- h : a / b * sin b < sin a
  rw [div_lt_div_iff₀ hb0 ha]
  have h2 := mul_lt_mul_of_pos_right h hb0
  calc sin b * a = a / b * sin b * b := by field_simp
    _ < sin a * b := h2

/-- `x ↦ sin x / x` is strictly decreasing on `(0, π]`. -/
theorem sin_div_self_strictAntiOn : StrictAntiOn (fun x : ℝ => sin x / x) (Ioc 0 π) := by
  intro a ha b hb hab
  exact sin_div_lt_sin_div ha.1 hab hb.2

/-! ### (2) The sine ratio bound -/

/-- For `a > 0`, `d > 0`, `a + d < π`: `sin a / sin (a + d) > a / (a + d)`, strictly. -/
theorem div_lt_sin_div_sin {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a + d < π) :
    a / (a + d) < sin a / sin (a + d) := by
  have h := sin_div_lt_sin_div ha (lt_add_of_pos_right a hd) had.le
  have hs : 0 < sin (a + d) := sin_pos_of_pos_of_lt_pi (by linarith) had
  rw [div_lt_div_iff₀ (by linarith) hs]
  rw [div_lt_div_iff₀ (by linarith) ha] at h
  linarith

/-! ### (3) The active radius -/

/-- The sine ratio at a real coordinate `u`: `r = sin (u π / N) / sin ((u + c) π / N)`.
At an integer grid index `u = j` with `N = n` and `c = n / k` this is the sine radius `r_j`. -/
noncomputable def sineRatio (N c u : ℝ) : ℝ := sin (u * π / N) / sin ((u + c) * π / N)

/-- The log radius `w = - log r` of the sine ratio. -/
noncomputable def logRadius (N c u : ℝ) : ℝ := - log (sineRatio N c u)

/-- `r > u / (u + c)`. -/
theorem div_lt_sineRatio {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    u / (u + c) < sineRatio N c u := by
  have hN : 0 < N := by linarith
  have hpi : π ≠ 0 := pi_pos.ne'
  have hN' : N ≠ 0 := hN.ne'
  have huc' : u + c ≠ 0 := by positivity
  have hlt : u * π / N + c * π / N < π := by
    rw [show u * π / N + c * π / N = π * ((u + c) / N) by ring]
    exact mul_lt_of_lt_one_right pi_pos ((div_lt_one hN).2 huc)
  have h := div_lt_sin_div_sin (a := u * π / N) (d := c * π / N) (by positivity) (by positivity) hlt
  have e1 : u * π / N + c * π / N = (u + c) * π / N := by ring
  have e2 : u * π / N / ((u + c) * π / N) = u / (u + c) := by field_simp
  rw [e1, e2] at h
  exact h

/-- `u / (u + c) > 0`. -/
theorem div_pos_of_active {c u : ℝ} (hu : 0 < u) (hc : 0 < c) : 0 < u / (u + c) :=
  div_pos hu (by linarith)

/-- `r > 0`. -/
theorem sineRatio_pos {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    0 < sineRatio N c u :=
  (div_pos_of_active hu hc).trans (div_lt_sineRatio hu hc huc)

/-- On the active half `2 u + c ≤ N` the sine ratio is at most one. -/
theorem sineRatio_le_one {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (hact : 2 * u + c ≤ N) :
    sineRatio N c u ≤ 1 := by
  have huc : u + c < N := by linarith
  have hN : 0 < N := by linarith
  have hB : 0 < sin ((u + c) * π / N) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [show (u + c) * π / N = π * ((u + c) / N) by ring]
    exact mul_lt_of_lt_one_right pi_pos ((div_lt_one hN).2 huc)
  unfold sineRatio
  rw [div_le_one hB, ← sub_nonneg, sin_sub_sin]
  have e1 : ((u + c) * π / N - u * π / N) / 2 = π * (c / (2 * N)) := by
    field_simp; ring
  have e2 : ((u + c) * π / N + u * π / N) / 2 = π / 2 * ((2 * u + c) / N) := by
    field_simp; ring
  rw [e1, e2]
  have hs : 0 < sin (π * (c / (2 * N))) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    apply mul_lt_of_lt_one_right pi_pos
    rw [div_lt_one (by positivity)]
    linarith
  have hcos : 0 ≤ cos (π / 2 * ((2 * u + c) / N)) := by
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π / 2 * ((2 * u + c) / N) := by positivity
      linarith [pi_pos]
    · apply mul_le_of_le_one_right (by positivity)
      rw [div_le_one hN]
      exact hact
  positivity

/-- `exp w = r⁻¹`. -/
theorem exp_logRadius {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    exp (logRadius N c u) = (sineRatio N c u)⁻¹ := by
  unfold logRadius
  rw [exp_neg, exp_log (sineRatio_pos hu hc huc)]

/-- `exp (-w) = r`. -/
theorem exp_neg_logRadius {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    exp (-logRadius N c u) = sineRatio N c u := by
  unfold logRadius
  rw [neg_neg, exp_log (sineRatio_pos hu hc huc)]

/-- `w ≥ 0` when `r ≤ 1`. -/
theorem logRadius_nonneg {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N)
    (hr : sineRatio N c u ≤ 1) : 0 ≤ logRadius N c u := by
  unfold logRadius
  rw [neg_nonneg]
  exact log_nonpos (sineRatio_pos hu hc huc).le hr

/-- `exp w < 1 + c / u` (this needs no `r ≤ 1`). -/
theorem exp_logRadius_lt {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    exp (logRadius N c u) < 1 + c / u := by
  rw [exp_logRadius hu hc huc]
  have h1 : 1 + c / u = (u / (u + c))⁻¹ := by
    rw [inv_div, add_div, div_self hu.ne']
  rw [h1, inv_lt_inv₀ (sineRatio_pos hu hc huc) (div_pos_of_active hu hc)]
  exact div_lt_sineRatio hu hc huc

/-- `4 sinh (w / 2) ^ 2 = exp w + exp (- w) - 2` for every real `w`. -/
theorem four_sinh_half_sq (w : ℝ) : 4 * sinh (w / 2) ^ 2 = exp w + exp (-w) - 2 := by
  have h1 : exp (w / 2) * exp (w / 2) = exp w := by
    rw [← exp_add]; congr 1; ring
  have h2 : exp (-(w / 2)) * exp (-(w / 2)) = exp (-w) := by
    rw [← exp_add]; congr 1; ring
  have h3 : exp (w / 2) * exp (-(w / 2)) = 1 := by
    rw [← exp_add]; simp
  rw [sinh_eq]
  linear_combination h1 + h2 - 2 * h3

/-- Algebraic core: if `u / (u + c) < r ≤ 1` then `r⁻¹ + r - 2 < c ^ 2 / (u (u + c))`.
The gap is `(r (u + c) - u) (u + c - r u) / (r u (u + c))`. -/
theorem inv_add_sub_two_lt {u c r : ℝ} (hu : 0 < u) (hc : 0 < c) (hgt : u / (u + c) < r)
    (hr1 : r ≤ 1) : r⁻¹ + r - 2 < c ^ 2 / (u * (u + c)) := by
  have huc : 0 < u + c := by linarith
  have hr0 : 0 < r := (div_pos hu huc).trans hgt
  have hP : 0 < r * (u + c) - u := by
    rw [div_lt_iff₀ huc] at hgt; linarith
  have hru : r * u ≤ 1 * u := mul_le_mul_of_nonneg_right hr1 hu.le
  have hQ : 0 < u + c - r * u := by linarith
  have key : r⁻¹ + r - 2 = (1 - r) ^ 2 / r := by
    field_simp; ring
  rw [key, div_lt_div_iff₀ hr0 (by positivity)]
  have hPQ := mul_pos hP hQ
  have iden : c ^ 2 * r - (1 - r) ^ 2 * (u * (u + c)) = (r * (u + c) - u) * (u + c - r * u) := by
    ring
  linarith

/-- `4 sinh (w / 2) ^ 2 < c ^ 2 / (u (u + c))` when `r ≤ 1` (strict form). -/
theorem four_sinh_sq_lt {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N)
    (hr : sineRatio N c u ≤ 1) :
    4 * sinh (logRadius N c u / 2) ^ 2 < c ^ 2 / (u * (u + c)) := by
  rw [four_sinh_half_sq, exp_logRadius hu hc huc, exp_neg_logRadius hu hc huc]
  exact inv_add_sub_two_lt hu hc (div_lt_sineRatio hu hc huc) hr

/-- `4 sinh (w / 2) ^ 2 ≤ c ^ 2 / (u (u + c))` when `r ≤ 1`. -/
theorem four_sinh_sq_le {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N)
    (hr : sineRatio N c u ≤ 1) :
    4 * sinh (logRadius N c u / 2) ^ 2 ≤ c ^ 2 / (u * (u + c)) :=
  (four_sinh_sq_lt hu hc huc hr).le

/-- `w ^ 2 ≤ 4 sinh (w / 2) ^ 2` for every real `w`. -/
theorem sq_le_four_sinh_half_sq (w : ℝ) : w ^ 2 ≤ 4 * sinh (w / 2) ^ 2 := by
  rcases le_or_gt 0 w with hw | hw
  · have h1 : w / 2 ≤ sinh (w / 2) := self_le_sinh_iff.2 (by linarith)
    nlinarith
  · have h1 : sinh (w / 2) ≤ w / 2 := sinh_le_self_iff.2 (by linarith)
    nlinarith

/-- **The active radius**, item (3): for real `u > 0`, `c > 0`, `u + c < N`, the sine ratio
`r = sin (u π / N) / sin ((u + c) π / N)` satisfies `r > u / (u + c) > 0`; and if `r ≤ 1`, then
`w = - log r` satisfies `w ≥ 0`, `exp w < 1 + c / u`, `4 sinh (w / 2) ^ 2 ≤ c ^ 2 / (u (u + c))`
and `w ^ 2 ≤ 4 sinh (w / 2) ^ 2`. -/
theorem active_radius {N c u : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u + c < N) :
    0 < u / (u + c) ∧ u / (u + c) < sineRatio N c u ∧
    (sineRatio N c u ≤ 1 →
      0 ≤ logRadius N c u ∧ exp (logRadius N c u) < 1 + c / u ∧
      4 * sinh (logRadius N c u / 2) ^ 2 ≤ c ^ 2 / (u * (u + c)) ∧
      logRadius N c u ^ 2 ≤ 4 * sinh (logRadius N c u / 2) ^ 2) :=
  ⟨div_pos_of_active hu hc, div_lt_sineRatio hu hc huc, fun hr =>
    ⟨logRadius_nonneg hu hc huc hr, exp_logRadius_lt hu hc huc, four_sinh_sq_le hu hc huc hr,
      sq_le_four_sinh_half_sq _⟩⟩

/-! ### (4) The curvature bound -/

/-- **The curvature bound**, item (4): with `N = c k`, `a = k w` and `λ = N / (u (u + c))`:
`a ^ 2 / N ≤ λ`, that is `|a| / √N ≤ √λ`. (`k > 0` is not assumed separately: it follows from
`N = c k`, `c > 0` and `N > u + c > 0`, and the proof does not use it.) -/
theorem curvature_bound {N c u k : ℝ} (hu : 0 < u) (hc : 0 < c) (hNck : N = c * k)
    (huc : u + c < N) (hr : sineRatio N c u ≤ 1) :
    (k * logRadius N c u) ^ 2 / N ≤ N / (u * (u + c)) ∧
    |k * logRadius N c u| / √N ≤ √(N / (u * (u + c))) := by
  have hN : 0 < N := by linarith
  have hD : 0 < u * (u + c) := by positivity
  have hw2 : logRadius N c u ^ 2 ≤ c ^ 2 / (u * (u + c)) :=
    (sq_le_four_sinh_half_sq _).trans (four_sinh_sq_le hu hc huc hr)
  rw [le_div_iff₀ hD] at hw2
  have h1 : (k * logRadius N c u) ^ 2 / N ≤ N / (u * (u + c)) := by
    rw [div_le_div_iff₀ hN hD]
    have h3 := mul_le_mul_of_nonneg_left hw2 (sq_nonneg k)
    have e : (k * logRadius N c u) ^ 2 * (u * (u + c)) =
        k ^ 2 * (logRadius N c u ^ 2 * (u * (u + c))) := by ring
    rw [e]
    calc k ^ 2 * (logRadius N c u ^ 2 * (u * (u + c))) ≤ k ^ 2 * c ^ 2 := h3
      _ = N * N := by rw [hNck]; ring
  refine ⟨h1, ?_⟩
  rw [← sqrt_sq_eq_abs, ← sqrt_div' _ hN.le]
  exact sqrt_le_sqrt h1

/-- The curvature bound on the active half `2 u + c ≤ N`, where `u + c < N` and `r ≤ 1` hold
automatically (`sineRatio_le_one`). This is the form the contour chapters use, with `N = n`,
`c = n / k` and `u = j` or `u = n - c - j`. -/
theorem curvature_bound_active {N c u k : ℝ} (hu : 0 < u) (hc : 0 < c) (hNck : N = c * k)
    (hact : 2 * u + c ≤ N) :
    (k * logRadius N c u) ^ 2 / N ≤ N / (u * (u + c)) ∧
    |k * logRadius N c u| / √N ≤ √(N / (u * (u + c))) :=
  curvature_bound hu hc hNck (by linarith) (sineRatio_le_one hu hc hact)

/-! ### (5) The low-rank consequence -/

/-- **The low-rank consequence**, item (5): with `N = c k` and `Z = N r`:
`Z ≥ k u (1 - r)` (from `r > u / (u + c)`), and `Z ≥ 22 k r` when `N ≥ 22 k`.
(`k > 0` is not assumed separately: it follows from `N = c k`, `c > 0` and `N > u + c > 0`.) -/
theorem lowRank_bound {N c u k : ℝ} (hu : 0 < u) (hc : 0 < c) (hNck : N = c * k)
    (huc : u + c < N) :
    k * u * (1 - sineRatio N c u) ≤ N * sineRatio N c u ∧
    (22 * k ≤ N → 22 * k * sineRatio N c u ≤ N * sineRatio N c u) := by
  have hk : 0 < k := by
    by_contra hk
    have : c * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hk)
    linarith
  have hr0 := sineRatio_pos hu hc huc
  have hgt := div_lt_sineRatio hu hc huc
  have huc0 : 0 < u + c := by linarith
  rw [div_lt_iff₀ huc0] at hgt
  -- hgt : u < r * (u + c)
  refine ⟨?_, fun h22 => mul_le_mul_of_nonneg_right h22 hr0.le⟩
  have hP : 0 ≤ k * (sineRatio N c u * (u + c) - u) := mul_nonneg hk.le (by linarith)
  have iden : N * sineRatio N c u - k * u * (1 - sineRatio N c u) =
      k * (sineRatio N c u * (u + c) - u) := by
    rw [hNck]; ring
  linarith

/-! ### Non-vacuity: each main theorem at concrete numbers -/

-- (1) at `a = 1`, `b = 2 ≤ π`.
example : sin (2 : ℝ) / 2 < sin 1 / 1 :=
  sin_div_lt_sin_div one_pos one_lt_two (by linarith [pi_gt_three])

example : StrictAntiOn (fun x : ℝ => sin x / x) (Ioc 0 π) := sin_div_self_strictAntiOn

-- (2) at `a = d = 1`, `a + d = 2 < π`.
example : (1 : ℝ) / (1 + 1) < sin 1 / sin (1 + 1) :=
  div_lt_sin_div_sin one_pos one_pos (by linarith [pi_gt_three])

-- (3) at `N = 4`, `c = 2`, `u = 1` (the grid case `n = 4`, `k = 2`, `j = 1`); here `2 u + c = N`,
-- so the active half gives `r ≤ 1` and the conditional part fires.
example :
    0 < (1 : ℝ) / (1 + 2) ∧ (1 : ℝ) / (1 + 2) < sineRatio 4 2 1 ∧ 0 ≤ logRadius 4 2 1 ∧
    logRadius 4 2 1 ^ 2 ≤ 4 * sinh (logRadius 4 2 1 / 2) ^ 2 := by
  have h := active_radius (N := 4) (c := 2) (u := 1) one_pos two_pos (by norm_num)
  have h' := h.2.2 (sineRatio_le_one one_pos two_pos (by norm_num))
  exact ⟨h.1, h.2.1, h'.1, h'.2.2.2⟩

example :
    exp (logRadius 4 2 1) < 1 + 2 / 1 ∧
    4 * sinh (logRadius 4 2 1 / 2) ^ 2 ≤ 2 ^ 2 / (1 * (1 + 2)) := by
  have h := (active_radius (N := 4) (c := 2) (u := 1) one_pos two_pos (by norm_num)).2.2
    (sineRatio_le_one one_pos two_pos (by norm_num))
  exact ⟨h.2.1, h.2.2.1⟩

-- (4) at `N = 4`, `c = 2`, `k = 2`, `u = 1`.
example :
    (2 * logRadius 4 2 1) ^ 2 / 4 ≤ 4 / (1 * (1 + 2)) ∧
    |2 * logRadius 4 2 1| / √4 ≤ √(4 / (1 * (1 + 2))) :=
  curvature_bound one_pos two_pos (by norm_num) (by norm_num)
    (sineRatio_le_one one_pos two_pos (by norm_num))

-- The active-half form at the same numbers (`2 u + c = 4 = N`).
example :
    (2 * logRadius 4 2 1) ^ 2 / 4 ≤ 4 / (1 * (1 + 2)) ∧
    |2 * logRadius 4 2 1| / √4 ≤ √(4 / (1 * (1 + 2))) :=
  curvature_bound_active one_pos two_pos (by norm_num) (by norm_num)

-- (5) at `N = 44`, `c = 22`, `k = 2`, `u = 1`, where `N ≥ 22 k` holds.
example :
    2 * 1 * (1 - sineRatio 44 22 1) ≤ 44 * sineRatio 44 22 1 ∧
    22 * 2 * sineRatio 44 22 1 ≤ 44 * sineRatio 44 22 1 :=
  let h := lowRank_bound (N := 44) (c := 22) (u := 1) (k := 2) one_pos (by norm_num)
    (by norm_num) (by norm_num)
  ⟨h.1, h.2 (by norm_num)⟩

end Hypersimplex.Curvature

#print axioms Hypersimplex.Curvature.sin_div_lt_sin_div
#print axioms Hypersimplex.Curvature.sin_div_self_strictAntiOn
#print axioms Hypersimplex.Curvature.div_lt_sin_div_sin
#print axioms Hypersimplex.Curvature.div_lt_sineRatio
#print axioms Hypersimplex.Curvature.sineRatio_le_one
#print axioms Hypersimplex.Curvature.active_radius
#print axioms Hypersimplex.Curvature.four_sinh_sq_lt
#print axioms Hypersimplex.Curvature.curvature_bound
#print axioms Hypersimplex.Curvature.curvature_bound_active
#print axioms Hypersimplex.Curvature.lowRank_bound
