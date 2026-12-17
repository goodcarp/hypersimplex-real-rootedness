import Hypersimplex.Main
import Hypersimplex.Assembly
import Hypersimplex.Curvature
import Hypersimplex.Reversal
import Hypersimplex.GridSign

/-!
# The ownership partition of chapter 10

This file proves, in plain words, that the owners of the signs named in chapter 10 of
`PROOF-6.md` cover every grid node, and joins that cover to the
top-level theorem `Main.main_theorem`.

It corresponds to these lines of `PROOF-6.md`:
* lines 1761-1802, "Owners of the signs" and the prism table;
* the statements at the heads of chapters 2 (lines 189-196, counting), 4 (lines 753-757, the
  sparse section estimate), 5 (lines 829-835, the signed zones), 6 (lines 986-988, density),
  7 (lines 1179-1186, the prisms) and 8 (lines 1453-1474, low rank);
* the curvature bound `|t| ≤ √λ` of chapter 1 (lines 92-108), through `Curvature.lean` and
  `Reversal.lean`.

What is proved.
* (a) `curvature_node`: at every node, `t² ≤ λ` and `|t| ≤ √λ`, `t ≥ 0` on the forward half and
  `t < 0` on the reversed half. Here `c = n/k`, `u = j` (forward) or `n - c - j` (reversed),
  `λ = n/(u(u+c))`, `a = -k log r_j`, `t = a/√n` (definitions `ratio`, `uAct`, `lam`, `aCoord`,
  `tCoord`; also `jAct`, the integer active index, and `wRad = |log r_j|`).
* (b) The owners (`Owner`, with their domains `Owner.dom`) exactly as the document states them.
  `Owners G` says: for every owner, `G k n j` holds at every node of its domain. Every domain
  also contains the standing setting of the document, `GridNode k n j` (`2 ≤ k`, `2k ≤ n`,
  `1 ≤ j ≤ D - 1`); this only makes the domains smaller, so the hypotheses weaker.
* (c) `coverage`: every node `1 ≤ j ≤ D - 1` of every pair `3 ≤ k`, `2k ≤ n` lies in the domain of
  some owner. `partition`: under `Owners G`, `G k n j` holds at all these nodes. The real
  inequality `900 c² e^{-c} < 1/1000` for `c ≥ 22` is `den_bound` (from `den_strictAntiOn`, the
  function decreases on `[2, ∞)`, and `den_at_22`).
* (d) `join`: with `G` the actual sign condition (G), `Owners G` implies the conclusion of
  `Main.main_theorem`: every hypersimplex has a real-rooted h*-polynomial, and for
  `2 ≤ k ≤ n/2`, `(k,n) ≠ (2,4)`, it has `D` distinct negative simple roots.

What is not proved here: the owners themselves. In this file they are hypotheses.

Findings about the document (item (e)). The stated domains suffice for the case analysis: no
domain had to be enlarged. The facts the cover uses beyond the domains are all proved here:
`t² ≤ λ` at every node and `t ≥ 0` on the forward half (needed for the forward prism, whose box
is `0 ≤ t ≤ 2`); `2.83² > 8`, `2.24² > 5`, `2² = 4`; `c e^{-c} ≤ 22 e^{-22}` for `c ≥ 22` and
`128 · 22 e^{-22} < 1/1000`; `900 c² e^{-c} < 1/1000` for `c ≥ 22`; and `n = k c`, which turns
`n ≥ 900 c²` into `k ≥ 900 c`. The clause "active index 1 or 2" of both counting owners is never
used: every node with `λ` below the cutoff is placed in another owner's domain whatever its
index (`coverage_mid`, `coverage_high`).
-/

namespace Hypersimplex.Ownership

open Real

/-! ## (a) The quantities at a node, and the curvature bound -/

/-- The ratio `c = n / k`. -/
noncomputable def ratio (k n : ℕ) : ℝ := (n : ℝ) / k

/-- `D = n - m`, with `m = ⌈n/k⌉₊` the integer ceiling of `c`. -/
noncomputable def degD (k n : ℕ) : ℕ := n - ⌈(n : ℝ) / k⌉₊

/-- The standing setting of the document: node `j` of a pair `(k,n)` with `2 ≤ k`, `2k ≤ n`,
`1 ≤ j ≤ D - 1` (written `j < D`). -/
def GridNode (k n j : ℕ) : Prop := 2 ≤ k ∧ 2 * k ≤ n ∧ 1 ≤ j ∧ j < degD k n

/-- The forward half: `2jk + n ≤ nk` (`2j + c ≤ n`). -/
abbrev Forward (k n j : ℕ) : Prop := 2 * j * k + n ≤ n * k

/-- The active coordinate: `u = j` on the forward half, `u = n - c - j` on the reversed half. -/
noncomputable def uAct (k n j : ℕ) : ℝ :=
  if Forward k n j then (j : ℝ) else (n : ℝ) - ratio k n - j

/-- The curvature `λ = n / (u (u + c))`. -/
noncomputable def lam (k n j : ℕ) : ℝ := (n : ℝ) / (uAct k n j * (uAct k n j + ratio k n))

/-- The integer active index: `j` on the forward half, `D - j` on the reversed half. -/
noncomputable def jAct (k n j : ℕ) : ℕ := if Forward k n j then j else degD k n - j

/-- `w = |log r_j|`. -/
noncomputable def wRad (k n j : ℕ) : ℝ := |Real.log (gridR k n j)|

/-- `a = -k log r_j`. -/
noncomputable def aCoord (k n j : ℕ) : ℝ := -(k : ℝ) * Real.log (gridR k n j)

/-- The scaled coordinate `t = a / √n`. -/
noncomputable def tCoord (k n j : ℕ) : ℝ := aCoord k n j / √(n : ℝ)

/-- `|a| = k w`. -/
theorem abs_aCoord (k n j : ℕ) : |aCoord k n j| = k * wRad k n j := by
  unfold aCoord wRad
  rw [abs_mul, abs_neg, Nat.abs_cast]

/-- `b ≤ c ↔ b k ≤ n` for `k > 0`. -/
theorem le_ratio_iff {k n : ℕ} (hk : 0 < k) (b : ℝ) : b ≤ ratio k n ↔ b * k ≤ n := by
  unfold ratio
  exact le_div_iff₀ (by exact_mod_cast hk)

/-- `n = k c` for `k > 0`. -/
theorem n_eq_mul_ratio {k n : ℕ} (hk : 0 < k) : (n : ℝ) = k * ratio k n := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold ratio
  field_simp

/-- The forward test in real form: `2jk + n ≤ nk` gives `2j + c ≤ n`. -/
theorem forward_real {k n j : ℕ} (hk : 0 < k) (h : Forward k n j) :
    2 * (j : ℝ) + n / k ≤ n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : ((2 * j * k + n : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have e : (2 * (j : ℝ) + n / k) * k = 2 * j * k + n := by field_simp
  have : (2 * (j : ℝ) + n / k) * k ≤ n * k := by rw [e]; linarith
  exact le_of_mul_le_mul_right this hk'

/-- **(a) The curvature bound at a node.** For `k > 0` and every node `1 ≤ j < D`: the active
coordinate `u` is positive, `λ > 0`, `t² ≤ λ`, `|t| ≤ √λ`; `t ≥ 0` on the forward half and
`t < 0` on the reversed half. From `Curvature.curvature_bound_active` at `u = j` (forward) and
at `u = n - c - j` (reversed), with `Reversal.curvature_logRadius_reversed` (the log radius at
the reversed coordinate is `log r_j`) and `Reversal.grid_halves` (the two halves). -/
theorem curvature_node {k n j : ℕ} (hk : 0 < k) (hj : 1 ≤ j) (hjD : j < degD k n) :
    0 < uAct k n j ∧ 0 < lam k n j ∧ tCoord k n j ^ 2 ≤ lam k n j ∧
      |tCoord k n j| ≤ √(lam k n j) ∧
      (Forward k n j → 0 ≤ tCoord k n j) ∧ (¬ Forward k n j → tCoord k n j < 0) := by
  have hjD' : j ≤ n - ⌈(n : ℝ) / k⌉₊ - 1 := by unfold degD at hjD; omega
  have hn : 0 < n := Reversal.node_n_pos hj hjD'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < n / k := div_pos hn' hk'
  have hNck : (n : ℝ) = n / k * k := by field_simp
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsqpos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have ht2 : tCoord k n j ^ 2 = aCoord k n j ^ 2 / n := by
    unfold tCoord; rw [div_pow, hsq]
  have hrpos : 0 < gridR k n j := (Reversal.grid_node hk hj hjD').2.2.2
  have key : 0 < uAct k n j ∧ aCoord k n j ^ 2 / n ≤ lam k n j ∧
      (Forward k n j → 0 ≤ tCoord k n j) ∧ (¬ Forward k n j → tCoord k n j < 0) := by
    rcases Reversal.grid_halves hk hj hjD' with ⟨hf, hr1⟩ | ⟨hf, hr1, hu1, hu2, _⟩
    · have hu : uAct k n j = j := by simp [uAct, hf]
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      have hb := (Curvature.curvature_bound_active (N := n) (c := n / k) (u := j) (k := k)
        hj' hc hNck (forward_real hk hf)).1
      have hlog : Curvature.logRadius n ((n : ℝ) / k) j = -Real.log (gridR k n j) := rfl
      rw [hlog] at hb
      refine ⟨by rw [hu]; exact hj', ?_, fun _ => ?_, fun h => absurd hf h⟩
      · have e : aCoord k n j ^ 2 = ((k : ℝ) * -Real.log (gridR k n j)) ^ 2 := by
          unfold aCoord; ring
        rw [e, lam, hu]; exact hb
      · have hl : Real.log (gridR k n j) ≤ 0 := Real.log_nonpos hrpos.le hr1
        unfold tCoord aCoord
        apply div_nonneg _ hsqpos.le
        nlinarith
    · have hu : uAct k n j = (n : ℝ) - n / k - j := by simp [uAct, ratio, hf.not_ge]
      have hu0 : (0 : ℝ) < (n : ℝ) - n / k - j := by linarith
      have hb := (Curvature.curvature_bound_active (N := n) (c := n / k)
        (u := (n : ℝ) - n / k - j) (k := k) hu0 hc hNck hu2.le).1
      rw [(Reversal.curvature_logRadius_reversed hn j).1] at hb
      refine ⟨by rw [hu]; exact hu0, ?_, fun h => absurd h hf.not_ge, fun _ => ?_⟩
      · have e : aCoord k n j ^ 2 = ((k : ℝ) * Real.log (gridR k n j)) ^ 2 := by
          unfold aCoord; ring
        rw [e, lam, hu]; exact hb
      · have hl : 0 < Real.log (gridR k n j) := Real.log_pos hr1
        unfold tCoord aCoord
        apply div_neg_of_neg_of_pos _ hsqpos
        nlinarith
  obtain ⟨hu, hb, hfw, hrv⟩ := key
  have hlam : 0 < lam k n j := by
    unfold lam ratio; apply div_pos hn'; nlinarith
  refine ⟨hu, hlam, by rw [ht2]; exact hb, ?_, hfw, hrv⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by rw [ht2]; exact hb)

/-- The integer active index and the real active coordinate agree on the forward half. -/
theorem uAct_forward {k n j : ℕ} (h : Forward k n j) : uAct k n j = jAct k n j := by
  rw [uAct, jAct, if_pos h, if_pos h]

/-- On the reversed half (line 90): `u = n - c - j = (D - j) + (m - c)`, `m = ⌈c⌉₊`. -/
theorem uAct_reversed {k n j : ℕ} (h : ¬ Forward k n j) (hjD : j < degD k n) :
    uAct k n j = jAct k n j + ((⌈(n : ℝ) / k⌉₊ : ℝ) - ratio k n) := by
  have hm : ⌈(n : ℝ) / k⌉₊ + j < n := by unfold degD at hjD; omega
  rw [uAct, jAct, if_neg h, if_neg h, degD, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  unfold ratio
  ring

/-- The integer active index is at least 1 at every node. -/
theorem one_le_jAct {k n j : ℕ} (hj : 1 ≤ j) (hjD : j < degD k n) : 1 ≤ jAct k n j := by
  unfold jAct
  split_ifs
  · exact hj
  · omega

/-! ## (b) The owners and their domains -/

/-- The counting cutoff `Λ₀(c)`: 8 on `[2,4]`, 5 on `[4,11/2]`, 4 on `[11/2,∞)`, the smaller value
at a shared endpoint (`Λ₀(4) = 5`, `Λ₀(11/2) = 4`). PROOF-6 lines 191-193 and 1772-1775. -/
noncomputable def lam0 (c : ℝ) : ℝ := if c < 4 then 8 else if c < 11 / 2 then 5 else 4

theorem lam0_le_eight (c : ℝ) : lam0 c ≤ 8 := by
  unfold lam0; split_ifs <;> norm_num

theorem lam0_le_five {c : ℝ} (hc : 4 ≤ c) : lam0 c ≤ 5 := by
  unfold lam0
  split_ifs with h1 h2
  · exfalso; linarith
  · norm_num
  · norm_num

theorem lam0_eq_four {c : ℝ} (hc : 11 / 2 ≤ c) : lam0 c = 4 := by
  unfold lam0
  split_ifs with h1 h2
  · exfalso; linarith
  · exfalso; linarith
  · rfl

/-- A closed contour prism (chapter 7, the table at lines 1790-1801): ratio band
`cLo ≤ c ≤ cHi`, rank floor `floor ≤ k` (no rank ceiling), and scaled radii `|t| ≤ rad`. -/
def PrismDom (cLo cHi : ℝ) (floor : ℕ) (rad : ℝ) (k n j : ℕ) : Prop :=
  GridNode k n j ∧ floor ≤ k ∧ cLo ≤ ratio k n ∧ ratio k n ≤ cHi ∧ |tCoord k n j| ≤ rad

/-- A two-sided signed zone (chapter 5, lines 830-833): `λ ≤ 4`, ratio band `cLo ≤ c ≤ cHi`,
ranks `129 ≤ k ≤ kTop`, both halves. -/
def ZoneDom (cLo cHi : ℝ) (kTop : ℕ) (k n j : ℕ) : Prop :=
  GridNode k n j ∧ 129 ≤ k ∧ k ≤ kTop ∧ cLo ≤ ratio k n ∧ ratio k n ≤ cHi ∧ lam k n j ≤ 4

/-- The owners of the signs (chapter 10, lines 1761-1802). -/
inductive Owner
  /-- Chapter 8: the low-rank lemma. -/
  | low
  /-- Chapter 10: machine rows, ranks 3 to 64 below `22k`. -/
  | machineLow
  /-- Chapter 10: machine rows and the assumed pairs, ranks 65 to 128 below `22k`. -/
  | machineMid
  /-- Chapter 2: counting at ranks 65 to 128 from `22k` (threshold 12). -/
  | count65
  /-- Chapter 4: the sparse section estimate. -/
  | sparse
  /-- Chapter 2: counting from rank 129 (cutoffs 8, 5, 4). -/
  | count129
  /-- Chapter 7, the ten prisms. -/
  | prismLow | prismMid | prismSix | prismSixHalf | prismSeven | prismSevenHalf | prismEight
  | prismNine | prismTen | prismForward
  /-- Chapter 5, the four signed zones. -/
  | zoneSix | zoneSeven | zoneNine | zoneHigh
  /-- Chapter 6: density. -/
  | density

/-- **(b) The domain of each owner, as the document states it.** Every domain is a set of nodes
`GridNode k n j` (`2 ≤ k`, `2k ≤ n`, `1 ≤ j < D`) with the further conditions of the owner. -/
def Owner.dom : Owner → ℕ → ℕ → ℕ → Prop
  -- LOW (chapter 8, lines 1453-1455; chapter 10, lines 1763-1764): `3 ≤ k ≤ 64`, `n ≥ 22k`, every node.
  | .low, k, n, j => GridNode k n j ∧ 3 ≤ k ∧ k ≤ 64 ∧ 22 * k ≤ n
  -- MACHINE (lines 1765-1766): `3 ≤ k ≤ 64`, `2k ≤ n < 22k`, every node.
  | .machineLow, k, n, j => GridNode k n j ∧ 3 ≤ k ∧ k ≤ 64 ∧ n < 22 * k
  -- MACHINE (lines 1767-1768): `65 ≤ k ≤ 128`, `2k ≤ n < 22k`, every node.
  | .machineMid, k, n, j => GridNode k n j ∧ 65 ≤ k ∧ k ≤ 128 ∧ n < 22 * k
  -- COUNT65 (lines 194-195, 1768-1769): `65 ≤ k ≤ 128`, `n ≥ 22k`, index 1 or 2 or `λ ≥ 12`.
  | .count65, k, n, j => GridNode k n j ∧ 65 ≤ k ∧ k ≤ 128 ∧ 22 * k ≤ n ∧
      (jAct k n j = 1 ∨ jAct k n j = 2 ∨ 12 ≤ lam k n j)
  -- SPARSE (chapter 4, lines 753-754): `k ≥ 65`, `c ≥ 22` (`n ≥ 22k`), `n e^{-c} ≤ 1/1000`, `λ ≤ 12`.
  | .sparse, k, n, j => GridNode k n j ∧ 65 ≤ k ∧ 22 * k ≤ n ∧
      (n : ℝ) * exp (-ratio k n) ≤ 1 / 1000 ∧ lam k n j ≤ 12
  -- COUNT129 (lines 191-193, 1772-1775): `k ≥ 129`, index 1 or 2 or `λ ≥ Λ₀(c)`.
  | .count129, k, n, j => GridNode k n j ∧ 129 ≤ k ∧
      (jAct k n j = 1 ∨ jAct k n j = 2 ∨ lam0 (ratio k n) ≤ lam k n j)
  -- PRISMS (table, lines 1790-1801).
  | .prismLow, k, n, j => PrismDom 2 4 129 (283 / 100) k n j
  | .prismMid, k, n, j => PrismDom 4 (11 / 2) 129 (56 / 25) k n j
  | .prismSix, k, n, j => PrismDom (11 / 2) 6 129 2 k n j
  | .prismSixHalf, k, n, j => PrismDom 6 (13 / 2) 142 2 k n j
  | .prismSeven, k, n, j => PrismDom (13 / 2) 7 197 2 k n j
  | .prismSevenHalf, k, n, j => PrismDom 7 (15 / 2) 276 2 k n j
  | .prismEight, k, n, j => PrismDom (15 / 2) 8 389 2 k n j
  | .prismNine, k, n, j => PrismDom 8 9 788 2 k n j
  | .prismTen, k, n, j => PrismDom 9 10 1636 2 k n j
  -- The forward prism on `[6,7]`: scaled radii `[0,2]`, forward half only.
  | .prismForward, k, n, j => GridNode k n j ∧ 129 ≤ k ∧ 6 ≤ ratio k n ∧ ratio k n ≤ 7 ∧
      Forward k n j ∧ 0 ≤ tCoord k n j ∧ tCoord k n j ≤ 2
  -- ZONES (chapter 5, lines 830-833): `λ ≤ 4` and
  -- reversed half, `6 ≤ c ≤ 7`, `129 ≤ k ≤ 215`;
  | .zoneSix, k, n, j => GridNode k n j ∧ 129 ≤ k ∧ k ≤ 215 ∧ 6 ≤ ratio k n ∧ ratio k n ≤ 7 ∧
      ¬ Forward k n j ∧ lam k n j ≤ 4
  -- both halves, `7 ≤ c ≤ 8`, `129 ≤ k ≤ 500`;
  | .zoneSeven, k, n, j => ZoneDom 7 8 500 k n j
  -- both halves, `8 ≤ c ≤ 10`, `129 ≤ k ≤ 2800`;
  | .zoneNine, k, n, j => ZoneDom 8 10 2800 k n j
  -- both halves, `10 ≤ c ≤ 22`, `129 ≤ k ≤ 19800`.
  | .zoneHigh, k, n, j => ZoneDom 10 22 19800 k n j
  -- DENSITY (chapter 6, lines 986-987): `c ≥ 8`, `n ≥ 900 c²`, `|a| ≤ 4√n` (`|t| ≤ 4`).
  | .density, k, n, j => GridNode k n j ∧ 8 ≤ ratio k n ∧ 900 * ratio k n ^ 2 ≤ n ∧
      |tCoord k n j| ≤ 4

/-- **(b) The owners as hypotheses on a node predicate `G`.** For every owner `o`, `G k n j`
holds at every node `(k, n, j)` of the domain of `o`. (21 hypotheses, one per owner.) -/
def Owners (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ o : Owner, ∀ k n j : ℕ, o.dom k n j → G k n j

/-! ## The real inequalities of the cover -/

/-- `e^22 > 435,600,000 = 1000 · 900 · 22²` (from `e > 2.7`). -/
theorem exp_22_gt : (435600000 : ℝ) < exp 22 := by
  have h1 := Real.exp_one_gt_d9
  have e : exp (22 : ℝ) = exp 1 ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (435600000 : ℝ) < (27 / 10) ^ 22 := by norm_num
    _ ≤ exp 1 ^ 22 := pow_le_pow_left₀ (by norm_num) (by linarith) 22

/-- `900 c² e^{-c}` strictly decreases on `[2, ∞)` (line 1785: "decreases for c > 2"). -/
theorem den_strictAntiOn :
    StrictAntiOn (fun c : ℝ => 900 * c ^ 2 * exp (-c)) (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  show 900 * b ^ 2 * exp (-b) < 900 * a ^ 2 * exp (-a)
  have hx0 : 0 < b - a := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg hx0.le
  have hexp : exp (-a) = exp (-b) * exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
  have key : b ^ 2 < a ^ 2 * exp (b - a) := by
    have h1 : b ^ 2 < a ^ 2 * (1 + (b - a) + (b - a) ^ 2 / 2) := by
      have hA : 0 ≤ a * (b - a) * (a - 2) :=
        mul_nonneg (mul_nonneg (by linarith) hx0.le) (by linarith)
      have hB : 0 < (b - a) ^ 2 * (a ^ 2 / 2 - 1) :=
        mul_pos (pow_pos hx0 2) (by nlinarith)
      nlinarith
    have h2 : a ^ 2 * (1 + (b - a) + (b - a) ^ 2 / 2) ≤ a ^ 2 * exp (b - a) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg a)
    linarith
  rw [hexp]
  calc 900 * b ^ 2 * exp (-b) = (900 * exp (-b)) * b ^ 2 := by ring
    _ < (900 * exp (-b)) * (a ^ 2 * exp (b - a)) :=
        mul_lt_mul_of_pos_left key (by positivity)
    _ = 900 * a ^ 2 * (exp (-b) * exp (b - a)) := by ring

/-- `900 · 22² · e^{-22} < 1/1000` (line 1786: "already < .001 at 22"). -/
theorem den_at_22 : 900 * (22 : ℝ) ^ 2 * exp (-22) < 1 / 1000 := by
  have h := exp_22_gt
  have hp := exp_pos (22 : ℝ)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hp]
  linarith

/-- **The density seam** (lines 1784-1786): `900 c² e^{-c} < 1/1000` for every `c ≥ 22`. -/
theorem den_bound {c : ℝ} (hc : 22 ≤ c) : 900 * c ^ 2 * exp (-c) < 1 / 1000 := by
  have h := den_strictAntiOn.antitoneOn (show (22 : ℝ) ∈ Set.Ici 2 by norm_num)
    (show c ∈ Set.Ici (2 : ℝ) by simp only [Set.mem_Ici]; linarith) hc
  exact lt_of_le_of_lt h den_at_22

/-- `c e^{-c} ≤ 22 e^{-22}` for `c ≥ 22`. -/
theorem c_mul_exp_neg_le {c : ℝ} (hc : 22 ≤ c) : c * exp (-c) ≤ 22 * exp (-22) := by
  rw [Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  have hx := Real.add_one_le_exp (c - 22)
  have hce : exp c = exp (c - 22) * exp 22 := by rw [← Real.exp_add]; congr 1; ring
  rw [hce]
  have h22 := exp_pos (22 : ℝ)
  nlinarith [mul_le_mul_of_nonneg_right (show c ≤ 22 * exp (c - 22) by linarith) h22.le]

/-- `128 · 22 · e^{-22} < 1/1000` (line 1770). -/
theorem sparse_const : 128 * (22 * exp (-22 : ℝ)) < 1 / 1000 := by
  have h := exp_22_gt
  have hp := exp_pos (22 : ℝ)
  rw [Real.exp_neg]
  have : 128 * (22 * (exp 22)⁻¹) = 2816 / exp 22 := by field_simp; norm_num
  rw [this, div_lt_iff₀ hp]
  linarith

/-- **The sparse hypothesis at ranks 65..128** (lines 1769-1770): for `0 < k ≤ 128` and
`n ≥ 22k`, `n e^{-c} ≤ 128 · 22 e^{-22} < 1/1000`. -/
theorem sparse_bound {k n : ℕ} (hk : 0 < k) (hk128 : k ≤ 128) (hn : 22 * k ≤ n) :
    (n : ℝ) * exp (-ratio k n) ≤ 1 / 1000 := by
  have hc : 22 ≤ ratio k n := (le_ratio_iff hk 22).2 (by exact_mod_cast hn)
  have h1 := c_mul_exp_neg_le hc
  have h2 : (k : ℝ) ≤ 128 := by exact_mod_cast hk128
  have h3 := sparse_const
  have hpos : 0 ≤ ratio k n * exp (-ratio k n) :=
    mul_nonneg (by linarith) (exp_pos _).le
  calc (n : ℝ) * exp (-ratio k n) = k * (ratio k n * exp (-ratio k n)) := by
        rw [n_eq_mul_ratio hk]; ring
    _ ≤ 128 * (22 * exp (-22)) := mul_le_mul h2 h1 hpos (by norm_num)
    _ ≤ 1 / 1000 := h3.le

/-! ## (c) The cover and the partition theorem -/

/-- Ranks 3 to 64: machine rows below `22k`, the low-rank lemma from `22k`. -/
theorem coverage_low {k n j : ℕ} (hN : GridNode k n j) (h3 : 3 ≤ k) (h64 : k ≤ 64) :
    ∃ o : Owner, o.dom k n j := by
  by_cases hn : n < 22 * k
  · exact ⟨.machineLow, hN, h3, h64, hn⟩
  · exact ⟨.low, hN, h3, h64, by omega⟩

/-- Ranks 65 to 128: machine rows and assumed pairs below `22k`; from `22k`, counting where
`λ ≥ 12`, else the sparse estimate (its hypothesis `n e^{-c} ≤ 1/1000` is `sparse_bound`).
The clause "active index 1 or 2" of the counting owner is not used. -/
theorem coverage_mid {k n j : ℕ} (hN : GridNode k n j) (h65 : 65 ≤ k) (h128 : k ≤ 128) :
    ∃ o : Owner, o.dom k n j := by
  by_cases hn : n < 22 * k
  · exact ⟨.machineMid, hN, h65, h128, hn⟩
  push Not at hn
  by_cases hcnt : 12 ≤ lam k n j
  · exact ⟨.count65, hN, h65, h128, hn, Or.inr (Or.inr hcnt)⟩
  push Not at hcnt
  exact ⟨.sparse, hN, h65, hn, sparse_bound (by omega) h128 hn, hcnt.le⟩

/-- Ranks from 129: counting where `λ ≥ Λ₀(c)`; at every other node `t² ≤ λ < Λ₀(c)` by (a),
and the node lies in a prism, a zone, the sparse domain or the density domain, according to
the ratio band, the half and the rank. The clause "active index 1 or 2" of the counting owner
is not used. -/
theorem coverage_high {k n j : ℕ} (hN : GridNode k n j) (hk : 129 ≤ k) :
    ∃ o : Owner, o.dom k n j := by
  by_cases hcnt : lam0 (ratio k n) ≤ lam k n j
  · exact ⟨.count129, hN, hk, Or.inr (Or.inr hcnt)⟩
  push Not at hcnt
  have hkpos : 0 < k := by omega
  obtain ⟨-, -, ht2, -, hfw, -⟩ := curvature_node hkpos hN.2.2.1 hN.2.2.2
  have htl : tCoord k n j ^ 2 < lam0 (ratio k n) := lt_of_le_of_lt ht2 hcnt
  have habs : ∀ R : ℝ, 0 ≤ R → lam0 (ratio k n) ≤ R ^ 2 → |tCoord k n j| ≤ R :=
    fun R hR h => (abs_lt_of_sq_lt_sq (lt_of_lt_of_le htl h) hR).le
  have hc2 : 2 ≤ ratio k n := (le_ratio_iff hkpos 2).2 (by exact_mod_cast hN.2.1)
  -- the band `[2, 4]`: `t² < Λ₀ ≤ 8 < 2.83²`
  by_cases b1 : ratio k n ≤ 4
  · exact ⟨.prismLow, hN, hk, hc2, b1,
      habs _ (by norm_num) ((lam0_le_eight _).trans (by norm_num))⟩
  push Not at b1
  -- the band `[4, 11/2]`: `t² < Λ₀ ≤ 5 < 2.24²`
  by_cases b2 : ratio k n ≤ 11 / 2
  · exact ⟨.prismMid, hN, hk, b1.le, b2,
      habs _ (by norm_num) ((lam0_le_five b1.le).trans (by norm_num))⟩
  push Not at b2
  -- from `c ≥ 11/2`: `Λ₀ = 4`, so `|t| < 2` and `λ < 4`
  have hl4 : lam0 (ratio k n) = 4 := lam0_eq_four b2.le
  have ht : |tCoord k n j| ≤ 2 := habs 2 (by norm_num) (by rw [hl4]; norm_num)
  have hlam4 : lam k n j ≤ 4 := by rw [hl4] at hcnt; exact hcnt.le
  -- the band `[11/2, 6]`
  by_cases b3 : ratio k n ≤ 6
  · exact ⟨.prismSix, hN, hk, b2.le, b3, ht⟩
  push Not at b3
  -- the band `[6, 7]`
  by_cases b4 : ratio k n ≤ 7
  · by_cases hf : Forward k n j
    · exact ⟨.prismForward, hN, hk, b3.le, b4, hf, hfw hf, (abs_le.mp ht).2⟩
    · by_cases hk215 : k ≤ 215
      · exact ⟨.zoneSix, hN, hk, hk215, b3.le, b4, hf, hlam4⟩
      · by_cases b45 : ratio k n ≤ 13 / 2
        · exact ⟨.prismSixHalf, hN, by omega, b3.le, b45, ht⟩
        · push Not at b45
          exact ⟨.prismSeven, hN, by omega, b45.le, b4, ht⟩
  push Not at b4
  -- the band `[7, 8]`
  by_cases b5 : ratio k n ≤ 8
  · by_cases hk500 : k ≤ 500
    · exact ⟨.zoneSeven, hN, hk, hk500, b4.le, b5, hlam4⟩
    · by_cases b55 : ratio k n ≤ 15 / 2
      · exact ⟨.prismSevenHalf, hN, by omega, b4.le, b55, ht⟩
      · push Not at b55
        exact ⟨.prismEight, hN, by omega, b55.le, b5, ht⟩
  push Not at b5
  -- the band `[8, 10]`
  by_cases b6 : ratio k n ≤ 10
  · by_cases hk2800 : k ≤ 2800
    · exact ⟨.zoneNine, hN, hk, hk2800, b5.le, b6, hlam4⟩
    · by_cases b65 : ratio k n ≤ 9
      · exact ⟨.prismNine, hN, by omega, b5.le, b65, ht⟩
      · push Not at b65
        exact ⟨.prismTen, hN, by omega, b65.le, b6, ht⟩
  push Not at b6
  have ht4 : |tCoord k n j| ≤ 4 := ht.trans (by norm_num)
  have hnk := n_eq_mul_ratio (n := n) hkpos
  -- the band `[10, 22]`
  by_cases b7 : ratio k n ≤ 22
  · by_cases hk19800 : k ≤ 19800
    · exact ⟨.zoneHigh, hN, hk, hk19800, b6.le, b7, hlam4⟩
    · -- density: `k ≥ 19801 > 19800 ≥ 900 c`, so `n = k c ≥ 900 c²`
      have hkr : (19801 : ℝ) ≤ k := by
        have : 19801 ≤ k := by omega
        exact_mod_cast this
      have hden : 900 * ratio k n ^ 2 ≤ n := by
        rw [hnk]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ ratio k n by linarith)
          (show (0 : ℝ) ≤ k - 900 * ratio k n by linarith)]
      exact ⟨.density, hN, by linarith, hden, ht4⟩
  push Not at b7
  -- `c > 22`: the dichotomy
  have h22 : 22 * k ≤ n := by
    have := (le_ratio_iff hkpos 22).1 b7.le
    exact_mod_cast this
  by_cases hs : (n : ℝ) * exp (-ratio k n) ≤ 1 / 1000
  · exact ⟨.sparse, hN, by omega, h22, hs, by linarith⟩
  · push Not at hs
    have hd := den_bound b7.le
    have hden : 900 * ratio k n ^ 2 < n :=
      lt_of_mul_lt_mul_right (hd.trans hs) (exp_pos _).le
    exact ⟨.density, hN, by linarith, hden.le, ht4⟩

/-- **(c) The cover.** Every node `1 ≤ j ≤ D - 1` of every pair with `3 ≤ k` and `2k ≤ n` lies
in the domain of some owner. -/
theorem coverage {k n : ℕ} (hk : 3 ≤ k) (hkn : 2 * k ≤ n) {j : ℕ} (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) : ∃ o : Owner, o.dom k n j := by
  have hN : GridNode k n j := ⟨by omega, hkn, hj, hjD⟩
  rcases (show k ≤ 64 ∨ (65 ≤ k ∧ k ≤ 128) ∨ 129 ≤ k by omega) with h | ⟨h1, h2⟩ | h
  · exact coverage_low hN hk h
  · exact coverage_mid hN h1 h2
  · exact coverage_high hN h

/-- **(c) The partition theorem.** If every owner's statement holds on its stated domain, then
`G k n j` holds at every node `1 ≤ j ≤ D - 1` of every pair with `3 ≤ k` and `2k ≤ n`. -/
theorem partition {G : ℕ → ℕ → ℕ → Prop} (hO : Owners G) :
    ∀ k n : ℕ, 3 ≤ k → 2 * k ≤ n → ∀ j : ℕ, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ → G k n j := by
  intro k n hk hkn j hj hjD
  obtain ⟨o, ho⟩ := coverage hk hkn hj hjD
  exact hO o k n j ho

/-! ## (d) The join to the top-level theorem -/

/-- The sign condition (G) at node `j` of the pair `(k,n)`, exactly as in `Main.main_theorem`:
`0 < (-1)^j h*_{k,n}(-r_j^k)`. -/
def SignG (k n j : ℕ) : Prop :=
  0 < (-1 : ℝ) ^ j * ((Reductions.hStar k n).map (Int.castRingHom ℝ)).eval (-(gridR k n j ^ k))

/-- **(d) The join.** If every owner's statement holds on its stated domain, with `G` the sign
condition (G), then: for every `0 ≤ k ≤ n` the h*-polynomial of `Δ(k,n)` is real-rooted, and
every complex root of it is real; and for `2 ≤ k`, `2k ≤ n`, `(k,n) ≠ (2,4)` it has degree
`D = n - ⌈n/k⌉` and exactly `D` distinct, negative, simple roots. -/
theorem join (hO : Owners SignG) :
    (∀ k n : ℕ, k ≤ n → Reductions.realRooted (Reductions.hStar k n)) ∧
    (∀ k n : ℕ, k ≤ n → ∀ w : ℂ, ((Reductions.hStar k n).map (Int.castRingHom ℂ)).IsRoot w →
      ∃ r : ℝ, ((Reductions.hStar k n).map (Int.castRingHom ℝ)).IsRoot r ∧ w = r) ∧
    (∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      Main.SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
        (n - ⌈(n : ℝ) / k⌉₊)) :=
  Main.main_theorem (partition hO)

/-! ## Non-vacuity: each main theorem at concrete numbers -/

section Examples

lemma degD_three_six : degD 3 6 = 4 := by
  unfold degD; rw [Main.ceil_six_three]

-- (a) at `(k,n,j) = (3,6,1)`, a forward node (`2·1·3 + 6 = 12 ≤ 18`): `t² ≤ λ`, `t ≥ 0`.
example : tCoord 3 6 1 ^ 2 ≤ lam 3 6 1 ∧ 0 ≤ tCoord 3 6 1 := by
  have h := curvature_node (k := 3) (n := 6) (j := 1) (by norm_num) le_rfl
    (by rw [degD_three_six]; norm_num)
  exact ⟨h.2.2.1, h.2.2.2.2.1 (by decide)⟩

-- (a) at `(k,n,j) = (3,6,3)`, a reversed node (`2·3·3 + 6 = 24 > 18`): `t² ≤ λ`, `t < 0`.
example : tCoord 3 6 3 ^ 2 ≤ lam 3 6 3 ∧ tCoord 3 6 3 < 0 := by
  have h := curvature_node (k := 3) (n := 6) (j := 3) (by norm_num) (by norm_num)
    (by rw [degD_three_six]; norm_num)
  exact ⟨h.2.2.1, h.2.2.2.2.2 (by decide)⟩

-- The active index at the reversed node `(3,6,3)`: `j_act = D - j = 1`, `u = 6 - 2 - 3 = 1`.
example : jAct 3 6 3 = 1 ∧ 1 ≤ jAct 3 6 3 := by
  have hf : ¬ Forward 3 6 3 := by decide
  have h1 : jAct 3 6 3 = 1 := by rw [jAct, if_neg hf, degD_three_six]
  exact ⟨h1, one_le_jAct (by norm_num) (by rw [degD_three_six]; norm_num)⟩

example : uAct 3 6 3 = 1 := by
  have hf : ¬ Forward 3 6 3 := by decide
  have h1 : jAct 3 6 3 = 1 := by rw [jAct, if_neg hf, degD_three_six]
  rw [uAct_reversed hf (by rw [degD_three_six]; norm_num), h1, Main.ceil_six_three, ratio]
  norm_num

-- The density seam at `c = 22` and `c = 30`.
example : 900 * (22 : ℝ) ^ 2 * exp (-22) < 1 / 1000 := den_bound le_rfl
example : 900 * (30 : ℝ) ^ 2 * exp (-30) < 1 / 1000 := den_bound (by norm_num)

-- The monotonicity at two points, and `c e^{-c} ≤ 22 e^{-22}` at `c = 30`.
example : 900 * (30 : ℝ) ^ 2 * exp (-30) < 900 * (22 : ℝ) ^ 2 * exp (-22) :=
  den_strictAntiOn (show (22 : ℝ) ∈ Set.Ici 2 by norm_num) (show (30 : ℝ) ∈ Set.Ici 2 by norm_num)
    (by norm_num)
example : (30 : ℝ) * exp (-30) ≤ 22 * exp (-22) := c_mul_exp_neg_le (by norm_num)

-- `|a| = k w` at `(3,6,1)`.
example : |aCoord 3 6 1| = 3 * wRad 3 6 1 := by
  rw [abs_aCoord]; norm_num

-- The sparse hypothesis at `(k, n) = (128, 2816)` (`c = 22`).
example : ((2816 : ℕ) : ℝ) * exp (-ratio 128 2816) ≤ 1 / 1000 :=
  sparse_bound (by norm_num) le_rfl (by norm_num)

lemma ceil_258_129 : ⌈((258 : ℕ) : ℝ) / ((129 : ℕ) : ℝ)⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

-- (c) the cover at `(k,n,j) = (129,258,9)` (`c = 2`, the prism `low` in the document's
-- worked example) and at `(3,6,2)`.
example : ∃ o : Owner, o.dom 129 258 9 :=
  coverage (by norm_num) (by norm_num) (by norm_num) (by rw [ceil_258_129]; norm_num)

example : ∃ o : Owner, o.dom 3 6 2 :=
  coverage (by norm_num) (by norm_num) (by norm_num) (by rw [Main.ceil_six_three]; norm_num)

-- The node `(129, 258, 1)` belongs to the counting owner (active index 1, forward half).
example : Owner.count129.dom 129 258 1 := by
  refine ⟨⟨by norm_num, by norm_num, le_rfl, ?_⟩, le_rfl, Or.inl ?_⟩
  · unfold degD; rw [ceil_258_129]; norm_num
  · simp [jAct]

-- (c) the partition theorem, instantiated with a non-trivial node predicate: `G k n j` says
-- "`(k,n,j)` lies in the domain of some owner". `Owners G` holds by definition, and the
-- partition theorem gives the cover at `(3,6,2)`.
example : ∃ o : Owner, o.dom 3 6 2 :=
  partition (G := fun k n j => ∃ o : Owner, o.dom k n j) (fun o _ _ _ h => ⟨o, h⟩)
    3 6 (by norm_num) (by norm_num) 2 (by norm_num) (by rw [Main.ceil_six_three]; norm_num)

-- (c) the partition theorem with `G k n j := t² ≤ λ`, whose owners hold by (a).
example : tCoord 3 6 2 ^ 2 ≤ lam 3 6 2 := by
  refine partition (G := fun k n j => tCoord k n j ^ 2 ≤ lam k n j) ?_ 3 6 (by norm_num)
    (by norm_num) 2 (by norm_num) (by rw [Main.ceil_six_three]; norm_num)
  intro o k n j ho
  have hN : GridNode k n j := by
    cases o <;> first
      | exact ho.1
  exact (curvature_node (by have := hN.1; omega) hN.2.2.1 hN.2.2.2).2.2.1

-- (d) the join at `(k, n) = (3, 7)` (`D = 4`): if the owners hold for (G), the h*-polynomial
-- of `Δ(3,7)` has 4 distinct negative simple roots.
example (hO : Owners SignG) :
    Main.SimpleNegativeRoots ((Reductions.hStar 3 7).map (Int.castRingHom ℝ)) 4 := by
  have h := (join hO).2.2 3 7 (by norm_num) (by norm_num) (by decide)
  rwa [Reversal.ceil_seven_thirds] at h

end Examples

end Hypersimplex.Ownership

#print axioms Hypersimplex.Ownership.abs_aCoord
#print axioms Hypersimplex.Ownership.curvature_node
#print axioms Hypersimplex.Ownership.uAct_forward
#print axioms Hypersimplex.Ownership.uAct_reversed
#print axioms Hypersimplex.Ownership.one_le_jAct
#print axioms Hypersimplex.Ownership.den_strictAntiOn
#print axioms Hypersimplex.Ownership.den_at_22
#print axioms Hypersimplex.Ownership.den_bound
#print axioms Hypersimplex.Ownership.c_mul_exp_neg_le
#print axioms Hypersimplex.Ownership.sparse_bound
#print axioms Hypersimplex.Ownership.coverage_low
#print axioms Hypersimplex.Ownership.coverage_mid
#print axioms Hypersimplex.Ownership.coverage_high
#print axioms Hypersimplex.Ownership.coverage
#print axioms Hypersimplex.Ownership.partition
#print axioms Hypersimplex.Ownership.join
