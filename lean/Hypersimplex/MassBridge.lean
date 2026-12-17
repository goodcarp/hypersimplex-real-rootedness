import Hypersimplex.Ownership

/-!
# The absolute-mass bridge (chapters 3, 4 and 8)

In plain words: chapters 3, 4 and 8 of `PROOF-6.md` prove, at certain
grid nodes, that the sum of the moduli of all the terms of the root formula other than the two
principal roots, divided by the modulus of the principal pair, is below 1 (the "opposing mass").
This file proves, with exact algebra only, that this gives the sign condition `Ownership.SignG`
at the node, and puts the statement in the form the owners `sparse` and `low` of
`Ownership.lean` need. No analytic estimate and no interval certificate is formalized here: the
mass bounds themselves stay hypotheses.

Lines of `PROOF-6.md`: chapter 3, lines 696 to 750 (the nearest pair, "charging every root at its
nearest modulus", the doubled modulus at `ell = 1`); chapter 4, lines 751 to 757 ("the absolute
section estimate gives the required sign"); chapter 8, lines 1453 to 1474 (the split of the nodes
into counting nodes `j ≤ J_k` and section nodes) and 1513 to 1539 ("every remaining section
root", "it proves (G) on both halves").

What is proved, with `x_j = r_j^k` (`Assembly.node`), `y_j = 1/x_j` (`Assembly.nodeRev`):

* (1) `OF k n j`: the forward opposing mass, `[Σ C(n,q)/(k-q) |v|^q/|1-v|^n] / ref_j` over all
  `q < k`, `v^(k-q) = -x_j`, except the two principal roots `r_j e^{±iπ/k}` of section 0, with
  `ref_j = (2/k) |1 - r_j e^{iπ/k}|^(-n)` (`refj`). `OR k n j`: the same for formula (R) at `y_j`
  (`|v|^(n-q)` in place of `|v|^q`, principal roots `r_j^(-1) e^{∓iπ/k}`). Agreement with
  `Assembly`: `norm_termF`, `norm_termR`, `refj_eq_pairMass`, `norm_pairF_eq_refj`,
  `norm_pairR_eq`, `OF_eq_ratio`, `OR_eq_ratio`, `OF_lt_one_iff`, `OR_lt_one_iff`.
* (2) `signG_of_OF_lt_one`, `signG_of_OR_lt_one`, `signG_of_mass`: at every node
  `1 ≤ j ≤ D - 1` of every pair `2 ≤ k`, `2k ≤ n` (both halves, both forms), `O < 1` gives
  `SignG`. The signed principal pair is exactly `+ref_j` (`signed_pairF`, and `signed_pairR` for
  (R) with its prefactor), the rest is at most `O · ref_j` (`norm_rest_le`, `norm_restR_le`), and
  `(-1)^j Re rootSum(x_j) ≥ ref_j (1 - O_F)` (`signed_rootSum_ge`). Also: **the two forms are the
  same number**, `OR k n j = OF k n j` at every node (`OR_eq_OF`), because `v ↦ 1/v` maps the
  terms of (F) at `x_j` onto those of (R) at `y_j` with the same moduli.
* (5) `owner_signG_of_mass`, `owner_signG_of_mass_halves`: for any owner `o`, if every node of its
  domain has `O_F < 1` or `O_R < 1` (or `O_F < 1` on the forward half and `O_R < 1` on the
  reversed half), then `∀ k n j, o.dom k n j → SignG k n j`, which is `o`'s entry of
  `Ownership.Owners SignG`. `sparse_signG_of_mass` is the owner `sparse` (chapter 4) with its
  domain written out. For `low` (chapter 8) the mass covers only the section nodes:
  `low_sections_signG_of_mass` gives `SignG` at the nodes of `low` that are not counting nodes
  (`LowCount`: forward and `j ≤ J_k`, with `J_k = 0, 1, 2` for `k ≤ 4`, `5 ≤ k ≤ 9`, `k ≥ 10`),
  and `low_signG_of_mass` joins it with a separate counting hypothesis at the counting nodes.
* (3) `OF_split`, `OR_split`: for every cut, `O = O_0 + O_small + O_large` (the other roots of
  section 0; the sections `1 ≤ q ≤ qcut`; the sections `q > qcut`), and `signG_of_split_F`,
  `signG_of_split_R`: three bounds with sum below 1 give `SignG`. `OFsmall_eq`, `OFlarge_eq`,
  `ORsmall_eq`, `ORlarge_eq` write the last two pieces section by section (all roots).
* (4) `norm_of_mem_nthRoots`: every root of section `q` has modulus `ρ_q = x^(1/(k-q))`, so
  `sectionF_eq`, `sectionR_eq`: the section mass is `C(n,q)/(k-q) · ρ_q^q · Σ_v |1-v|^(-n)`
  (`ρ_q^(n-q)` for (R)). `normSq_one_sub`: `|1 - ρ e^{iθ}|^2 = 1 - 2ρ cos θ + ρ^2`, increasing in
  `θ` on `[0, π]` (`normSq_one_sub_monotoneOn`, strictly for `ρ > 0`). `cos_arg_le_of_mem`,
  `nearest_le`: every root of `v^l = -x` is at least as far from 1 as `ρ e^{iπ/l}` (itself a
  root, `rho_exp_mem`), so each term is at most the term at the smallest angle
  (`massF_le_nearest`, `massR_le_nearest`) and a whole section is at most
  `C(n,q) ρ_q^q |1 - ρ_q e^{iπ/(k-q)}|^(-n)` (`sectionF_le`, `sectionR_le`),
  i.e. at most `(k/2) C(n,q) ρ_q^q (Γ_k/Γ_ℓ)^n · ref_j` (`sectionF_div_refj_le`).

Hypotheses added openly. The bridges take `2 ≤ k` (the unit says `3 ≤ k`; `2 ≤ k` is weaker, so
the theorems are stronger) and `2k ≤ n` and the node `1 ≤ j < n - ⌈n/k⌉`. `OR_eq_OF` needs only
`k ≤ n`, `1 ≤ j` and `jk + n < nk`. Nothing else.
-/

open Polynomial Finset

namespace Hypersimplex.MassBridge

open Hypersimplex Hypersimplex.Assembly

noncomputable section

/-! ## (1) The opposing mass, forward and reversed -/

/-- The modulus of the term of (F) at `⟨q, v⟩`: `C(n,q)/(k-q) · |v|^q / |1-v|^n`. -/
def massF (k n : ℕ) (p : Σ _ : ℕ, ℂ) : ℝ :=
  (n.choose p.1 : ℝ) / ((k - p.1 : ℕ) : ℝ) * ‖p.2‖ ^ p.1 / ‖1 - p.2‖ ^ n

/-- The modulus of the term of (R) at `⟨q, v⟩`, without the prefactor `(-1)^(D+n) y^(-m)`:
`C(n,q)/(k-q) · |v|^(n-q) / |1-v|^n`. -/
def massR (k n : ℕ) (p : Σ _ : ℕ, ℂ) : ℝ :=
  (n.choose p.1 : ℝ) / ((k - p.1 : ℕ) : ℝ) * ‖p.2‖ ^ (n - p.1) / ‖1 - p.2‖ ^ n

/-- `ref_j = (2/k) |1 - r_j e^{iπ/k}|^(-n)`, the sum of the moduli of the two principal terms. -/
def refj (k n j : ℕ) : ℝ :=
  2 / k * (‖(1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)‖ ^ n)⁻¹

/-- The forward opposing mass `O_F`: the moduli of all terms of (F) at `x_j = r_j^k` other than
the two principal roots `⟨0, r_j e^{±iπ/k}⟩`, added up, divided by `ref_j`. -/
def OF (k n j : ℕ) : ℝ :=
  (∑ p ∈ idxF k (node k n j) \ principalF k n j, massF k n p) / refj k n j

/-- The reversed opposing mass `O_R`: the moduli of all terms of (R) at `y_j = r_j^(-k) = 1/x_j`
other than the two principal roots `⟨0, r_j^(-1) e^{∓iπ/k}⟩`, added up, divided by `ref_j`. -/
def OR (k n j : ℕ) : ℝ :=
  (∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j, massR k n p) / refj k n j

/-- `‖termF‖` (Assembly) is `massF`. -/
theorem norm_termF (k n : ℕ) (p : Σ _ : ℕ, ℂ) : ‖termF k n p‖ = massF k n p := by
  rw [termF, massF]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  ring

/-- `‖termR‖` (Assembly) is `y^(-m)` times `massR`. -/
theorem norm_termR (k n D m : ℕ) (y : ℝ) (hy : 0 < y) (p : Σ _ : ℕ, ℂ) :
    ‖termR k n D m y p‖ = (y ^ m)⁻¹ * massR k n p := by
  rw [termR, massR]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hy m))]
  ring

/-- `|1 - r_j e^{iπ/k}| = sin(π/k)/sin((j+c)π/n)` (law of sines, `GridSign`). -/
theorem norm_one_sub_vPlus {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ‖(1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)‖ =
      Real.sin (Real.pi / k) / Real.sin (((j : ℝ) + (n : ℝ) / k) * Real.pi / n) := by
  obtain ⟨hk, hn⟩ := grid_pos_of hjk
  obtain ⟨h1, h2, h3⟩ := grid_hyp hj hjk
  have hs := div_pos (sin_alpha_pos h1 h2 h3) (sin_add_pos h1 h2 h3)
  rw [gridR_eq_sineRatio hk hn, one_sub_ratio_mul_exp_pos h1 h2 h3, norm_mul, Complex.norm_exp,
    grid_angle hk hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  simp

/-- `ref_j` is Assembly's `pairMass = (2/k)(sin((j+c)π/n)/sin(π/k))^n`. -/
theorem refj_eq_pairMass {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    refj k n j = pairMass k n j := by
  rw [refj, norm_one_sub_vPlus hj hjk, pairMass, ← inv_pow, inv_div]

theorem refj_pos {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) : 0 < refj k n j := by
  rw [refj_eq_pairMass hj hjk]; exact pairMass_pos hj hjk

/-- `ref_j = ‖P‖`, the modulus of the principal pair of (F). -/
theorem norm_pairF_eq_refj {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ‖pairF k n j‖ = refj k n j :=
  (norm_pairF hj hjk).trans (refj_eq_pairMass hj hjk).symm

/-- **The signed principal pair is exactly `+ref_j`**: `(-1)^j P = ref_j`. -/
theorem signed_pairF {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    (-1 : ℂ) ^ j * pairF k n j = (refj k n j : ℂ) := by
  rw [pairF_eq hj hjk, refj_eq_pairMass hj hjk]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem pairMassR_eq {k n m j : ℕ} :
    pairMassR k n m j = (nodeRev k n j ^ m)⁻¹ * pairMass k n j := by
  rw [pairMassR, pairMass, nodeRev]
  ring

/-- The (R) pair with its prefactor, times its sign `(-1)^(D+j)`, is `y_j^(-m) ref_j > 0`. -/
theorem signed_pairR {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    (-1 : ℂ) ^ (D + j) * pairR k n D m j = (((nodeRev k n j ^ m)⁻¹ * refj k n j : ℝ) : ℂ) := by
  rw [pairR_eq hj hjk, pairMassR_eq, refj_eq_pairMass hj hjk]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- `‖P_R‖ = y_j^(-m) ref_j`. -/
theorem norm_pairR_eq {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    ‖pairR k n D m j‖ = (nodeRev k n j ^ m)⁻¹ * refj k n j := by
  rw [pairR_eq_mul hj hjk, norm_mul, norm_pairF_eq_refj hj hjk, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (inv_pos.mpr (pow_pos (nodeRev_pos hj hjk) m))]

theorem sum_norm_termF (k n : ℕ) (s : Finset (Σ _ : ℕ, ℂ)) :
    ∑ p ∈ s, ‖termF k n p‖ = ∑ p ∈ s, massF k n p :=
  Finset.sum_congr rfl fun p _ => norm_termF k n p

theorem sum_norm_termR (k n D m : ℕ) {y : ℝ} (hy : 0 < y) (s : Finset (Σ _ : ℕ, ℂ)) :
    ∑ p ∈ s, ‖termR k n D m y p‖ = (y ^ m)⁻¹ * ∑ p ∈ s, massR k n p := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => norm_termR k n D m y hy p

/-- (1) `O_F < 1` is exactly the hypothesis of `Assembly.grid_sign_of_mass_lt`. -/
theorem OF_lt_one_iff {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    OF k n j < 1 ↔
      ∑ p ∈ idxF k (node k n j) \ principalF k n j, ‖termF k n p‖ < ‖pairF k n j‖ := by
  rw [OF, div_lt_one (refj_pos hj hjk), norm_pairF_eq_refj hj hjk, sum_norm_termF]

/-- (1) `O_R < 1` is exactly the hypothesis of `Assembly.grid_sign_of_massR_lt`, for any `D`,
`m` in the prefactor. -/
theorem OR_lt_one_iff {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    OR k n j < 1 ↔
      ∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j, ‖termR k n D m (nodeRev k n j) p‖ <
        ‖pairR k n D m j‖ := by
  rw [OR, div_lt_one (refj_pos hj hjk), sum_norm_termR k n D m (nodeRev_pos hj hjk),
    norm_pairR_eq hj hjk, mul_lt_mul_iff_right₀ (inv_pos.mpr (pow_pos (nodeRev_pos hj hjk) m))]

/-- (1) `O_F` is Assembly's ratio `(Σ ‖termF‖)/pairMass` of `grid_sign_of_ratio_lt`. -/
theorem OF_eq_ratio {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    OF k n j =
      (∑ p ∈ idxF k (node k n j) \ principalF k n j, ‖termF k n p‖) / pairMass k n j := by
  rw [OF, sum_norm_termF, refj_eq_pairMass hj hjk]

/-- (1) `O_R` is the ratio `(Σ ‖termR‖)/‖P_R‖` with Assembly's (R) terms and pair, prefactor
included, for any `D`, `m`. -/
theorem OR_eq_ratio {k n j : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k) (D m : ℕ) :
    OR k n j =
      (∑ p ∈ idxF k (nodeRev k n j) \ principalR k n j, ‖termR k n D m (nodeRev k n j) p‖) /
        ‖pairR k n D m j‖ := by
  have hym : (nodeRev k n j ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_pos (nodeRev_pos hj hjk) m).ne'
  rw [OR, sum_norm_termR k n D m (nodeRev_pos hj hjk), norm_pairR_eq hj hjk,
    mul_div_mul_left _ _ hym]

/-- (2) Everything other than the principal pair is at most `O_F · ref_j` in modulus. -/
theorem norm_rest_le {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    ‖FormulaFAll.rootSum k n (node k n j) - pairF k n j‖ ≤ OF k n j * refj k n j := by
  rw [rootSum_sub_pairF hk hj hjk, OF, div_mul_cancel₀ _ (refj_pos hj hjk).ne', ←
    sum_norm_termF]
  exact norm_sum_le _ _

/-- (2) The same for (R) at `y_j` with its prefactor: at most `y_j^(-m) · O_R · ref_j`. -/
theorem norm_restR_le {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (D m : ℕ) :
    ‖sideR k n D m (nodeRev k n j) - pairR k n D m j‖ ≤
      (nodeRev k n j ^ m)⁻¹ * (OR k n j * refj k n j) := by
  rw [sideR_sub_pairR hk hj hjk, OR, div_mul_cancel₀ _ (refj_pos hj hjk).ne', ←
    sum_norm_termR k n D m (nodeRev_pos hj hjk)]
  exact norm_sum_le _ _

/-- (2), quantitative: `(-1)^j Re rootSum(x_j) ≥ ref_j (1 - O_F)`. -/
theorem signed_rootSum_ge {k n j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    refj k n j * (1 - OF k n j) ≤
      (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  set R := FormulaFAll.rootSum k n (node k n j)
  have e1 : (-1 : ℂ) ^ j * R - (refj k n j : ℂ) = (-1 : ℂ) ^ j * (R - pairF k n j) := by
    rw [mul_sub, signed_pairF hj hjk]
  have h3 : ‖(-1 : ℂ) ^ j * R - (refj k n j : ℂ)‖ ≤ OF k n j * refj k n j := by
    rw [e1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_rest_le hk hj hjk
  have h4 := Complex.abs_re_le_norm ((-1 : ℂ) ^ j * R - (refj k n j : ℂ))
  have h5 : ((-1 : ℂ) ^ j * R - (refj k n j : ℂ)).re = (-1 : ℝ) ^ j * R.re - refj k n j := by
    rw [Complex.sub_re, Complex.ofReal_re,
      show ((-1 : ℂ)) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [h5] at h4
  have h6 := (abs_le.mp (h4.trans h3)).1
  nlinarith

/-! ## (2) The bridge at a node -/

/-- At a node, `SignG` is the sign of the real part of the root expression of (F)
(`Main.node_sign_iff`, `Main.hStar_eq_numerator`). -/
theorem signG_iff_rootSum {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) :
    Ownership.SignG k n j ↔ 0 < (-1 : ℝ) ^ j * (FormulaFAll.rootSum k n (node k n j)).re := by
  rw [Ownership.SignG, Main.hStar_eq_numerator (by omega) (by omega)]
  exact (Main.node_sign_iff hk hkn hj hjD).1.trans (Main.node_sign_iff hk hkn hj hjD).2

/-- **(2) The bridge, forward form.** At every node `1 ≤ j ≤ D - 1` of every pair `2 ≤ k`,
`2k ≤ n` (either half): `O_F < 1` implies `SignG k n j`. -/
theorem signG_of_OF_lt_one {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (h : OF k n j < 1) : Ownership.SignG k n j := by
  have hjk := node_hyp (by omega) hj hjD
  exact (signG_iff_rootSum hk hkn hj hjD).mpr
    (grid_sign_of_mass_lt hk hj hjD ((OF_lt_one_iff hj hjk).mp h))

/-- **(2) The bridge, reversed form.** At every node `1 ≤ j ≤ D - 1` of every pair `2 ≤ k`,
`2k ≤ n` (either half): `O_R < 1` implies `SignG k n j`. -/
theorem signG_of_OR_lt_one {k n j : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hj : 1 ≤ j)
    (hjD : j < n - ⌈(n : ℝ) / k⌉₊) (h : OR k n j < 1) : Ownership.SignG k n j := by
  have hjk := node_hyp (by omega) hj hjD
  exact (signG_iff_rootSum hk hkn hj hjD).mpr
    (grid_sign_of_massR_lt hk hkn hj hjD ((OR_lt_one_iff hj hjk _ _).mp h))

/-! ### The two forms are one number -/

/-- The (R) mass of `⟨q, w⟩` is the (F) mass of `⟨q, 1/w⟩`. -/
theorem massF_one_div {k n q : ℕ} (hq : q ≤ n) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    massF k n ⟨q, 1 / w⟩ = massR k n ⟨q, w⟩ := by
  have h := congrArg norm (Reversal.inv_term hw0 hw1 hq)
  simp only [norm_div, norm_pow, norm_mul, norm_neg, norm_one, one_pow, one_mul] at h
  simp only [massF, massR, norm_div, norm_one]
  rw [mul_div_assoc, mul_div_assoc, h]

/-- `1/(r_j e^{iπ/k}) = r_j^(-1) e^{-iπ/k}`. -/
theorem one_div_vPlus (k n j : ℕ) : 1 / vPlus k n j = wMinus k n j := by
  rw [vPlus, wMinus, one_div, mul_inv, ← Complex.exp_neg]
  push_cast
  ring_nf

theorem one_div_vMinus (k n j : ℕ) : 1 / vMinus k n j = wPlus k n j := by
  rw [vMinus, wPlus, one_div, mul_inv, ← Complex.exp_neg, neg_neg]
  push_cast
  ring_nf

theorem one_div_wMinus (k n j : ℕ) : 1 / wMinus k n j = vPlus k n j := by
  rw [← one_div_vPlus, one_div_one_div]

theorem one_div_wPlus (k n j : ℕ) : 1 / wPlus k n j = vMinus k n j := by
  rw [← one_div_vMinus, one_div_one_div]

/-- The reciprocal map on indices, `⟨q, v⟩ ↦ ⟨q, 1/v⟩`. -/
def recip (p : Σ _ : ℕ, ℂ) : Σ _ : ℕ, ℂ := ⟨p.1, 1 / p.2⟩

theorem recip_recip (p : Σ _ : ℕ, ℂ) : recip (recip p) = p := by
  rcases p with ⟨q, v⟩
  simp [recip]

theorem recip_mem_idxF {k : ℕ} {x : ℝ} {p : Σ _ : ℕ, ℂ} (hp : p ∈ idxF k x) :
    recip p ∈ idxF k (1 / x) := by
  rcases p with ⟨q, v⟩
  simp only [recip]
  rw [idxF, Finset.mem_sigma, Finset.mem_range] at hp ⊢
  obtain ⟨hq, hv⟩ := hp
  dsimp only at hq hv ⊢
  exact ⟨hq, Reversal.one_div_mem (by omega) hv⟩

theorem recip_mem_principalF_iff {k n j : ℕ} (p : Σ _ : ℕ, ℂ) :
    recip p ∈ principalF k n j ↔ p ∈ principalR k n j := by
  rcases p with ⟨q, v⟩
  simp only [recip, principalF, principalR, Finset.mem_insert, Finset.mem_singleton,
    Sigma.mk.inj_iff, heq_eq_eq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · left; refine ⟨rfl, ?_⟩
      rw [← one_div_vPlus, ← h, one_div_one_div]
    · right; refine ⟨rfl, ?_⟩
      rw [← one_div_vMinus, ← h, one_div_one_div]
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · left; exact ⟨rfl, by rw [h, one_div_wMinus]⟩
    · right; exact ⟨rfl, by rw [h, one_div_wPlus]⟩

/-- **The two forms are the same number**: `O_R = O_F` at every node. The map `v ↦ 1/v` sends
the roots of section `q` at `y_j` onto those at `x_j`, the principal roots onto the principal
roots, and `massR ⟨q, w⟩ = massF ⟨q, 1/w⟩` (`Reversal.inv_term`). -/
theorem OR_eq_OF {k n j : ℕ} (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j * k + n < n * k) :
    OR k n j = OF k n j := by
  have hy := nodeRev_pos hj hjk
  rw [OR, OF]
  congr 1
  refine Finset.sum_nbij' recip recip ?_ ?_ (fun p _ => recip_recip p)
    (fun p _ => recip_recip p) ?_
  · intro p hp
    rw [Finset.mem_sdiff] at hp ⊢
    refine ⟨?_, ?_⟩
    · have := recip_mem_idxF hp.1
      rwa [one_div_nodeRev] at this
    · rw [recip_mem_principalF_iff]; exact hp.2
  · intro p hp
    rw [Finset.mem_sdiff] at hp ⊢
    refine ⟨?_, ?_⟩
    · have := recip_mem_idxF hp.1
      rwa [one_div_node] at this
    · intro h
      apply hp.2
      rw [← recip_recip p, recip_mem_principalF_iff]
      exact h
  · rintro ⟨q, w⟩ hp
    rw [Finset.mem_sdiff, idxF, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨⟨hq, hw⟩, -⟩ := hp
    dsimp only at hq hw
    have hl : 0 < k - q := by omega
    exact (massF_one_div (by omega) (Reversal.ne_zero_of_mem hl hy hw)
      (Reversal.ne_one_of_mem hl hy hw)).symm

/-! ## (5) The owners -/

/-- (2) bundled: at a grid node, `O_F < 1` or `O_R < 1` gives `SignG`. -/
theorem signG_of_mass {k n j : ℕ} (hN : Ownership.GridNode k n j)
    (h : OF k n j < 1 ∨ OR k n j < 1) : Ownership.SignG k n j := by
  obtain ⟨hk, hkn, hj, hjD⟩ := hN
  rcases h with h | h
  · exact signG_of_OF_lt_one hk hkn hj hjD h
  · exact signG_of_OR_lt_one hk hkn hj hjD h

/-- Every owner domain is a set of grid nodes. -/
theorem gridNode_of_dom {o : Ownership.Owner} {k n j : ℕ} (h : o.dom k n j) :
    Ownership.GridNode k n j := by
  cases o <;> simp only [Ownership.Owner.dom, Ownership.PrismDom, Ownership.ZoneDom] at h <;>
    exact h.1

/-- (5) For any set `Dom` of grid nodes: `O_F < 1 ∨ O_R < 1` on `Dom` gives `SignG` on `Dom`. -/
theorem signG_of_mass_on {Dom : ℕ → ℕ → ℕ → Prop}
    (hDom : ∀ k n j, Dom k n j → Ownership.GridNode k n j)
    (hM : ∀ k n j, Dom k n j → OF k n j < 1 ∨ OR k n j < 1) :
    ∀ k n j, Dom k n j → Ownership.SignG k n j :=
  fun k n j hD => signG_of_mass (hDom k n j hD) (hM k n j hD)

/-- **(5) Owner form.** For any owner `o` of `Ownership.lean`: if every node of its domain has
`O_F < 1` or `O_R < 1`, then `o`'s entry of `Ownership.Owners SignG` holds. -/
theorem owner_signG_of_mass (o : Ownership.Owner)
    (hM : ∀ k n j, o.dom k n j → OF k n j < 1 ∨ OR k n j < 1) :
    ∀ k n j, o.dom k n j → Ownership.SignG k n j :=
  signG_of_mass_on (fun _ _ _ h => gridNode_of_dom h) hM

/-- **(5) Owner form, per half**: `O_F < 1` at the forward nodes (`2jk + n ≤ nk`) and `O_R < 1` at
the reversed nodes of the domain. -/
theorem owner_signG_of_mass_halves (o : Ownership.Owner)
    (hF : ∀ k n j, o.dom k n j → Ownership.Forward k n j → OF k n j < 1)
    (hR : ∀ k n j, o.dom k n j → ¬ Ownership.Forward k n j → OR k n j < 1) :
    ∀ k n j, o.dom k n j → Ownership.SignG k n j := by
  refine owner_signG_of_mass o fun k n j hD => ?_
  by_cases hf : Ownership.Forward k n j
  · exact Or.inl (hF k n j hD hf)
  · exact Or.inr (hR k n j hD hf)

/-- **(5) The owner `sparse` (chapter 4, lines 753-754)**, with its domain written out: `k ≥ 65`,
`n ≥ 22k`, `n e^{-c} ≤ 1/1000`, `λ ≤ 12`, every node of either half. -/
theorem sparse_signG_of_mass
    (hM : ∀ k n j, Ownership.GridNode k n j → 65 ≤ k → 22 * k ≤ n →
      (n : ℝ) * Real.exp (-Ownership.ratio k n) ≤ 1 / 1000 → Ownership.lam k n j ≤ 12 →
      OF k n j < 1 ∨ OR k n j < 1) :
    ∀ k n j, Ownership.Owner.sparse.dom k n j → Ownership.SignG k n j := by
  refine owner_signG_of_mass .sparse fun k n j hD => ?_
  obtain ⟨hN, h65, h22, hs, hl⟩ := hD
  exact hM k n j hN h65 h22 hs hl

/-- `J_k` of chapter 8 (lines 1470-1471): `0` for ranks `≤ 4`, `1` for `5..9`, `2` from `10`. -/
def Jk (k : ℕ) : ℕ := if k ≤ 4 then 0 else if k ≤ 9 then 1 else 2

/-- The counting nodes of chapter 8 (lines 1471-1472): forward nodes with `j ≤ J_k`. Every other
node of the low-rank domain is a section node. -/
def LowCount (k n j : ℕ) : Prop := Ownership.Forward k n j ∧ j ≤ Jk k

/-- **(5) The owner `low` (chapter 8), mass part.** At the section nodes of `low` (the nodes that
are not counting nodes), `O_F < 1 ∨ O_R < 1` gives `SignG`. The counting nodes are not covered by
this file. -/
theorem low_sections_signG_of_mass
    (hM : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ LowCount k n j →
      OF k n j < 1 ∨ OR k n j < 1) :
    ∀ k n j, Ownership.Owner.low.dom k n j → ¬ LowCount k n j → Ownership.SignG k n j :=
  fun k n j hD hC => signG_of_mass (gridNode_of_dom hD) (hM k n j hD hC)

/-- **(5) The owner `low`, joined**: the mass part at the section nodes plus a separate
hypothesis at the counting nodes (`J_k` forward counts, not formalized here) give `low`'s entry of
`Ownership.Owners SignG`. -/
theorem low_signG_of_mass
    (hM : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ LowCount k n j →
      OF k n j < 1 ∨ OR k n j < 1)
    (hC : ∀ k n j, Ownership.Owner.low.dom k n j → LowCount k n j → Ownership.SignG k n j) :
    ∀ k n j, Ownership.Owner.low.dom k n j → Ownership.SignG k n j := by
  intro k n j hD
  by_cases h : LowCount k n j
  · exact hC k n j hD h
  · exact low_sections_signG_of_mass hM k n j hD h

/-! ## (3) The split `O = O_0 + O_small + O_large` -/

/-- Split of a sum over indices `⟨q, v⟩` by `q = 0`, `1 ≤ q ≤ qcut`, `qcut < q`. -/
theorem sum_split3 (s : Finset (Σ _ : ℕ, ℂ)) (f : (Σ _ : ℕ, ℂ) → ℝ) (qcut : ℕ) :
    ∑ p ∈ s, f p = ∑ p ∈ s.filter (fun p => p.1 = 0), f p +
      ∑ p ∈ s.filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ qcut), f p +
      ∑ p ∈ s.filter (fun p => qcut < p.1), f p := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : p.1 = 0
  · rw [if_pos h0, if_neg (by omega), if_neg (by omega)]; ring
  · by_cases h1 : p.1 ≤ qcut
    · rw [if_neg h0, if_pos ⟨by omega, h1⟩, if_neg (by omega)]; ring
    · rw [if_neg h0, if_neg (by omega), if_pos (by omega)]; ring

/-- `O_0`: the roots of section 0 other than the principal pair (forward). -/
def OF0 (k n j : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (node k n j) \ principalF k n j).filter (fun p => p.1 = 0), massF k n p) /
    refj k n j

/-- `O_small`: the sections `1 ≤ q ≤ qcut`, all their roots (forward). -/
def OFsmall (k n j qcut : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (node k n j) \ principalF k n j).filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ qcut),
    massF k n p) / refj k n j

/-- `O_large`: the sections `q > qcut`, all their roots (forward). -/
def OFlarge (k n j qcut : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (node k n j) \ principalF k n j).filter (fun p => qcut < p.1), massF k n p) /
    refj k n j

/-- `O_0` for (R). -/
def OR0 (k n j : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (nodeRev k n j) \ principalR k n j).filter (fun p => p.1 = 0), massR k n p) /
    refj k n j

/-- `O_small` for (R). -/
def ORsmall (k n j qcut : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (nodeRev k n j) \ principalR k n j).filter (fun p => 1 ≤ p.1 ∧ p.1 ≤ qcut),
    massR k n p) / refj k n j

/-- `O_large` for (R). -/
def ORlarge (k n j qcut : ℕ) : ℝ :=
  (∑ p ∈ (idxF k (nodeRev k n j) \ principalR k n j).filter (fun p => qcut < p.1),
    massR k n p) / refj k n j

/-- **(3)** `O_F = O_0 + O_small + O_large` for every cut. -/
theorem OF_split (k n j qcut : ℕ) :
    OF k n j = OF0 k n j + OFsmall k n j qcut + OFlarge k n j qcut := by
  rw [OF, OF0, OFsmall, OFlarge, ← add_div, ← add_div, sum_split3 _ _ qcut]

/-- **(3)** `O_R = O_0 + O_small + O_large` for every cut. -/
theorem OR_split (k n j qcut : ℕ) :
    OR k n j = OR0 k n j + ORsmall k n j qcut + ORlarge k n j qcut := by
  rw [OR, OR0, ORsmall, ORlarge, ← add_div, ← add_div, sum_split3 _ _ qcut]

/-- **(3)** Three separate bounds on the pieces of `O_F` with sum below 1 give `SignG`. -/
theorem signG_of_split_F {k n j : ℕ} (hN : Ownership.GridNode k n j) (qcut : ℕ) {a b c : ℝ}
    (h0 : OF0 k n j ≤ a) (hs : OFsmall k n j qcut ≤ b) (hl : OFlarge k n j qcut ≤ c)
    (habc : a + b + c < 1) : Ownership.SignG k n j :=
  signG_of_mass hN (Or.inl (by rw [OF_split k n j qcut]; linarith))

/-- **(3)** The same for the pieces of `O_R`. -/
theorem signG_of_split_R {k n j : ℕ} (hN : Ownership.GridNode k n j) (qcut : ℕ) {a b c : ℝ}
    (h0 : OR0 k n j ≤ a) (hs : ORsmall k n j qcut ≤ b) (hl : ORlarge k n j qcut ≤ c)
    (habc : a + b + c < 1) : Ownership.SignG k n j :=
  signG_of_mass hN (Or.inr (by rw [OR_split k n j qcut]; linarith))

/-- The mass of section `q` of (F) at `x`, all its roots. -/
def sectionF (k n : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), massF k n ⟨q, v⟩

/-- The mass of section `q` of (R) at `y`, all its roots. -/
def sectionR (k n : ℕ) (y : ℝ) (q : ℕ) : ℝ :=
  ∑ v ∈ nthRootsFinset (k - q) (-(y : ℂ)), massR k n ⟨q, v⟩

/-- For a predicate `P` on `q` that excludes `q = 0`, the non-principal indices with `P q` are all
indices with `P q`, grouped by section. -/
theorem filter_sdiff_eq_sigma {k : ℕ} {x : ℝ} {pr : Finset (Σ _ : ℕ, ℂ)}
    (hpr : ∀ p ∈ pr, p.1 = 0) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, P q → 1 ≤ q) :
    (idxF k x \ pr).filter (fun p => P p.1) =
      ((range k).filter P).sigma fun q => nthRootsFinset (k - q) (-(x : ℂ)) := by
  ext ⟨q, v⟩
  simp only [Finset.mem_filter, Finset.mem_sdiff, idxF, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hq, hv⟩, -⟩, hPq⟩
    exact ⟨⟨hq, hPq⟩, hv⟩
  · rintro ⟨⟨hq, hPq⟩, hv⟩
    refine ⟨⟨⟨hq, hv⟩, fun h => ?_⟩, hPq⟩
    have := hpr _ h
    have := hP q hPq
    simp only at *
    omega

theorem principalF_fst {k n j : ℕ} : ∀ p ∈ principalF k n j, p.1 = 0 := by
  intro p hp
  rw [principalF, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> rfl

theorem principalR_fst {k n j : ℕ} : ∀ p ∈ principalR k n j, p.1 = 0 := by
  intro p hp
  rw [principalR, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> rfl

/-- `O_small` section by section. -/
theorem OFsmall_eq (k n j qcut : ℕ) :
    OFsmall k n j qcut =
      (∑ q ∈ (range k).filter (fun q => 1 ≤ q ∧ q ≤ qcut), sectionF k n (node k n j) q) /
        refj k n j := by
  rw [OFsmall, filter_sdiff_eq_sigma principalF_fst (fun q => 1 ≤ q ∧ q ≤ qcut)
    (fun q h => h.1), Finset.sum_sigma]
  rfl

/-- `O_large` section by section. -/
theorem OFlarge_eq (k n j qcut : ℕ) :
    OFlarge k n j qcut =
      (∑ q ∈ (range k).filter (fun q => qcut < q), sectionF k n (node k n j) q) /
        refj k n j := by
  rw [OFlarge, filter_sdiff_eq_sigma principalF_fst (fun q => qcut < q)
    (fun q h => by omega), Finset.sum_sigma]
  rfl

theorem ORsmall_eq (k n j qcut : ℕ) :
    ORsmall k n j qcut =
      (∑ q ∈ (range k).filter (fun q => 1 ≤ q ∧ q ≤ qcut), sectionR k n (nodeRev k n j) q) /
        refj k n j := by
  rw [ORsmall, filter_sdiff_eq_sigma principalR_fst (fun q => 1 ≤ q ∧ q ≤ qcut)
    (fun q h => h.1), Finset.sum_sigma]
  rfl

theorem ORlarge_eq (k n j qcut : ℕ) :
    ORlarge k n j qcut =
      (∑ q ∈ (range k).filter (fun q => qcut < q), sectionR k n (nodeRev k n j) q) /
        refj k n j := by
  rw [ORlarge, filter_sdiff_eq_sigma principalR_fst (fun q => qcut < q)
    (fun q h => by omega), Finset.sum_sigma]
  rfl

/-! ## (4) The section-wise form -/

/-- **(4)** Every root of `v^l = -x` (`x > 0`) has modulus `x^(1/l)`. -/
theorem norm_of_mem_nthRoots {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) : ‖v‖ = x ^ ((1 : ℝ) / l) := by
  rw [mem_nthRootsFinset hl] at hv
  have h : ‖v‖ ^ l = x := by
    rw [← norm_pow, hv, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  rw [← h, one_div, Real.pow_rpow_inv_natCast (norm_nonneg v) hl.ne']

/-- The common modulus of a section: `ρ = x^(1/l)`. -/
def rho (x : ℝ) (l : ℕ) : ℝ := x ^ ((1 : ℝ) / l)

theorem rho_nonneg {x : ℝ} (hx : 0 ≤ x) (l : ℕ) : 0 ≤ rho x l := Real.rpow_nonneg hx _

theorem rho_pow {x : ℝ} (hx : 0 ≤ x) {l : ℕ} (hl : 0 < l) : rho x l ^ l = x := by
  rw [rho, one_div, Real.rpow_inv_natCast_pow hx hl.ne']

/-- **(4)** The mass of section `q` of (F) is `C(n,q)/(k-q) · ρ_q^q · Σ_v |1-v|^(-n)`. -/
theorem sectionF_eq {k n q : ℕ} (hq : q < k) {x : ℝ} (hx : 0 < x) :
    sectionF k n x q = (n.choose q : ℝ) / ((k - q : ℕ) : ℝ) * rho x (k - q) ^ q *
      ∑ v ∈ nthRootsFinset (k - q) (-(x : ℂ)), (‖1 - v‖ ^ n)⁻¹ := by
  rw [sectionF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [massF, norm_of_mem_nthRoots (by omega) hx hv, rho, div_eq_mul_inv _ (‖1 - v‖ ^ n)]

/-- **(4)** The mass of section `q` of (R) is `C(n,q)/(k-q) · ρ_q^(n-q) · Σ_v |1-v|^(-n)`. -/
theorem sectionR_eq {k n q : ℕ} (hq : q < k) {y : ℝ} (hy : 0 < y) :
    sectionR k n y q = (n.choose q : ℝ) / ((k - q : ℕ) : ℝ) * rho y (k - q) ^ (n - q) *
      ∑ v ∈ nthRootsFinset (k - q) (-(y : ℂ)), (‖1 - v‖ ^ n)⁻¹ := by
  rw [sectionR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [massR, norm_of_mem_nthRoots (by omega) hy hv, rho, div_eq_mul_inv _ (‖1 - v‖ ^ n)]

/-- **(4)** `|1 - ρ e^{iθ}|^2 = 1 - 2ρ cos θ + ρ^2`. -/
theorem normSq_one_sub (ρ θ : ℝ) :
    ‖1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, exp_mul_I_eq]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.one_im, Complex.mul_im, Complex.add_im]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ

/-- **(4)** For `ρ ≥ 0`, `|1 - ρ e^{iθ}|^2` is increasing in `θ` on `[0, π]`. -/
theorem normSq_one_sub_monotoneOn {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MonotoneOn (fun θ : ℝ => ‖1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2)
      (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  dsimp only
  rw [normSq_one_sub, normSq_one_sub]
  have := Real.antitoneOn_cos ha hb hab
  nlinarith

/-- For `ρ > 0` it is strictly increasing on `[0, π]`. -/
theorem normSq_one_sub_strictMonoOn {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (fun θ : ℝ => ‖1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2)
      (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  dsimp only
  rw [normSq_one_sub, normSq_one_sub]
  have := Real.strictAntiOn_cos ha hb hab
  nlinarith

/-- Every root `v` of `v^l = -x` (`x > 0`) has `cos(arg v) ≤ cos(π/l)`: its angle is an odd
multiple of `π/l`. -/
theorem cos_arg_le_of_mem {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) : Real.cos (Complex.arg v) ≤ Real.cos (Real.pi / l) := by
  have hρ : ‖v‖ ^ l = x := by
    have h := (mem_nthRootsFinset hl (-(x : ℂ))).mp hv
    rw [← norm_pow, h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hvθ : v = (‖v‖ : ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I v).symm
  set θ := Complex.arg v with hθdef
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hcos : Real.cos (l * θ) = -1 := by
    have h := (mem_nthRootsFinset hl (-(x : ℂ))).mp hv
    rw [hvθ, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, hρ] at h
    have h2 := congrArg Complex.re h
    have e : (l : ℂ) * ((θ : ℂ) * Complex.I) = (((l : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, exp_mul_I_eq] at h2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.neg_re, Complex.mul_im] at h2
    have : x * (Real.cos (l * θ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hc1 : Real.cos (l * θ - Real.pi) = 1 := by rw [Real.cos_sub_pi, hcos]; norm_num
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc1
  have hθ1 := Complex.neg_pi_lt_arg v
  have hθ2 := Complex.arg_le_pi v
  rw [← hθdef] at hθ1 hθ2
  rw [← Real.cos_abs θ]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_le.mpr ⟨by linarith, hθ2⟩)
  rw [div_le_iff₀ hl']
  rcases le_or_gt 0 m with hm0 | hm0
  · have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
    have hlθ : Real.pi ≤ l * θ := by nlinarith [Real.pi_pos]
    have hθ0 : 0 ≤ θ := by
      by_contra hneg
      push Not at hneg
      nlinarith [Real.pi_pos]
    rw [abs_of_nonneg hθ0]
    linarith
  · have hm1 : m ≤ -1 := by omega
    have hm1' : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    have hlθ : l * θ ≤ -Real.pi := by nlinarith [Real.pi_pos]
    have hθ0 : θ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      nlinarith [Real.pi_pos]
    rw [abs_of_nonpos hθ0]
    linarith

/-- The nearest point `ρ e^{iπ/l}` is itself a root. -/
theorem rho_exp_mem {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) :
    (rho x l : ℂ) * Complex.exp (((Real.pi / l : ℝ) : ℂ) * Complex.I) ∈
      nthRootsFinset l (-(x : ℂ)) := by
  rw [mem_nthRootsFinset hl, (pow_mul_exp_pi_div (rho x l) hl).1, rho_pow hx.le hl]

/-- The nearest root is not `1`. -/
theorem nearest_pos {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) :
    0 < ‖1 - (rho x l : ℂ) * Complex.exp (((Real.pi / l : ℝ) : ℂ) * Complex.I)‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (Reversal.ne_one_of_mem hl hx (rho_exp_mem hl hx)).symm)

/-- **Nearest root.** Every root `v` of `v^l = -x` is at least as far from `1` as the root
`ρ e^{iπ/l}` at the smallest angle. -/
theorem nearest_le {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) :
    ‖1 - (rho x l : ℂ) * Complex.exp (((Real.pi / l : ℝ) : ℂ) * Complex.I)‖ ≤ ‖1 - v‖ := by
  have hc := cos_arg_le_of_mem hl hx hv
  have hρv : ‖v‖ = rho x l := norm_of_mem_nthRoots hl hx hv
  have hρ0 := rho_nonneg hx.le l
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, normSq_one_sub]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
  rw [normSq_one_sub, hρv]
  nlinarith

/-- Per root: the term at `v` is at most the term at the smallest angle, for any exponent `e` of
`|v|` and any coefficient `C ≥ 0`. -/
theorem term_le_nearest {l : ℕ} (hl : 0 < l) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset l (-(x : ℂ))) {C : ℝ} (hC : 0 ≤ C) (e n : ℕ) :
    C * ‖v‖ ^ e / ‖1 - v‖ ^ n ≤
      C * rho x l ^ e /
        ‖1 - (rho x l : ℂ) * Complex.exp (((Real.pi / l : ℝ) : ℂ) * Complex.I)‖ ^ n := by
  rw [norm_of_mem_nthRoots hl hx hv]
  exact div_le_div_of_nonneg_left (mul_nonneg hC (pow_nonneg (rho_nonneg hx.le l) e))
    (pow_pos (nearest_pos hl hx) n) (pow_le_pow_left₀ (norm_nonneg _) (nearest_le hl hx hv) n)

/-- **(4)** Each term of section `q` of (F) is at most the term at the smallest angle `π/(k-q)`. -/
theorem massF_le_nearest {k n q : ℕ} (hq : q < k) {x : ℝ} (hx : 0 < x) {v : ℂ}
    (hv : v ∈ nthRootsFinset (k - q) (-(x : ℂ))) :
    massF k n ⟨q, v⟩ ≤ (n.choose q : ℝ) / ((k - q : ℕ) : ℝ) * rho x (k - q) ^ q /
      ‖1 - (rho x (k - q) : ℂ) *
        Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ n :=
  term_le_nearest (by omega) hx hv (by positivity) q n

/-- **(4)** The same for (R). -/
theorem massR_le_nearest {k n q : ℕ} (hq : q < k) {y : ℝ} (hy : 0 < y) {v : ℂ}
    (hv : v ∈ nthRootsFinset (k - q) (-(y : ℂ))) :
    massR k n ⟨q, v⟩ ≤ (n.choose q : ℝ) / ((k - q : ℕ) : ℝ) * rho y (k - q) ^ (n - q) /
      ‖1 - (rho y (k - q) : ℂ) *
        Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ n :=
  term_le_nearest (by omega) hy hv (by positivity) (n - q) n

/-- **A whole section charged at its nearest modulus**: the `l = k - q` terms of section
`q` of (F) have total mass at most `C(n,q) ρ^q / |1 - ρ e^{iπ/l}|^n`. -/
theorem sectionF_le {k n q : ℕ} (hq : q < k) {x : ℝ} (hx : 0 < x) :
    sectionF k n x q ≤ (n.choose q : ℝ) * rho x (k - q) ^ q /
      ‖1 - (rho x (k - q) : ℂ) *
        Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ n := by
  have hl : 1 ≤ k - q := by omega
  have hx0 : (-(x : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
  have h := Finset.sum_le_card_nsmul _ _ _ fun v hv => massF_le_nearest (n := n) hq hx hv
  rw [card_nthRootsFinset_of_ne_zero hl hx0, nsmul_eq_mul] at h
  rw [sectionF]
  refine h.trans (le_of_eq ?_)
  have hl' : ((k - q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - q ≠ 0)
  field_simp

/-- The same for a section of (R): at most `C(n,q) ρ^(n-q) / |1 - ρ e^{iπ/l}|^n`. -/
theorem sectionR_le {k n q : ℕ} (hq : q < k) {y : ℝ} (hy : 0 < y) :
    sectionR k n y q ≤ (n.choose q : ℝ) * rho y (k - q) ^ (n - q) /
      ‖1 - (rho y (k - q) : ℂ) *
        Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ n := by
  have hl : 1 ≤ k - q := by omega
  have hy0 : (-(y : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hy.ne')
  have h := Finset.sum_le_card_nsmul _ _ _ fun v hv => massR_le_nearest (n := n) hq hy hv
  rw [card_nthRootsFinset_of_ne_zero hl hy0, nsmul_eq_mul] at h
  rw [sectionR]
  refine h.trans (le_of_eq ?_)
  have hl' : ((k - q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - q ≠ 0)
  field_simp

/-- Relative to `ref_j`: at a node, section `q` of (F) has mass at most
`(k/2) C(n,q) ρ^q (Γ_k/Γ_l)^n · ref_j`, with `Γ_k = |1 - r_j e^{iπ/k}|`,
`Γ_l = |1 - ρ e^{iπ/l}|`. -/
theorem sectionF_div_refj_le {k n j q : ℕ} (hj : 1 ≤ j) (hjk : j * k + n < n * k)
    (hq : q < k) :
    sectionF k n (node k n j) q / refj k n j ≤
      k / 2 * (n.choose q : ℝ) * rho (node k n j) (k - q) ^ q *
        (‖(1 : ℂ) - (gridR k n j : ℂ) * Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)‖ /
          ‖1 - (rho (node k n j) (k - q) : ℂ) *
            Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖) ^ n := by
  have hk : 0 < k := (grid_pos_of hjk).1
  have hx : 0 < node k n j := pow_pos (gridR_pos hj hjk) k
  have hΓk : 0 < ‖(1 : ℂ) - (gridR k n j : ℂ) *
      Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)‖ := by
    rw [norm_one_sub_vPlus hj hjk, ← inv_div]
    exact inv_pos.mpr (grid_ratio_pos hj hjk)
  have hΓl := nearest_pos (by omega : 0 < k - q) hx
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_le_iff₀ (refj_pos hj hjk)]
  refine (sectionF_le hq hx).trans (le_of_eq ?_)
  rw [refj, div_pow]
  generalize ‖(1 : ℂ) - (gridR k n j : ℂ) *
      Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)‖ = A at hΓk ⊢
  generalize ‖1 - (rho (node k n j) (k - q) : ℂ) *
      Complex.exp (((Real.pi / (k - q : ℕ) : ℝ) : ℂ) * Complex.I)‖ = B at hΓl ⊢
  field_simp

/-! ## Non-vacuity: every main theorem at concrete numbers

At `(k, n, j) = (2, 5, 1)` (rank two, `D = 2`, `x_1 = tan²(π/5)`) the forward and reversed
certificates of `Assembly` (`cert_two_five`, `certR_two_five`, opposing mass
`(25 + 15√5)/64 < 1`) give `O_F < 1` and `O_R < 1` exactly, and every bridge is applied with all
hypotheses discharged. The owner examples show nodes that lie in the domains of `sparse` and `low`
(the mass bounds there are the chapters' analytic content and stay hypotheses). -/

section Examples

theorem OF_two_five : OF 2 5 1 < 1 := (OF_lt_one_iff le_rfl hjk_two_five).mpr cert_two_five

theorem OR_two_five : OR 2 5 1 < 1 :=
  (OR_lt_one_iff le_rfl hjk_two_five (degD 2 5) (ceilM 2 5)).mpr certR_two_five

theorem gridNode_two_five : Ownership.GridNode 2 5 1 :=
  ⟨le_rfl, by norm_num, le_rfl, hjD_two_five⟩

-- (1) `ref_j` against Assembly's pair at a rank-3 node, and the signed pair.
example : refj 3 7 1 = pairMass 3 7 1 := refj_eq_pairMass le_rfl (by norm_num)
example : (-1 : ℂ) ^ 1 * pairF 3 7 1 = (refj 3 7 1 : ℂ) := signed_pairF le_rfl (by norm_num)
example : (-1 : ℂ) ^ (4 + 3) * pairR 3 7 4 3 3 =
    (((nodeRev 3 7 3 ^ 3)⁻¹ * refj 3 7 3 : ℝ) : ℂ) :=
  signed_pairR (by norm_num) (by norm_num) 4 3

-- (1) both forms at `(2, 5, 1)`, and their equality there and at a rank-3 node.
example : OR 2 5 1 = OF 2 5 1 := OR_eq_OF (by norm_num) le_rfl hjk_two_five
example : OR 3 7 2 = OF 3 7 2 := OR_eq_OF (by norm_num) (by norm_num) (by norm_num)

-- (2) the bridge at `(2, 5, 1)`, from each form.
example : Ownership.SignG 2 5 1 :=
  signG_of_OF_lt_one le_rfl (by norm_num) le_rfl hjD_two_five OF_two_five
example : Ownership.SignG 2 5 1 :=
  signG_of_OR_lt_one le_rfl (by norm_num) le_rfl hjD_two_five OR_two_five
example : Ownership.SignG 2 5 1 := signG_of_mass gridNode_two_five (Or.inl OF_two_five)

-- (2) quantitative: `(-1)^1 Re rootSum(x_1) ≥ ref_1 (1 - O_F) > 0` at `(2, 5, 1)`.
example : 0 < (-1 : ℝ) ^ 1 * (FormulaFAll.rootSum 2 5 (node 2 5 1)).re :=
  lt_of_lt_of_le (mul_pos (refj_pos le_rfl hjk_two_five) (by linarith [OF_two_five]))
    (signed_rootSum_ge le_rfl le_rfl hjk_two_five)
example : ‖FormulaFAll.rootSum 2 5 (node 2 5 1) - pairF 2 5 1‖ ≤ OF 2 5 1 * refj 2 5 1 :=
  norm_rest_le le_rfl le_rfl hjk_two_five
example : ‖sideR 2 5 2 3 (nodeRev 2 5 1) - pairR 2 5 2 3 1‖ ≤
    (nodeRev 2 5 1 ^ 3)⁻¹ * (OR 2 5 1 * refj 2 5 1) :=
  norm_restR_le le_rfl le_rfl hjk_two_five 2 3

-- (5) the owner form on a set of nodes where the hypothesis is proved: `{(2, 5, 1)}`.
example : ∀ k n j, (k = 2 ∧ n = 5 ∧ j = 1) → Ownership.SignG k n j :=
  signG_of_mass_on (fun k n j h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact gridNode_two_five)
    (fun k n j h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr OR_two_five)

theorem ceil_1430_65 : ⌈((1430 : ℕ) : ℝ) / ((65 : ℕ) : ℝ)⌉₊ = 22 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- `(65, 1430, 5)` lies in the domain of `sparse` (`c = 22`, forward, `λ = 1430/135 ≈ 10.6`). -/
theorem sparse_dom_example : Ownership.Owner.sparse.dom 65 1430 5 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, le_rfl, by norm_num,
    Ownership.sparse_bound (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · unfold Ownership.degD; rw [ceil_1430_65]; norm_num
  · unfold Ownership.lam Ownership.uAct Ownership.ratio
    rw [if_pos (by norm_num)]
    norm_num

-- (5) `sparse`: the owner theorem gives `SignG` at `(65, 1430, 5)` from the mass hypothesis.
example (hM : ∀ k n j, Ownership.GridNode k n j → 65 ≤ k → 22 * k ≤ n →
      (n : ℝ) * Real.exp (-Ownership.ratio k n) ≤ 1 / 1000 → Ownership.lam k n j ≤ 12 →
      OF k n j < 1 ∨ OR k n j < 1) :
    Ownership.SignG 65 1430 5 :=
  sparse_signG_of_mass hM 65 1430 5 sparse_dom_example

example (hF : ∀ k n j, Ownership.Owner.sparse.dom k n j → Ownership.Forward k n j → OF k n j < 1)
    (hR : ∀ k n j, Ownership.Owner.sparse.dom k n j → ¬ Ownership.Forward k n j →
      OR k n j < 1) :
    Ownership.SignG 65 1430 5 :=
  owner_signG_of_mass_halves .sparse hF hR 65 1430 5 sparse_dom_example

theorem ceil_66_3 : ⌈((66 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌉₊ = 22 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem ceil_110_5 : ⌈((110 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)⌉₊ = 22 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- `(3, 66, 1)` lies in the domain of `low` and is a section node (`J_3 = 0`). -/
theorem low_dom_example : Ownership.Owner.low.dom 3 66 1 :=
  ⟨⟨by norm_num, by norm_num, le_rfl, by unfold Ownership.degD; rw [ceil_66_3]; norm_num⟩,
    le_rfl, by norm_num, by norm_num⟩

theorem not_lowCount_example : ¬ LowCount 3 66 1 := fun h => by
  have := h.2
  simp [Jk] at this

-- (5) `low`, mass part, at the section node `(3, 66, 1)`.
example (hM : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ LowCount k n j →
      OF k n j < 1 ∨ OR k n j < 1) :
    Ownership.SignG 3 66 1 :=
  low_sections_signG_of_mass hM 3 66 1 low_dom_example not_lowCount_example

-- (5) `low`, joined, at the counting node `(5, 110, 1)` (`J_5 = 1`, forward).
example (hM : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ LowCount k n j →
      OF k n j < 1 ∨ OR k n j < 1)
    (hC : ∀ k n j, Ownership.Owner.low.dom k n j → LowCount k n j → Ownership.SignG k n j) :
    Ownership.SignG 5 110 1 :=
  low_signG_of_mass hM hC 5 110 1
    ⟨⟨by norm_num, by norm_num, le_rfl, by unfold Ownership.degD; rw [ceil_110_5]; norm_num⟩,
      by norm_num, by norm_num, by norm_num⟩

example : LowCount 5 110 1 := ⟨by norm_num, by simp [Jk]⟩

-- (3) the split at `(2, 5, 1)` with the cut `qcut = 1`, the pieces bounded by themselves.
example : OF 2 5 1 = OF0 2 5 1 + OFsmall 2 5 1 1 + OFlarge 2 5 1 1 := OF_split 2 5 1 1
example : Ownership.SignG 2 5 1 :=
  signG_of_split_F gridNode_two_five 1 le_rfl le_rfl le_rfl
    (by rw [← OF_split]; exact OF_two_five)
example : Ownership.SignG 2 5 1 :=
  signG_of_split_R gridNode_two_five 0 le_rfl le_rfl le_rfl
    (by rw [← OR_split]; exact OR_two_five)

-- (4) a section: `v = -2` solves `v^3 = -8`; `ρ = 8^(1/3)`; the nearest root bound.
theorem rho_eight_three : rho 8 3 = 2 := by
  rw [rho, show (8 : ℝ) = 2 ^ 3 by norm_num, one_div,
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]

theorem neg_two_mem : (-2 : ℂ) ∈ nthRootsFinset 3 (-((8 : ℝ) : ℂ)) := by
  rw [mem_nthRootsFinset (by norm_num)]; push_cast; norm_num

example : ‖(-2 : ℂ)‖ = (8 : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) :=
  norm_of_mem_nthRoots (by norm_num) (by norm_num) neg_two_mem

example : ‖1 - (rho 8 3 : ℂ) * Complex.exp (((Real.pi / (3 : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
    ‖1 - (-2 : ℂ)‖ :=
  nearest_le (by norm_num) (by norm_num) neg_two_mem

example : ‖1 - ((2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 3 := by
  rw [normSq_one_sub, Real.cos_pi_div_three]; norm_num

example : ‖1 - ((1 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
    ‖1 - ((1 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
  normSq_one_sub_monotoneOn (by norm_num)
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    (by linarith [Real.pi_pos])

example : sectionF 3 7 (node 3 7 1) 1 ≤ (Nat.choose 7 1 : ℝ) * rho (node 3 7 1) (3 - 1) ^ 1 /
    ‖1 - (rho (node 3 7 1) (3 - 1) : ℂ) *
      Complex.exp (((Real.pi / (3 - 1 : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ 7 :=
  sectionF_le (by norm_num) (node_pos (by norm_num) le_rfl (by
    rw [degD, Reversal.ceil_seven_thirds]; norm_num))

example := sectionF_div_refj_le (k := 3) (n := 7) (j := 1) (q := 1) le_rfl (by norm_num)
  (by norm_num)

end Examples

end

end Hypersimplex.MassBridge

#print axioms Hypersimplex.MassBridge.norm_termF
#print axioms Hypersimplex.MassBridge.norm_termR
#print axioms Hypersimplex.MassBridge.norm_one_sub_vPlus
#print axioms Hypersimplex.MassBridge.refj_eq_pairMass
#print axioms Hypersimplex.MassBridge.refj_pos
#print axioms Hypersimplex.MassBridge.norm_pairF_eq_refj
#print axioms Hypersimplex.MassBridge.signed_pairF
#print axioms Hypersimplex.MassBridge.pairMassR_eq
#print axioms Hypersimplex.MassBridge.signed_pairR
#print axioms Hypersimplex.MassBridge.norm_pairR_eq
#print axioms Hypersimplex.MassBridge.sum_norm_termF
#print axioms Hypersimplex.MassBridge.sum_norm_termR
#print axioms Hypersimplex.MassBridge.OF_lt_one_iff
#print axioms Hypersimplex.MassBridge.OR_lt_one_iff
#print axioms Hypersimplex.MassBridge.OF_eq_ratio
#print axioms Hypersimplex.MassBridge.OR_eq_ratio
#print axioms Hypersimplex.MassBridge.norm_rest_le
#print axioms Hypersimplex.MassBridge.norm_restR_le
#print axioms Hypersimplex.MassBridge.signed_rootSum_ge
#print axioms Hypersimplex.MassBridge.signG_iff_rootSum
#print axioms Hypersimplex.MassBridge.signG_of_OF_lt_one
#print axioms Hypersimplex.MassBridge.signG_of_OR_lt_one
#print axioms Hypersimplex.MassBridge.massF_one_div
#print axioms Hypersimplex.MassBridge.one_div_vPlus
#print axioms Hypersimplex.MassBridge.one_div_vMinus
#print axioms Hypersimplex.MassBridge.one_div_wMinus
#print axioms Hypersimplex.MassBridge.one_div_wPlus
#print axioms Hypersimplex.MassBridge.recip_recip
#print axioms Hypersimplex.MassBridge.recip_mem_idxF
#print axioms Hypersimplex.MassBridge.recip_mem_principalF_iff
#print axioms Hypersimplex.MassBridge.OR_eq_OF
#print axioms Hypersimplex.MassBridge.signG_of_mass
#print axioms Hypersimplex.MassBridge.gridNode_of_dom
#print axioms Hypersimplex.MassBridge.signG_of_mass_on
#print axioms Hypersimplex.MassBridge.owner_signG_of_mass
#print axioms Hypersimplex.MassBridge.owner_signG_of_mass_halves
#print axioms Hypersimplex.MassBridge.sparse_signG_of_mass
#print axioms Hypersimplex.MassBridge.low_sections_signG_of_mass
#print axioms Hypersimplex.MassBridge.low_signG_of_mass
#print axioms Hypersimplex.MassBridge.sum_split3
#print axioms Hypersimplex.MassBridge.OF_split
#print axioms Hypersimplex.MassBridge.OR_split
#print axioms Hypersimplex.MassBridge.signG_of_split_F
#print axioms Hypersimplex.MassBridge.signG_of_split_R
#print axioms Hypersimplex.MassBridge.filter_sdiff_eq_sigma
#print axioms Hypersimplex.MassBridge.principalF_fst
#print axioms Hypersimplex.MassBridge.principalR_fst
#print axioms Hypersimplex.MassBridge.OFsmall_eq
#print axioms Hypersimplex.MassBridge.OFlarge_eq
#print axioms Hypersimplex.MassBridge.ORsmall_eq
#print axioms Hypersimplex.MassBridge.ORlarge_eq
#print axioms Hypersimplex.MassBridge.norm_of_mem_nthRoots
#print axioms Hypersimplex.MassBridge.rho_nonneg
#print axioms Hypersimplex.MassBridge.rho_pow
#print axioms Hypersimplex.MassBridge.sectionF_eq
#print axioms Hypersimplex.MassBridge.sectionR_eq
#print axioms Hypersimplex.MassBridge.normSq_one_sub
#print axioms Hypersimplex.MassBridge.normSq_one_sub_monotoneOn
#print axioms Hypersimplex.MassBridge.normSq_one_sub_strictMonoOn
#print axioms Hypersimplex.MassBridge.cos_arg_le_of_mem
#print axioms Hypersimplex.MassBridge.rho_exp_mem
#print axioms Hypersimplex.MassBridge.nearest_pos
#print axioms Hypersimplex.MassBridge.nearest_le
#print axioms Hypersimplex.MassBridge.term_le_nearest
#print axioms Hypersimplex.MassBridge.massF_le_nearest
#print axioms Hypersimplex.MassBridge.massR_le_nearest
#print axioms Hypersimplex.MassBridge.sectionF_le
#print axioms Hypersimplex.MassBridge.sectionR_le
#print axioms Hypersimplex.MassBridge.sectionF_div_refj_le
#print axioms Hypersimplex.MassBridge.OF_two_five
#print axioms Hypersimplex.MassBridge.OR_two_five
#print axioms Hypersimplex.MassBridge.gridNode_two_five
#print axioms Hypersimplex.MassBridge.ceil_1430_65
#print axioms Hypersimplex.MassBridge.sparse_dom_example
#print axioms Hypersimplex.MassBridge.ceil_66_3
#print axioms Hypersimplex.MassBridge.ceil_110_5
#print axioms Hypersimplex.MassBridge.low_dom_example
#print axioms Hypersimplex.MassBridge.not_lowCount_example
#print axioms Hypersimplex.MassBridge.rho_eight_three
#print axioms Hypersimplex.MassBridge.neg_two_mem
