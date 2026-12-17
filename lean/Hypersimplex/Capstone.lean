import Hypersimplex.Ownership
import Hypersimplex.MIdentity
import Hypersimplex.ToddBridge
import Hypersimplex.CountBridge
import Hypersimplex.MassBridge
import Hypersimplex.SignedBridge

/-!
# The capstone: the facts each chapter supplies, composed into the theorem

`Ownership.join` takes, for each of the 21 owners of the signs (chapter 10 of
`PROOF-6.md`, lines 1761 to 1802), the statement "the sign condition
(G) holds at every node of the owner's domain". Each chapter of the proof does not prove (G)
directly: it proves that some other quantity is positive or small at each node of its domain. The
bridge files turn each such quantity into (G). This file states, in one structure `Supplied`, the
fact each chapter supplies, in exactly the form its bridge takes, and proves that `Supplied`
implies the conclusion of the proof (`capstone`): every hypersimplex has a real-rooted
h*-polynomial, every complex root of it is real, and for `2 ≤ k`, `2k ≤ n`, `(k,n) ≠ (2,4)` it
has `D = n - ⌈n/k⌉` distinct negative simple roots.

## The owners, the facts supplied, and the bridges

Notation: a node is `(k, n, j)` with `2 ≤ k`, `2k ≤ n`, `1 ≤ j < D` (`Ownership.GridNode`);
`x_j = r_j^k` with `r_j = gridR k n j`; `O_F`, `O_R` are the two opposing masses of
`MassBridge` (all roots other than the principal pair, relative to the pair); `LowCount` is
"forward and `j ≤ J_k`" with `J_k = 0` for `k ≤ 4`, `1` for `5 ≤ k ≤ 9`, `2` for `k ≥ 10`
(`MassBridge.Jk`, PROOF-6 lines 1468 to 1472).

| owner | chapter of PROOF-6 | fact supplied at every node of the domain (field) | bridge |
|---|---|---|---|
| `low`, section nodes (`¬ LowCount`) | 8, lines 1514-1575 (bounds of ch. 3) | `O_F < 1 ∨ O_R < 1` (`lowSections`) | `MassBridge.low_signG_of_mass` |
| `low`, counting nodes (`LowCount`) | 8, lines 1475-1513 | `Σ_{i+j odd} E(i) x_j^i < E(j) x_j^j` (`lowCounting`) | `CountBridge.signG_forward`, inside `MassBridge.low_signG_of_mass`; `r_j < 1` is proved here (`lowCount_gridR_lt_one`) |
| `machineLow` (ranks 3-64, `n < 22k`) | 10, lines 1803-1813 (machine rows) | `Ownership.SignG` itself (`machineLow`) | none |
| `machineMid` (ranks 65-128, `n < 22k`) | 10, lines 1803-1821 (machine rows and the prospective pairs) | `Ownership.SignG` itself (`machineMid`) | none |
| `count65` | 2, lines 187-695 | `CountBridge.CountIneq` (`count65`) | `CountBridge.owner_count65` |
| `sparse` | 4, lines 751-826 (bounds of ch. 3) | `O_F < 1 ∨ O_R < 1` (`sparse`) | `MassBridge.owner_signG_of_mass` |
| `count129` | 2, lines 187-695 | `CountBridge.CountIneq` (`count129`) | `CountBridge.owner_count129` |
| `prismLow` `[2,4]` | 7, lines 1177-1450, table line 1792 | `ContourFact`: some `σ` in the pole gap with `M > 0` at `a = aGrid k n j` (`prismLow`) | `MIdentity.owner_signG_of_M_pos` |
| `prismMid` `[4,5.5]` | 7, table line 1793 | `ContourFact` (`prismMid`) | `MIdentity.owner_signG_of_M_pos` |
| `prismSix` `[5.5,6]` | 7, table line 1794 | `ContourFact` (`prismSix`) | `MIdentity.owner_signG_of_M_pos` |
| `prismSixHalf` `[6,6.5]` | 7, table line 1795 | `ContourFact` (`prismSixHalf`) | `MIdentity.owner_signG_of_M_pos` |
| `prismSeven` `[6.5,7]` | 7, table line 1796 | `ContourFact` (`prismSeven`) | `MIdentity.owner_signG_of_M_pos` |
| `prismSevenHalf` `[7,7.5]` | 7, table line 1797 | `ContourFact` (`prismSevenHalf`) | `MIdentity.owner_signG_of_M_pos` |
| `prismEight` `[7.5,8]` | 7, table line 1798 | `ContourFact` (`prismEight`) | `MIdentity.owner_signG_of_M_pos` |
| `prismNine` `[8,9]` | 7, table line 1799 | `ContourFact` (`prismNine`) | `MIdentity.owner_signG_of_M_pos` |
| `prismTen` `[9,10]` | 7, table line 1800 | `ContourFact` (`prismTen`) | `MIdentity.owner_signG_of_M_pos` |
| `prismForward` `[6,7]`, forward | 7, table line 1801 | `ContourFact` (`prismForward`) | `MIdentity.owner_signG_of_M_pos` |
| `zoneSix` `[6,7]`, reversed, `k ≤ 215` | 5, lines 827-983 | `ZoneFact`: some `p_0 ≠ 1` with `M_s > 0`, forward or reversed normalization (`zoneSix`) | `SignedBridge.signG_of_Ms_pos` |
| `zoneSeven` `[7,8]`, `k ≤ 500` | 5, lines 827-983 | `ZoneFact` (`zoneSeven`) | `SignedBridge.signG_of_Ms_pos` |
| `zoneNine` `[8,10]`, `k ≤ 2800` | 5, lines 827-983 | `ZoneFact` (`zoneNine`) | `SignedBridge.signG_of_Ms_pos` |
| `zoneHigh` `[10,22]`, `k ≤ 19800` | 5, lines 827-983 | `ZoneFact` (`zoneHigh`) | `SignedBridge.signG_of_Ms_pos` |
| `density` (`c ≥ 8`, `n ≥ 900c²`, `|t| ≤ 4`) | 6, lines 984-1176 | `ContourFact` (`density`) | `MIdentity.owner_signG_of_M_pos` |

The structure is `SuppliedWith C`, with the form `C` of the contour fact (prisms, forward prism,
density) as a parameter: `Supplied = SuppliedWith ContourFact` (the `M` of `MIdentity`, written
with `PolePoly.Tpoly`), and `SuppliedTaylor = SuppliedWith TaylorFact` (the expression of PROOF-6
lines 174 to 175 written with any `T` equal to the Taylor polynomial of `exp(nJ)` through degree
`n - 2`). The two are equivalent (`supplied_iff_taylor`).

## What is proved

* (1) `ContourFact`, `ZoneFact`, `TaylorFact`, `SuppliedWith`, `Supplied`, `SuppliedTaylor`.
* (2) `owners_of_supplied`: `Supplied → Ownership.Owners Ownership.SignG`, owner by owner with
  the bridges above. `capstone`: `Supplied →` the conclusion of `Ownership.join` /
  `Main.main_theorem`. `capstone_signG`: `Supplied →` (G) at every node of every pair
  `3 ≤ k`, `2k ≤ n`.
* (3) `contourFact_iff_taylorFact`, `supplied_iff_taylor`, `capstone_taylor`.
* The forward counting nodes of `low` have `r_j < 1` (`lowCount_forward`,
  `lowCount_gridR_lt_one`): there `j ≤ 2`, `k ≥ 3` and `n ≥ 22k`, so `2jk + n < nk`. So the
  counting fact of `low` is stated without a hypothesis `r_j < 1`.
* (5) Non-vacuity, in the section at the end: `supplied_iff_owners` shows that `Supplied` is
  exactly `Ownership.Owners SignG` together with the five counting and mass fields. For the 2
  machine, 4 zone and 11 contour owners the fact supplied is equivalent to (G) on the domain
  (`contourFact_iff_signG`, `zoneFact_iff_signG`), so these 17 fields can fail only where (G)
  fails. Instances: one owner (`machineLow`) has its fact proved at in-domain nodes, `(3,6,j)`,
  from `Main.condG_three_six`. The other fields have their fact proved only at nodes outside the
  owner's domain, as listed there.

Hypotheses added: none beyond the facts in the table. The counting fact of `low` needs `r_j < 1`
for `CountBridge.signG_forward`; it is proved here, not assumed.
-/

open Finset
open scoped Nat

namespace Hypersimplex.Capstone

/-! ## (1) The facts supplied -/

/-- **The contour fact** at a node (the ten prisms and density, chapters 6 and 7): some `σ` in the
pole gap `-n/(n-k) < σ < n/k` gives `M > 0` at `a = aGrid k n j = -k log r_j`, with `M` the
normalized contour quantity of PROOF-6 lines 174-175 (`MIdentity.M`). This is the hypothesis of
`MIdentity.owner_signG_of_M_pos`. -/
def ContourFact (k n j : ℕ) : Prop :=
  ∃ σ : ℝ, MIdentity.Gap k n σ ∧ 0 < MIdentity.M k n (PoleSum.aGrid k n j) σ j

/-- **The contour fact with the Taylor polynomial**: for ANY function `T` equal to the Taylor
polynomial of `exp(n J)` through degree `n - 2`, some `σ` in the pole gap makes the expression of
PROOF-6 lines 174-175, written with that `T`, positive at `a = aGrid k n j`. The expression is
character for character the left side of `ToddBridge.taylor_M_pos_iff_signG`. -/
def TaylorFact (k n j : ℕ) : Prop :=
  ∀ T : ℂ → ℂ, (∀ w, T w = ∑ p ∈ range (n - 1),
      iteratedDeriv p (fun v : ℂ => Complex.exp (n * PoleSum.Jfun k n v)) 0 / (p ! : ℂ) * w ^ p) →
    ∃ σ : ℝ, MIdentity.Gap k n σ ∧
      0 < (-1 : ℝ) ^ (j + 1) * (Real.sqrt (MIdentity.Asum k n σ) / 2) *
        (∑' h : ℕ, ((MIdentity.R0 (PoleSum.aGrid k n j) : ℂ) /
            PoleSum.zpole (PoleSum.aGrid k n j) h) ^ n *
          ∫ y : ℝ, ContourIdentity.kernel n k ((σ : ℂ) + y * Complex.I) /
              ContourIdentity.kernel n k (σ : ℂ) *
            T (PoleSum.zpole (PoleSum.aGrid k n j) h * ((σ : ℂ) + y * Complex.I) / n) *
            ((MIdentity.EJ k n (PoleSum.aGrid k n j * σ / n) : ℂ))⁻¹).re

/-- **The zone fact** at a node (the four signed zones, chapter 5): some `p_0 ≠ 1` makes the
normalized signed sum `M_s` (`SignedBridge.Ms`) positive, either in the forward normalization
(formula (F) at `x_j = e^{-k w_j}`, `w_j = -log r_j`) or in the reversed one (formula (R) at
`r_j^{-k}`, `w_j = log r_j`). This is the hypothesis of `SignedBridge.signG_of_Ms_pos`. -/
def ZoneFact (k n j : ℕ) : Prop :=
  ∃ p0 : ℂ, p0 ≠ 1 ∧
    (0 < SignedBridge.Ms (SignedBridge.T0 k n (SignedBridge.wNode k n j) 0)
        (FormulaFAll.rootSum k n (Real.exp (-(k * SignedBridge.wNode k n j)))) p0 n ∨
      0 < SignedBridge.Ms (SignedBridge.T0R k n (SignedBridge.wRev k n j) 0)
        (Reversal.sumR k n (Real.exp (-(k * SignedBridge.wRev k n j)))) p0 n)

/-- **The facts the chapters supply**, one field per owner of `Ownership.Owner` (the owner `low`
has two fields, one for its section nodes and one for its counting nodes). Each field holds at
every node of the owner's domain `Ownership.Owner.dom`. The contour fact `C` of the ten prisms
and density is a parameter; see `Supplied` and `SuppliedTaylor`. -/
structure SuppliedWith (C : ℕ → ℕ → ℕ → Prop) : Prop where
  /-- `low` (chapter 8), section nodes: the opposing mass is below 1, in (F) or in (R). -/
  lowSections : ∀ k n j, Ownership.Owner.low.dom k n j → ¬ MassBridge.LowCount k n j →
    MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1
  /-- `low` (chapter 8), counting nodes (forward, `j ≤ J_k`): the forward opposite-parity
  inequality at `x_j = r_j^k`. -/
  lowCounting : ∀ k n j, Ownership.Owner.low.dom k n j → MassBridge.LowCount k n j →
    CountBridge.oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
      (E k n j : ℝ) * (gridR k n j ^ k) ^ j
  /-- `machineLow` (chapter 10): the sign condition itself, from the engine's certified rows. -/
  machineLow : ∀ k n j, Ownership.Owner.machineLow.dom k n j → Ownership.SignG k n j
  /-- `machineMid` (chapter 10): the sign condition itself, from the engine's certified rows. -/
  machineMid : ∀ k n j, Ownership.Owner.machineMid.dom k n j → Ownership.SignG k n j
  /-- `count65` (chapter 2): the counting inequality in the node's orientation. -/
  count65 : ∀ k n j, Ownership.Owner.count65.dom k n j → CountBridge.CountIneq k n j
  /-- `sparse` (chapter 4): the opposing mass is below 1, in (F) or in (R). -/
  sparse : ∀ k n j, Ownership.Owner.sparse.dom k n j →
    MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1
  /-- `count129` (chapter 2): the counting inequality in the node's orientation. -/
  count129 : ∀ k n j, Ownership.Owner.count129.dom k n j → CountBridge.CountIneq k n j
  /-- `prismLow` (chapter 7, `[2,4]`). -/
  prismLow : ∀ k n j, Ownership.Owner.prismLow.dom k n j → C k n j
  /-- `prismMid` (chapter 7, `[4,5.5]`). -/
  prismMid : ∀ k n j, Ownership.Owner.prismMid.dom k n j → C k n j
  /-- `prismSix` (chapter 7, `[5.5,6]`). -/
  prismSix : ∀ k n j, Ownership.Owner.prismSix.dom k n j → C k n j
  /-- `prismSixHalf` (chapter 7, `[6,6.5]`). -/
  prismSixHalf : ∀ k n j, Ownership.Owner.prismSixHalf.dom k n j → C k n j
  /-- `prismSeven` (chapter 7, `[6.5,7]`). -/
  prismSeven : ∀ k n j, Ownership.Owner.prismSeven.dom k n j → C k n j
  /-- `prismSevenHalf` (chapter 7, `[7,7.5]`). -/
  prismSevenHalf : ∀ k n j, Ownership.Owner.prismSevenHalf.dom k n j → C k n j
  /-- `prismEight` (chapter 7, `[7.5,8]`). -/
  prismEight : ∀ k n j, Ownership.Owner.prismEight.dom k n j → C k n j
  /-- `prismNine` (chapter 7, `[8,9]`). -/
  prismNine : ∀ k n j, Ownership.Owner.prismNine.dom k n j → C k n j
  /-- `prismTen` (chapter 7, `[9,10]`). -/
  prismTen : ∀ k n j, Ownership.Owner.prismTen.dom k n j → C k n j
  /-- `prismForward` (chapter 7, `[6,7]`, forward half). -/
  prismForward : ∀ k n j, Ownership.Owner.prismForward.dom k n j → C k n j
  /-- `zoneSix` (chapter 5, `[6,7]`, reversed half, ranks 129 to 215). -/
  zoneSix : ∀ k n j, Ownership.Owner.zoneSix.dom k n j → ZoneFact k n j
  /-- `zoneSeven` (chapter 5, `[7,8]`, ranks 129 to 500). -/
  zoneSeven : ∀ k n j, Ownership.Owner.zoneSeven.dom k n j → ZoneFact k n j
  /-- `zoneNine` (chapter 5, `[8,10]`, ranks 129 to 2800). -/
  zoneNine : ∀ k n j, Ownership.Owner.zoneNine.dom k n j → ZoneFact k n j
  /-- `zoneHigh` (chapter 5, `[10,22]`, ranks 129 to 19800). -/
  zoneHigh : ∀ k n j, Ownership.Owner.zoneHigh.dom k n j → ZoneFact k n j
  /-- `density` (chapter 6). -/
  density : ∀ k n j, Ownership.Owner.density.dom k n j → C k n j

/-- **(1) `Supplied`**: the facts of the table, with the contour fact in the form
`MIdentity.owner_signG_of_M_pos` takes (`ContourFact`). -/
abbrev Supplied : Prop := SuppliedWith ContourFact

/-- **(3) `SuppliedTaylor`**: the same, with the contour fact stated with the Taylor polynomial of
`exp(n J)` (`TaylorFact`). -/
abbrev SuppliedTaylor : Prop := SuppliedWith TaylorFact

/-- Changing the contour fact: a pointwise implication `C → C'` maps `SuppliedWith C` to
`SuppliedWith C'`. -/
theorem SuppliedWith.map {C C' : ℕ → ℕ → ℕ → Prop} (h : ∀ k n j, C k n j → C' k n j)
    (S : SuppliedWith C) : SuppliedWith C' where
  lowSections := S.lowSections
  lowCounting := S.lowCounting
  machineLow := S.machineLow
  machineMid := S.machineMid
  count65 := S.count65
  sparse := S.sparse
  count129 := S.count129
  prismLow k n j hD := h k n j (S.prismLow k n j hD)
  prismMid k n j hD := h k n j (S.prismMid k n j hD)
  prismSix k n j hD := h k n j (S.prismSix k n j hD)
  prismSixHalf k n j hD := h k n j (S.prismSixHalf k n j hD)
  prismSeven k n j hD := h k n j (S.prismSeven k n j hD)
  prismSevenHalf k n j hD := h k n j (S.prismSevenHalf k n j hD)
  prismEight k n j hD := h k n j (S.prismEight k n j hD)
  prismNine k n j hD := h k n j (S.prismNine k n j hD)
  prismTen k n j hD := h k n j (S.prismTen k n j hD)
  prismForward k n j hD := h k n j (S.prismForward k n j hD)
  zoneSix := S.zoneSix
  zoneSeven := S.zoneSeven
  zoneNine := S.zoneNine
  zoneHigh := S.zoneHigh
  density k n j hD := h k n j (S.density k n j hD)

/-! ## The counting nodes of `low` are forward with `r_j < 1` -/

/-- At a counting node of `low` (`3 ≤ k ≤ 64`, `n ≥ 22k`, forward, `j ≤ J_k ≤ 2`) the forward
test is strict: `2jk + n < nk`, because `2jk ≤ 4k < 44k ≤ n(k-1)`. -/
theorem lowCount_forward {k n j : ℕ} (hD : Ownership.Owner.low.dom k n j)
    (hL : MassBridge.LowCount k n j) : 2 * j * k + n < n * k := by
  obtain ⟨-, hk3, -, h22⟩ := hD
  obtain ⟨-, hJ⟩ := hL
  have hJk : MassBridge.Jk k ≤ 2 := by
    unfold MassBridge.Jk; split_ifs <;> omega
  have hj2 : j ≤ 2 := le_trans hJ hJk
  have h1 : 2 * j * k ≤ 4 * k := Nat.mul_le_mul_right k (by omega)
  have h2 : 3 * n ≤ n * k := by
    rw [mul_comm 3 n]; exact Nat.mul_le_mul_left n hk3
  omega

/-- At a counting node of `low`, `r_j < 1`; this is what `CountBridge.signG_forward` needs. -/
theorem lowCount_gridR_lt_one {k n j : ℕ} (hD : Ownership.Owner.low.dom k n j)
    (hL : MassBridge.LowCount k n j) : gridR k n j < 1 := by
  have hF := lowCount_forward hD hL
  obtain ⟨⟨hk, -, hj, hjD⟩, -⟩ := hD
  exact (CountBridge.gridR_lt_one_iff (by omega) hj hjD).mpr hF

/-- The counting nodes of `low`: the forward counting inequality gives `SignG`
(`CountBridge.signG_forward`, with `r_j < 1` from `lowCount_gridR_lt_one`). -/
theorem low_counting_signG {k n j : ℕ} (hD : Ownership.Owner.low.dom k n j)
    (hL : MassBridge.LowCount k n j)
    (h : CountBridge.oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
      (E k n j : ℝ) * (gridR k n j ^ k) ^ j) :
    Ownership.SignG k n j := by
  have hr := lowCount_gridR_lt_one hD hL
  obtain ⟨⟨hk, hkn, hj, hjD⟩, -⟩ := hD
  exact CountBridge.signG_forward (by omega) (by omega) hj hjD hr h

/-- The zone owners: `ZoneFact` on the domain gives `SignG` there (`SignedBridge.signG_of_Ms_pos`;
every domain is a set of grid nodes, `MIdentity.Owner.dom_gridNode`). -/
theorem zone_signG (o : Ownership.Owner) (h : ∀ k n j, o.dom k n j → ZoneFact k n j) :
    ∀ k n j, o.dom k n j → Ownership.SignG k n j :=
  SignedBridge.signG_of_Ms_pos (fun _ _ _ hD => MIdentity.Owner.dom_gridNode hD) h

/-! ## (2) The capstone theorem -/

/-- **(2) Every owner's entry of `Ownership.Owners SignG`, from the facts supplied.** Owner by
owner, with the bridge of the table. -/
theorem owners_of_supplied (S : Supplied) : Ownership.Owners Ownership.SignG := by
  have hlow : ∀ k n j, Ownership.Owner.low.dom k n j → MassBridge.LowCount k n j →
      Ownership.SignG k n j :=
    fun k n j hD hL => low_counting_signG hD hL (S.lowCounting k n j hD hL)
  intro o
  match o with
  | .low => exact MassBridge.low_signG_of_mass S.lowSections hlow
  | .machineLow => exact S.machineLow
  | .machineMid => exact S.machineMid
  | .count65 => exact CountBridge.owner_count65 S.count65
  | .sparse => exact MassBridge.owner_signG_of_mass .sparse S.sparse
  | .count129 => exact CountBridge.owner_count129 S.count129
  | .prismLow => exact MIdentity.owner_signG_of_M_pos .prismLow S.prismLow
  | .prismMid => exact MIdentity.owner_signG_of_M_pos .prismMid S.prismMid
  | .prismSix => exact MIdentity.owner_signG_of_M_pos .prismSix S.prismSix
  | .prismSixHalf => exact MIdentity.owner_signG_of_M_pos .prismSixHalf S.prismSixHalf
  | .prismSeven => exact MIdentity.owner_signG_of_M_pos .prismSeven S.prismSeven
  | .prismSevenHalf => exact MIdentity.owner_signG_of_M_pos .prismSevenHalf S.prismSevenHalf
  | .prismEight => exact MIdentity.owner_signG_of_M_pos .prismEight S.prismEight
  | .prismNine => exact MIdentity.owner_signG_of_M_pos .prismNine S.prismNine
  | .prismTen => exact MIdentity.owner_signG_of_M_pos .prismTen S.prismTen
  | .prismForward => exact MIdentity.owner_signG_of_M_pos .prismForward S.prismForward
  | .zoneSix => exact zone_signG .zoneSix S.zoneSix
  | .zoneSeven => exact zone_signG .zoneSeven S.zoneSeven
  | .zoneNine => exact zone_signG .zoneNine S.zoneNine
  | .zoneHigh => exact zone_signG .zoneHigh S.zoneHigh
  | .density => exact MIdentity.owner_signG_of_M_pos .density S.density

/-- **(2) THE CAPSTONE THEOREM.** If every chapter supplies its fact on its owner's domain
(`Supplied`), then: for every `0 ≤ k ≤ n` the h*-polynomial of the hypersimplex `Δ(k,n)` is
real-rooted (it splits over `ℝ`), and every complex root of it is real; and for `2 ≤ k`,
`2k ≤ n`, `(k,n) ≠ (2,4)` it has degree `D = n - ⌈n/k⌉` and exactly `D` distinct, negative,
simple roots. Proof: `owners_of_supplied`, then `Ownership.join`. -/
theorem capstone (S : Supplied) :
    (∀ k n : ℕ, k ≤ n → Reductions.realRooted (Reductions.hStar k n)) ∧
    (∀ k n : ℕ, k ≤ n → ∀ w : ℂ, ((Reductions.hStar k n).map (Int.castRingHom ℂ)).IsRoot w →
      ∃ r : ℝ, ((Reductions.hStar k n).map (Int.castRingHom ℝ)).IsRoot r ∧ w = r) ∧
    (∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      Main.SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
        (n - ⌈(n : ℝ) / k⌉₊)) :=
  Ownership.join (owners_of_supplied S)

/-- **(2)**, the sign condition: `Supplied` gives (G) at every node `1 ≤ j < D` of every pair
`3 ≤ k`, `2k ≤ n` (`Ownership.partition`), which is the hypothesis of `Main.main_theorem`. -/
theorem capstone_signG (S : Supplied) :
    ∀ k n : ℕ, 3 ≤ k → 2 * k ≤ n → ∀ j : ℕ, 1 ≤ j → j < n - ⌈(n : ℝ) / k⌉₊ →
      0 < (-1 : ℝ) ^ j * ((Reductions.hStar k n).map (Int.castRingHom ℝ)).eval
        (-(gridR k n j ^ k)) :=
  Ownership.partition (owners_of_supplied S)

/-! ## (3) The same with the Taylor polynomial of `exp(n J)` -/

/-- The contour fact and its Taylor form are the same statement at every node:
`ToddBridge.M_eq_taylor` says `M` is the expression of lines 174-175 written with any `T` equal
to the Taylor polynomial. -/
theorem contourFact_iff_taylorFact (k n j : ℕ) : ContourFact k n j ↔ TaylorFact k n j := by
  constructor
  · rintro ⟨σ, hσ, hpos⟩ T hT
    refine ⟨σ, hσ, ?_⟩
    rw [← ToddBridge.M_eq_taylor k n _ σ j T hT]
    exact hpos
  · intro h
    obtain ⟨σ, hσ, hpos⟩ := h _ (fun _ => rfl)
    refine ⟨σ, hσ, ?_⟩
    rw [ToddBridge.M_eq_taylor k n _ σ j _ (fun _ => rfl)]
    exact hpos

/-- **(3)** `Supplied` and `SuppliedTaylor` are equivalent. -/
theorem supplied_iff_taylor : Supplied ↔ SuppliedTaylor :=
  ⟨SuppliedWith.map fun k n j => (contourFact_iff_taylorFact k n j).mp,
    SuppliedWith.map fun k n j => (contourFact_iff_taylorFact k n j).mpr⟩

/-- **(3) THE CAPSTONE THEOREM, Taylor form.** The same conclusion when the prisms and density
supply the positivity of the expression of PROOF-6 lines 174-175 written with the Taylor
polynomial of `exp(n J)` through degree `n - 2`. -/
theorem capstone_taylor (S : SuppliedTaylor) :
    (∀ k n : ℕ, k ≤ n → Reductions.realRooted (Reductions.hStar k n)) ∧
    (∀ k n : ℕ, k ≤ n → ∀ w : ℂ, ((Reductions.hStar k n).map (Int.castRingHom ℂ)).IsRoot w →
      ∃ r : ℝ, ((Reductions.hStar k n).map (Int.castRingHom ℝ)).IsRoot r ∧ w = r) ∧
    (∀ k n : ℕ, 2 ≤ k → 2 * k ≤ n → (k, n) ≠ (2, 4) →
      Main.SimpleNegativeRoots ((Reductions.hStar k n).map (Int.castRingHom ℝ))
        (n - ⌈(n : ℝ) / k⌉₊)) :=
  capstone (supplied_iff_taylor.mpr S)

/-! ## (5) Non-vacuity

`Supplied` is a conjunction of statements about fixed real numbers, so the only full proof that
it is not contradictory would be a proof of it. What is proved here:

* `supplied_iff_owners`: `Supplied` is exactly `Ownership.Owners SignG` (the 21 owner statements,
  i.e. (G) on every domain) together with the five counting and mass fields. The fields of the
  2 machine, 4 zone and 11 contour owners add nothing to (G) on their domains
  (`contourFact_iff_signG`, `zoneFact_iff_signG`). So `Supplied` is contradictory only if (G)
  fails at some node of some domain (a numerical sweep found none for `n ≤ 100`) or
  one of the five counting and mass facts fails at some node of its domain.
* Instances proved in Lean:
  - `machineLow`, IN its domain: (G) at all three nodes of `(3,6)` (`machineLow_three_six`, from
    `Main.condG_three_six`).
  - `ContourFact` and `TaylorFact` (prisms, density) at the nodes of `(3,6)`, and `ZoneFact`
    (zones) at `(3,6,1)`: OUTSIDE every contour and zone domain (`k = 3 < 129`).
  - `CountIneq` (`count65`, `count129`) at `(10,20,1)` and `(10,20,17)`, from
    `CountBridge.countIneq_ten_twenty_one` / `_seventeen`: OUTSIDE both counting domains
    (`k = 10 < 65`).
  - the counting fact of `low` at `(10,20,1)`, a node that is forward with `j ≤ J_10` (so
    `LowCount 10 20 1`), from `CountBridge.count_ten_twenty`: OUTSIDE the domain of `low`
    (`n = 20 < 22k = 220`).
  - the mass fact (`sparse`, sections of `low`) at `(2,5,1)`, from `MassBridge.OF_two_five`:
    OUTSIDE every owner's domain (`k = 2`).
* No instance inside the owner's domain is proved in Lean for `machineMid`, `count65`,
  `count129`, `sparse`, either field of `low`, the four zones, the ten prisms and density. For
  `machineMid`, the zones, the prisms and density an in-domain instance would be (G) itself at a
  node of rank at least 65; for the other fields it is an analytic estimate at rank at least 3
  with `n ≥ 22k`, or at rank at least 65.
-/

/-- At a grid node, the contour fact is equivalent to (G): `M > 0 ↔ SignG` for every `σ` in the
gap (`MIdentity.M_pos_iff_signG'`), and `σ = 0` lies in the gap. -/
theorem contourFact_iff_signG {k n j : ℕ} (hN : Ownership.GridNode k n j) :
    ContourFact k n j ↔ Ownership.SignG k n j := by
  obtain ⟨hk, hkn, hj, hjD⟩ := hN
  constructor
  · rintro ⟨σ, ⟨hσl, hσr⟩, hpos⟩
    exact (MIdentity.M_pos_iff_signG' (by omega) (by omega) hj hjD hσl hσr).mp hpos
  · intro hG
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkn' : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
    have hl : -(n : ℝ) / (n - k) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hr : (0 : ℝ) < n / k := div_pos (by linarith) hk0
    exact ⟨0, ⟨hl, hr⟩,
      (MIdentity.M_pos_iff_signG' (by omega) (by omega) hj hjD hl hr).mpr hG⟩

/-- At a grid node, the zone fact is equivalent to (G) (`SignedBridge.Ms_pos_iff_signG` and
`Ms_rev_pos_iff_signG`; `p_0 = 0` in the forward normalization for the converse). -/
theorem zoneFact_iff_signG {k n j : ℕ} (hN : Ownership.GridNode k n j) :
    ZoneFact k n j ↔ Ownership.SignG k n j := by
  obtain ⟨hk, hkn, hj, hjD⟩ := hN
  constructor
  · rintro ⟨p0, hp0, hF | hR⟩
    · exact (SignedBridge.Ms_pos_iff_signG hk hkn hj hjD hp0).mp hF
    · exact (SignedBridge.Ms_rev_pos_iff_signG hk hkn hj hjD hp0).mp hR
  · intro hG
    exact ⟨0, zero_ne_one,
      Or.inl ((SignedBridge.Ms_pos_iff_signG hk hkn hj hjD zero_ne_one).mpr hG)⟩

/-- **(5)** `Supplied` is exactly the 21 owner statements of `Ownership.Owners SignG` together
with the five counting and mass fields (`count65`, `count129`, `sparse`, and the two fields of
`low`). -/
theorem supplied_iff_owners :
    Supplied ↔ Ownership.Owners Ownership.SignG ∧
      (∀ k n j, Ownership.Owner.count65.dom k n j → CountBridge.CountIneq k n j) ∧
      (∀ k n j, Ownership.Owner.count129.dom k n j → CountBridge.CountIneq k n j) ∧
      (∀ k n j, Ownership.Owner.sparse.dom k n j →
        MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1) ∧
      (∀ k n j, Ownership.Owner.low.dom k n j → ¬ MassBridge.LowCount k n j →
        MassBridge.OF k n j < 1 ∨ MassBridge.OR k n j < 1) ∧
      (∀ k n j, Ownership.Owner.low.dom k n j → MassBridge.LowCount k n j →
        CountBridge.oppSum (fun i => (E k n i : ℝ) * (gridR k n j ^ k) ^ i) j <
          (E k n j : ℝ) * (gridR k n j ^ k) ^ j) := by
  constructor
  · intro S
    exact ⟨owners_of_supplied S, S.count65, S.count129, S.sparse, S.lowSections, S.lowCounting⟩
  · rintro ⟨hO, h65, h129, hsp, hlS, hlC⟩
    have hC : ∀ o : Ownership.Owner, ∀ k n j, o.dom k n j → ContourFact k n j :=
      fun o k n j hD =>
        (contourFact_iff_signG (MIdentity.Owner.dom_gridNode hD)).mpr (hO o k n j hD)
    have hZ : ∀ o : Ownership.Owner, ∀ k n j, o.dom k n j → ZoneFact k n j :=
      fun o k n j hD =>
        (zoneFact_iff_signG (MIdentity.Owner.dom_gridNode hD)).mpr (hO o k n j hD)
    exact
      { lowSections := hlS
        lowCounting := hlC
        machineLow := hO .machineLow
        machineMid := hO .machineMid
        count65 := h65
        sparse := hsp
        count129 := h129
        prismLow := hC .prismLow
        prismMid := hC .prismMid
        prismSix := hC .prismSix
        prismSixHalf := hC .prismSixHalf
        prismSeven := hC .prismSeven
        prismSevenHalf := hC .prismSevenHalf
        prismEight := hC .prismEight
        prismNine := hC .prismNine
        prismTen := hC .prismTen
        prismForward := hC .prismForward
        zoneSix := hZ .zoneSix
        zoneSeven := hZ .zoneSeven
        zoneNine := hZ .zoneNine
        zoneHigh := hZ .zoneHigh
        density := hC .density }

section Examples

lemma degD_three_six : Ownership.degD 3 6 = 4 := Ownership.degD_three_six

/-- The nodes of `(3,6)` lie in the domain of `machineLow` (`3 ≤ k ≤ 64`, `2k ≤ n < 22k`). -/
theorem machineLow_dom_three_six {j : ℕ} (hj : 1 ≤ j) (hj4 : j < 4) :
    Ownership.Owner.machineLow.dom 3 6 j :=
  ⟨⟨by norm_num, by norm_num, hj, by rw [degD_three_six]; exact hj4⟩, le_rfl, by norm_num,
    by norm_num⟩

/-- **(5) `machineLow`, in its domain.** Its field holds at every node of the pair `(3,6)`:
`(G)` there is `Main.condG_three_six`. -/
theorem machineLow_three_six :
    ∀ j, Ownership.Owner.machineLow.dom 3 6 j → Ownership.SignG 3 6 j :=
  fun j hD => Main.condG_three_six j hD.1.2.2.1 hD.1.2.2.2

example : Ownership.Owner.machineLow.dom 3 6 1 ∧ Ownership.SignG 3 6 1 :=
  ⟨machineLow_dom_three_six le_rfl (by norm_num),
    machineLow_three_six 1 (machineLow_dom_three_six le_rfl (by norm_num))⟩

lemma gridNode_three_six {j : ℕ} (hj : 1 ≤ j) (hj4 : j < 4) : Ownership.GridNode 3 6 j :=
  (machineLow_dom_three_six hj hj4).1

/-- **(5) The contour fact** at every node of `(3,6)` (outside every contour domain, `k < 129`). -/
theorem contourFact_three_six {j : ℕ} (hj : 1 ≤ j) (hj4 : j < 4) : ContourFact 3 6 j :=
  (contourFact_iff_signG (gridNode_three_six hj hj4)).mpr
    (machineLow_three_six j (machineLow_dom_three_six hj hj4))

/-- **(5) The Taylor contour fact** at every node of `(3,6)`. -/
theorem taylorFact_three_six {j : ℕ} (hj : 1 ≤ j) (hj4 : j < 4) : TaylorFact 3 6 j :=
  (contourFact_iff_taylorFact 3 6 j).mp (contourFact_three_six hj hj4)

/-- **(5) The zone fact** at `(3,6,1)` (outside every zone domain, `k < 129`). -/
theorem zoneFact_three_six_one : ZoneFact 3 6 1 :=
  (zoneFact_iff_signG (gridNode_three_six le_rfl (by norm_num))).mpr
    (machineLow_three_six 1 (machineLow_dom_three_six le_rfl (by norm_num)))

-- `(3,6,1)` is outside the domains of the contour and zone owners.
example : ¬ Ownership.Owner.prismLow.dom 3 6 1 ∧ ¬ Ownership.Owner.density.dom 3 6 1 ∧
    ¬ Ownership.Owner.zoneSeven.dom 3 6 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2.1; omega
  · have h8 := h.2.1
    unfold Ownership.ratio at h8
    norm_num at h8
  · have := h.2.1; omega

/-- **(5) The counting inequality** (`count65`, `count129`) at `(10,20,1)`, proved in
`CountBridge`; the node is outside both counting domains (`k = 10 < 65`). -/
theorem countIneq_instance : CountBridge.CountIneq 10 20 1 ∧
    ¬ Ownership.Owner.count65.dom 10 20 1 ∧ ¬ Ownership.Owner.count129.dom 10 20 1 :=
  ⟨CountBridge.countIneq_ten_twenty_one, fun h => by have := h.2.1; omega,
    fun h => by have := h.2.1; omega⟩

example : CountBridge.CountIneq 10 20 17 := CountBridge.countIneq_ten_twenty_seventeen

/-- **(5) The counting fact of `low`** at `(10,20,1)`: the node is a counting node in the sense
of chapter 8 (forward, `j = 1 ≤ J_10 = 2`) and the inequality is `CountBridge.count_ten_twenty`;
the node is outside the domain of `low` (`n = 20 < 220`). -/
theorem lowCounting_instance :
    MassBridge.LowCount 10 20 1 ∧
    CountBridge.oppSum (fun i => (E 10 20 i : ℝ) * (gridR 10 20 1 ^ 10) ^ i) 1 <
      (E 10 20 1 : ℝ) * (gridR 10 20 1 ^ 10) ^ 1 ∧
    ¬ Ownership.Owner.low.dom 10 20 1 :=
  ⟨⟨by norm_num, by simp [MassBridge.Jk]⟩, CountBridge.count_ten_twenty,
    fun h => by have := h.2.2.2; omega⟩

/-- **(5) The mass fact** (`sparse`, the section nodes of `low`) at `(2,5,1)`, from
`MassBridge.OF_two_five`; the node is outside both domains (`k = 2`). -/
theorem mass_instance : (MassBridge.OF 2 5 1 < 1 ∨ MassBridge.OR 2 5 1 < 1) ∧
    ¬ Ownership.Owner.sparse.dom 2 5 1 ∧ ¬ Ownership.Owner.low.dom 2 5 1 :=
  ⟨Or.inl MassBridge.OF_two_five, fun h => by have := h.2.1; omega,
    fun h => by have := h.2.1; omega⟩

-- The capstone at `(k, n) = (3, 7)` (`D = 4`): from the facts supplied, `h*_{3,7}` has 4 distinct
-- negative simple roots.
example (S : Supplied) :
    Main.SimpleNegativeRoots ((Reductions.hStar 3 7).map (Int.castRingHom ℝ)) 4 := by
  have h := (capstone S).2.2 3 7 (by norm_num) (by norm_num) (by decide)
  rwa [Reversal.ceil_seven_thirds] at h

-- The same from the Taylor form.
example (S : SuppliedTaylor) :
    Main.SimpleNegativeRoots ((Reductions.hStar 3 7).map (Int.castRingHom ℝ)) 4 := by
  have h := (capstone_taylor S).2.2 3 7 (by norm_num) (by norm_num) (by decide)
  rwa [Reversal.ceil_seven_thirds] at h

end Examples

/-! ## What this theorem does not cover

In plain words. `capstone` proves only the composition: IF every chapter's fact holds on its
owner's domain, THEN the theorem follows. It does not prove any of those facts. Not covered by
Lean:

* That the supplied facts hold. These are the analytic chapters and their interval certificates:
  the counting theorem of chapter 2 (the tilts, the local bounds, the entropy gaps and the seven
  `count-*` / `endpoint-5` transcripts) for `count65` and `count129`; the section bounds of
  chapters 3 and 4 and `sparse-5.txt` for `sparse`; the low-rank lemma of chapter 8 (its forward
  counts with `bud < .99`, its section bounds, and the closed-cell files `low-*-6.txt`) for both
  fields of `low`; the signed-section estimates of chapter 5 and the transcripts
  `zone-radial-5`, `zone-six-5`, `zone-seven-5`, `zone-nine-5`, `zone-high-5` for the four zones;
  the density estimate of chapter 6 (`.019 < M` for `c ≥ 8`, `n ≥ 900c²`, `|t| ≤ 4`) and the
  contour boxes of chapter 7 with the transcripts `prism-*` for the ten prisms. The
  interval-arithmetic software, its outward rounding and its enclosures of `sin`, `π` and `r_j`
  are trusted outside Lean.
* That the machine files contain a certified row for every pair of the two machine domains:
  `3 ≤ k ≤ 64`, `2k ≤ n < 22k` (`machineLow`) and `65 ≤ k ≤ 128`, `2k ≤ n < 22k`
  (`machineMid`), and that a positive row margin means (G) at every node of that pair. That
  inventory is checked by `computation/check_rows.py`, not by Lean. Both sign tables contain every
  such pair. (`PROOF-6.md`, lines 1816-1821, was written before the last 9801 of them were done.)
* That each chapter's own variables are the ones of these fields. The chapters work with their
  own coordinates (`w`, `η`, `sc`, `Γ_ℓ`, `R_opp` with an index-0 term, the saddle `σ`); the glue
  from those to `OF`/`OR`, `CountIneq`, `Ms` and `M` belongs to the written proof
  and is not in this file.
-/

end Hypersimplex.Capstone

#print axioms Hypersimplex.Capstone.SuppliedWith.map
#print axioms Hypersimplex.Capstone.lowCount_forward
#print axioms Hypersimplex.Capstone.lowCount_gridR_lt_one
#print axioms Hypersimplex.Capstone.low_counting_signG
#print axioms Hypersimplex.Capstone.zone_signG
#print axioms Hypersimplex.Capstone.owners_of_supplied
#print axioms Hypersimplex.Capstone.capstone
#print axioms Hypersimplex.Capstone.capstone_signG
#print axioms Hypersimplex.Capstone.contourFact_iff_taylorFact
#print axioms Hypersimplex.Capstone.supplied_iff_taylor
#print axioms Hypersimplex.Capstone.capstone_taylor
#print axioms Hypersimplex.Capstone.contourFact_iff_signG
#print axioms Hypersimplex.Capstone.zoneFact_iff_signG
#print axioms Hypersimplex.Capstone.supplied_iff_owners
#print axioms Hypersimplex.Capstone.machineLow_dom_three_six
#print axioms Hypersimplex.Capstone.machineLow_three_six
#print axioms Hypersimplex.Capstone.contourFact_three_six
#print axioms Hypersimplex.Capstone.taylorFact_three_six
#print axioms Hypersimplex.Capstone.zoneFact_three_six_one
#print axioms Hypersimplex.Capstone.countIneq_instance
#print axioms Hypersimplex.Capstone.lowCounting_instance
#print axioms Hypersimplex.Capstone.mass_instance
