-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Finite

@[expose] public section
noncomputable section

open Filter Topology Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Section 30 (`sc:assemble`): Dyadic intervals, local tests, and the four internal inputs

Section 30 of the paper deduces Theorem 1.2 (`sc:finite`) from four properties
that summarize the core combinatorial engine of Sections 8–29:
1. Input 1 (Lemma 15.1 `aux:slots-thm`): root family + predictor per root with
   bounded packing, coefficient mass, and complexity, passing local tests on every node.
2. Input 2 (Theorem 16.1 `aux:rows-thm`): dyadic row/column exception bound for a
   predictor passing local tests on an ancestor-closed subtree.
3. Input 3 (Corollary 12.2 `sc:separate` + Theorem 30.1 `sc:two-thm`): replacement in
   mean by path tests + sparse jump increment estimate.
4. Input 4 (Lemma 14.1 `sc:fixed`): fixed-complexity predictor has `o(m)` capped
   variation on disjoint ordered intervals.

IMPORTANT TRANSPARENCY NOTE: These four inputs are internal milestones of our own
paper (Sections 11–30), NOT published results of other authors. Every theorem that
takes `AssembleInputs` as a hypothesis records them honestly as own-paper hypotheses. -/

/-- A dyadic band has base length `D = 2^k` and intervals of `4096 * D` consecutive integers
in the sum coordinate `u = x + y` (Section 30, lines 6753–6763). -/
structure DyadicInterval where
  D : ℕ
  D_pos : 0 < D
  left : ℤ

/-- The integer points `I = [left, left + 4096 * D)` of a dyadic interval. -/
def DyadicInterval.pts (I : DyadicInterval) : Finset ℤ :=
  Finset.Ico I.left (I.left + 4096 * (I.D : ℤ))

/-- Length `|I| = 4096 * D` of a dyadic interval. -/
def DyadicInterval.len (I : DyadicInterval) : ℕ :=
  4096 * I.D

lemma DyadicInterval.card_pts (I : DyadicInterval) : I.pts.card = I.len := by
  simp only [DyadicInterval.pts, DyadicInterval.len, Int.card_Ico, add_sub_cancel_left]
  omega

/-- Interior condition `dist(u, ∂I) ≥ margin * D` with half-integer endpoints
(Section 30, lines 6756–6761). -/
def DyadicInterval.isInterior (I : DyadicInterval) (margin : ℕ) (u : ℤ) : Prop :=
  I.left + (margin : ℤ) * (I.D : ℤ) ≤ u ∧
  u + (margin : ℤ) * (I.D : ℤ) < I.left + 4096 * (I.D : ℤ)

/-- Local test of `b : ℤ → ℂ` on `I` at level `s > 0` and density `α > 0`
(Section 30, lines 6754–6763): for every interval `J` of length `|I|`,
every `D ≤ N ≤ 14 D`, and every unit-bounded `U', V'`, at most `α |I|²` pairs
`(y, u) ∈ J × I` with `dist(u, ∂I) ≥ 32 D` satisfy `|H_N(U', V', b; u - y, y)| > s`,
and symmetrically with `x, y` interchanged. -/
def PassesLocalTest (I : DyadicInterval) (b : ℤ → ℂ) (s α : ℝ) : Prop :=
  ∀ (y₀ : ℤ) (N : ℕ), I.D ≤ N → N ≤ 14 * I.D →
  ∀ (U' V' : ℤ → ℤ → ℂ), UnitBounded2 U' → UnitBounded2 V' →
    let J := Finset.Ico y₀ (y₀ + (I.len : ℤ))
    let bad₁ := (J ×ˢ I.pts).filter (fun p =>
      I.isInterior 32 p.2 ∧ s < ‖triAvg U' V' b N (p.2 - p.1) p.1‖)
    let bad₂ := (J ×ˢ I.pts).filter (fun p =>
      I.isInterior 32 p.2 ∧ s < ‖triAvg U' V' b N p.1 (p.2 - p.1)‖)
    (bad₁.card : ℝ) ≤ α * ((I.len : ℝ) ^ 2) ∧
    (bad₂.card : ℝ) ≤ α * ((I.len : ℝ) ^ 2)

/-- Maximum over `m` ordered disjoint intervals of lengths in `[1, H]` of the sum
of absolute increments of `H_N(U, V, p; x, y)` (Input 4 / Lemma 14.1 `sc:fixed`). -/
def maxJumpSum (m H : ℕ) (a : ℕ → ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (k : ℕ) (_ : k ≤ m) (l r : Fin k → ℕ),
    (∀ i, 1 ≤ l i ∧ l i < r i ∧ r i ≤ H) ∧
    (∀ i j : Fin k, i < j → r i ≤ l j) ∧
    v = ∑ i : Fin k, ‖a (r i) - a (l i)‖ }

/-- A predictor class `Pred` of unit-bounded sequences `ℤ → ℂ` indexed by complexity
parameters `(B, L)`, together with the four structural properties of Section 30
(`Lemma 15.1`, `Theorem 16.1`, `Corollary 12.2 + Theorem 30.1`, `Lemma 14.1`). -/
structure AssembleInputs where
  /-- Predictor class with coefficient mass ≤ B and total complexity ≤ L. -/
  IsPredictor : ℝ → ℝ → (ℤ → ℂ) → Prop
  predictor_unit : ∀ {B L p}, IsPredictor B L p → UnitBounded1 p
  predictor_mono : ∀ {B₁ B₂ L₁ L₂ p}, B₁ ≤ B₂ → L₁ ≤ L₂ →
    IsPredictor B₁ L₁ p → IsPredictor B₂ L₂ p
  predictor_half_diff : ∀ {B L p₁ p₂}, IsPredictor B L p₁ → IsPredictor B L p₂ →
    IsPredictor (2 * B) (2 * L) (fun t => (1 / 2 : ℂ) * (p₁ t - p₂ t))
  /-- Input 1 (Lemma 15.1 `aux:slots-thm`): on a finite dyadic tree/forest covering
  a square of side `H`, at level `s` and density `α`, there is a root family of
  packing ≤ `C_p (1/s)^d_p` and one predictor per root of bounded mass and complexity
  passing local tests on every assigned node. -/
  input1_stage :
    ∃ (C₁ d₁ C₂ d₂ : ℝ), 0 < C₁ ∧ 0 < d₁ ∧ 0 < C₂ ∧ 0 < d₂ ∧
    ∀ (H : ℕ) (_ : 0 < H) (b : ℤ → ℂ), UnitBounded1 b →
    ∀ (s α : ℝ), 0 < s → s < 1 / 10 → 0 < α → α < 1 / 10 →
      let B₀ := Real.exp (C₁ * (1 / s) ^ d₁)
      let L := B₀ * (1 + Real.log (1 / α)) ^ d₂
      ∃ (R : Finset DyadicInterval) (assign : DyadicInterval → DyadicInterval)
        (pred : DyadicInterval → (ℤ → ℂ)),
        ((∑ I ∈ R, (I.len : ℝ)) ≤ C₁ * (1 / s) ^ d₁ * (H : ℝ)) ∧
        (∀ I ∈ R, IsPredictor B₀ L (pred I)) ∧
        (∀ I : DyadicInterval, I.D ≤ H →
          assign I ∈ R ∧ PassesLocalTest I (fun t => b t - pred (assign I) t) s α)
  /-- Inputs 2 + 3 combined (Theorem 16.1 + Corollary 12.2 + Theorem 30.1):
  the exceptional fraction bound `(30.1) + (30.2)` for one comparison of a predictor
  `g` passing local tests at level `c₀ t²` and density `β` on an ancestor-closed
  subtree rooted at `R`, stated directly as the conclusion of the waiting-interval
  argument in Section 30. -/
  input23_comparison :
    ∃ (c₀ C_r d_r c_β C_c d_c c_ρ : ℝ),
      0 < c₀ ∧ 0 < C_r ∧ 0 < d_r ∧ 0 < c_β ∧ 0 < C_c ∧ 0 < d_c ∧ 0 < c_ρ ∧
      ∀ (H : ℕ) (_ : 0 < H) (x₀ y₀ : ℤ) (U V : ℤ → ℤ → ℂ),
        UnitBounded2 U → UnitBounded2 V →
      ∀ (R : DyadicInterval) (g : ℤ → ℂ) (B L t β ε ρ : ℝ),
        IsPredictor B L g → 1 ≤ L →
        0 < t → 0 < β → β < 1 / 5 → 0 < ε → ε < t / 100 → 0 < ρ → ρ < 1 / 10 →
        (∀ I : DyadicInterval, I.D ≤ R.D → PassesLocalTest I g (c₀ * t ^ 2) β) →
        let badPts := (IntSquare H x₀ y₀).filter (fun p =>
          ∃ N : ℕ, 1 ≤ N ∧ N ≤ H ∧ t < ‖triAvg U V g N p.1 p.2‖)
        ((badPts.card : ℝ) / ((IntSquare H x₀ y₀).card : ℝ)) ≤
          C_r * ρ +
          Real.exp (C_r * (Real.log (2 * L / (t * ρ))) ^ d_r) *
            (1 + Real.log (1 / β)) ^ d_r * β ^ c_β +
          C_c * ε +
          C_c * (L + 1 / t + 1 / ε) ^ d_c * ρ ^ c_ρ
  /-- Input 4 (Lemma 14.1 `sc:fixed`): for any fixed complexity bounds `(B, L)`,
  the mean sum of absolute increments of a predictor over at most `m` disjoint
  ordered intervals is `o(m)` uniformly in `H, Q, U, V, p`. -/
  input4_fixed_variation :
    ∀ (B L : ℝ) (η : ℝ), 0 < η →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∀ (H : ℕ) (_ : 0 < H) (x₀ y₀ : ℤ)
          (U V : ℤ → ℤ → ℂ) (p : ℤ → ℂ),
          UnitBounded2 U → UnitBounded2 V → IsPredictor B L p →
          ((m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ))⁻¹ *
            ∑ pt ∈ IntSquare H x₀ y₀,
              maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) ≤ η

end ThreeCommuting
