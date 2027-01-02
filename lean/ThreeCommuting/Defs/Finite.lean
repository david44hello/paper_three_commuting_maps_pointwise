-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace ThreeCommuting

/-- A chain of `m` disjoint `δ`-jumps of the finite sequence `(a_N)_{1 ≤ N ≤ H}`
(Section 1.2 of the paper): `1 ≤ l_1 < r_1 ≤ l_2 < r_2 ≤ ⋯ ≤ l_m < r_m ≤ H`
with `‖a (r_i) - a (l_i)‖ > δ` for every `i`. Touching endpoints `r_i = l_{i+1}`
are allowed. -/
def JumpChain (δ : ℝ) (H : ℕ) (a : ℕ → ℂ) (m : ℕ) : Prop :=
  ∃ (l r : Fin m → ℕ),
    (∀ i : Fin m, 1 ≤ l i ∧ l i < r i ∧ r i ≤ H) ∧
    (∀ i j : Fin m, i < j → r i ≤ l j) ∧
    (∀ i : Fin m, δ < ‖a (r i) - a (l i)‖)

/-- If a sequence of length `H` has `m` disjoint `δ`-jumps, then `m ≤ H`. -/
lemma JumpChain.le_length {δ : ℝ} {H m : ℕ} {a : ℕ → ℂ} (h : JumpChain δ H a m) :
    m ≤ H := by
  rcases h with ⟨l, r, hlr, hord, _⟩
  have hstrict : StrictMono r := by
    intro i j hij
    exact lt_of_le_of_lt (hord i j hij) (hlr j).2.1
  have hpos : ∀ i : Fin m, 1 ≤ r i := fun i => le_trans (hlr i).1 (hlr i).2.1.le
  have hle : ∀ i : Fin m, r i ≤ H := fun i => (hlr i).2.2
  have hinj : Function.Injective (fun i : Fin m => (⟨r i - 1, by
      have := hpos i; have := hle i; omega⟩ : Fin H)) := by
    intro i j hij
    have heq : r i - 1 = r j - 1 := congrArg Fin.val hij
    have hi := hpos i
    have hj := hpos j
    exact hstrict.injective (by omega)
  simpa using Fintype.card_le_of_injective _ hinj

/-- Downward monotonicity of `JumpChain` in the jump count `m`. -/
lemma JumpChain.mono_count {δ : ℝ} {H m₁ m₂ : ℕ} {a : ℕ → ℂ}
    (hm : m₁ ≤ m₂) (h : JumpChain δ H a m₂) : JumpChain δ H a m₁ := by
  rcases h with ⟨l, r, hlr, hord, hjmp⟩
  let e : Fin m₁ → Fin m₂ := Fin.castLE hm
  refine ⟨l ∘ e, r ∘ e, fun i => hlr (e i), ?_, fun i => hjmp (e i)⟩
  intro i j hij
  exact hord (e i) (e j) hij

/-- Every sequence admits a 0-jump chain. -/
lemma JumpChain.zero (δ : ℝ) (H : ℕ) (a : ℕ → ℂ) : JumpChain δ H a 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- `JumpChain` is monotone in the horizon `H`. -/
lemma JumpChain.mono_horizon {δ : ℝ} {H₁ H₂ m : ℕ} {a : ℕ → ℂ}
    (hH : H₁ ≤ H₂) (h : JumpChain δ H₁ a m) : JumpChain δ H₂ a m := by
  rcases h with ⟨l, r, hlr, hord, hjmp⟩
  exact ⟨l, r, fun i => ⟨(hlr i).1, (hlr i).2.1, le_trans (hlr i).2.2 hH⟩, hord, hjmp⟩

/-- The number `J_δ((a_N)_{1 ≤ N ≤ H})` of disjoint `δ`-jumps of `(a_N)_{1 ≤ N ≤ H}`:
the largest `m ≥ 0` admitting a `JumpChain δ H a m`. -/
def disjointJumps (δ : ℝ) (H : ℕ) (a : ℕ → ℂ) : ℕ :=
  by
    classical
    exact ((Finset.range (H + 1)).filter (fun m => JumpChain δ H a m)).sup id

lemma le_disjointJumps_iff {δ : ℝ} {H m : ℕ} {a : ℕ → ℂ} :
    m ≤ disjointJumps δ H a ↔ JumpChain δ H a m := by
  classical
  constructor
  · intro hm
    by_cases h0 : m = 0
    · subst h0; exact JumpChain.zero δ H a
    · have hne : ((Finset.range (H + 1)).filter (fun k => JumpChain δ H a k)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos H), JumpChain.zero δ H a⟩⟩
      obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
      have hkm : m ≤ k := by simpa [disjointJumps, hmax] using hm
      exact (Finset.mem_filter.mp hk).2.mono_count hkm
  · intro h
    have hmem : m ∈ (Finset.range (H + 1)).filter (fun k => JumpChain δ H a k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.le_length), h⟩
    exact Finset.le_sup (f := id) hmem

lemma disjointJumps_le_length (δ : ℝ) (H : ℕ) (a : ℕ → ℂ) :
    disjointJumps δ H a ≤ H := by
  have h : JumpChain δ H a (disjointJumps δ H a) :=
    le_disjointJumps_iff.mp le_rfl
  exact h.le_length

lemma disjointJumps_mono_horizon {δ : ℝ} {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) (a : ℕ → ℂ) :
    disjointJumps δ H₁ a ≤ disjointJumps δ H₂ a := by
  apply le_disjointJumps_iff.mpr
  exact (le_disjointJumps_iff.mp le_rfl).mono_horizon hH

/-- The finite triangular average
`H_N(U, V, b; x, y) = N⁻¹ ∑_{n=1}^N U(x, x + y + n) V(y, x + y + n) b(x + y + 2n)`
from Section 1.2 of the paper. -/
def triAvg (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ) (N : ℕ) (x y : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
    U x (x + y + (n : ℤ)) * V y (x + y + (n : ℤ)) * b (x + y + 2 * (n : ℤ))

/-- The square `Q` of `H` consecutive integers in each coordinate starting at `(x₀, y₀)`. -/
def IntSquare (H : ℕ) (x₀ y₀ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₀ (x₀ + (H : ℤ)) ×ˢ Finset.Ico y₀ (y₀ + (H : ℤ))

lemma card_intSquare (H : ℕ) (x₀ y₀ : ℤ) :
    (IntSquare H x₀ y₀).card = H * H := by
  simp [IntSquare, Finset.card_product]

/-- Unit-boundedness on `ℤ²` and `ℤ` (values in the closed unit disk `𝔻`). -/
def UnitBounded2 (U : ℤ → ℤ → ℂ) : Prop := ∀ i j : ℤ, ‖U i j‖ ≤ 1
def UnitBounded1 (b : ℤ → ℂ) : Prop := ∀ t : ℤ, ‖b t‖ ≤ 1

/-- The normalized capped jump mean
`(m |Q|)⁻¹ ∑_{(x,y) ∈ Q} min(m, J_δ((H_N(U,V,b;x,y))_{1 ≤ N ≤ H}))`
appearing in Theorem 1.2 (`sc:finite`). -/
def cappedJumpMean (δ : ℝ) (m H : ℕ) (x₀ y₀ : ℤ)
    (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ) : ℝ :=
  ((m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ))⁻¹ *
    ∑ p ∈ IntSquare H x₀ y₀,
      (min m (disjointJumps δ H (fun N => triAvg U V b N p.1 p.2)) : ℝ)

lemma cappedJumpMean_nonneg (δ : ℝ) (m H : ℕ) (x₀ y₀ : ℤ)
    (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ) :
    0 ≤ cappedJumpMean δ m H x₀ y₀ U V b := by
  unfold cappedJumpMean
  positivity

lemma cappedJumpMean_le_one (δ : ℝ) (m H : ℕ) (x₀ y₀ : ℤ)
    (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ) :
    cappedJumpMean δ m H x₀ y₀ U V b ≤ 1 := by
  unfold cappedJumpMean
  by_cases hm : m = 0
  · simp [hm]
  by_cases hH : H = 0
  · simp [hH, card_intSquare]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hQ_pos : (0 : ℝ) < (IntSquare H x₀ y₀).card := by
    rw [card_intSquare]
    positivity
  have hden : 0 < (m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ) := mul_pos hm_pos hQ_pos
  rw [inv_mul_le_iff₀ hden, mul_one]
  calc
    ∑ p ∈ IntSquare H x₀ y₀,
        (min m (disjointJumps δ H (fun N => triAvg U V b N p.1 p.2)) : ℝ)
      ≤ ∑ _p ∈ IntSquare H x₀ y₀, (m : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        exact_mod_cast Nat.min_le_left m _
    _ = ((IntSquare H x₀ y₀).card : ℝ) * (m : ℝ) := by simp
    _ = (m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ) := mul_comm _ _

/-- The supremum over all `H ≥ 1`, squares `Q` of side `H`, and unit-bounded
`U, V : ℤ² → 𝔻`, `b : ℤ → 𝔻` in Theorem 1.2 (`sc:finite`). -/
def supCappedJumpMean (δ : ℝ) (m : ℕ) : ℝ :=
  sSup { val : ℝ | ∃ (H : ℕ) (_ : 0 < H) (x₀ y₀ : ℤ)
    (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ),
    UnitBounded2 U ∧ UnitBounded2 V ∧ UnitBounded1 b ∧
    val = cappedJumpMean δ m H x₀ y₀ U V b }

lemma supCappedJumpMean_nonneg (δ : ℝ) (m : ℕ) : 0 ≤ supCappedJumpMean δ m := by
  unfold supCappedJumpMean
  apply Real.sSup_nonneg
  rintro val ⟨H, _, x₀, y₀, U, V, b, _, _, _, rfl⟩
  exact cappedJumpMean_nonneg δ m H x₀ y₀ U V b

lemma cappedJumpMean_le_sup (δ : ℝ) (m : ℕ) {H : ℕ} (hH : 0 < H) (x₀ y₀ : ℤ)
    {U V : ℤ → ℤ → ℂ} {b : ℤ → ℂ}
    (hU : UnitBounded2 U) (hV : UnitBounded2 V) (hb : UnitBounded1 b) :
    cappedJumpMean δ m H x₀ y₀ U V b ≤ supCappedJumpMean δ m := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro val ⟨H', _, x₀', y₀', U', V', b', _, _, _, rfl⟩
    exact cappedJumpMean_le_one δ m H' x₀' y₀' U' V' b'
  · exact ⟨H, hH, x₀, y₀, U, V, b, hU, hV, hb, rfl⟩

/-- Exact statement of Theorem 1.2 (`sc:finite`): for every `δ > 0`,
`lim_{m → ∞} sup_{H,Q,U,V,b} (m |Q|)⁻¹ ∑_{(x,y) ∈ Q} min(m, J_δ((H_N)_{1 ≤ N ≤ H})) = 0`. -/
def FiniteJumpEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ => supCappedJumpMean δ m) atTop (𝓝 0)

/-! ### Section 8 definitions: Gaussian kernels, dilations, and atomic triangular averages -/

/-- Centered Gaussian density `g_v(t) = (2πv)^{-1/2} exp(-t²/(2v))` of variance `v > 0`. -/
def gaussDensity (v : ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2) / (2 * v))

/-- `L¹`-normalized dilation `f_{[r]}(t) = r⁻¹ f(t / r)`. -/
def dilateL1 (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  r⁻¹ * f (t / r)

/-- The third derivative kernel `L_a(t) = g_3'''(t - a)` of Lemma 8.1 (`sc:shifted`). -/
def LKernel (a : ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 3 (gaussDensity 3) (t - a)

/-- Total variation on `ℝ` of a function `f : ℝ → ℝ`, expressed as the supremum
over finite increasing chains. -/
def totalVarReal (f : ℝ → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (n : ℕ) (pts : Fin (n + 1) → ℝ), StrictMono pts ∧
    v = ∑ i : Fin n, |f (pts i.succ) - f (pts i.castSucc)| }

/-- A finite atomic vertex measure with real time coordinates and positive masses
(Section 8, lines 1465–1472). Several vertices may share the same coordinate. -/
structure AtomicVertex where
  ι : Type
  [fintype : Fintype ι]
  coord : ι → ℝ
  mass : ι → ℝ
  mass_pos : ∀ i, 0 < mass i

attribute [instance] AtomicVertex.fintype

/-- Integral of a function against an atomic vertex measure. -/
def AtomicVertex.integral (V : AtomicVertex) (φ : V.ι → ℝ) : ℝ :=
  ∑ i : V.ι, V.mass i * φ i

/-- Complex integral of a function against an atomic vertex measure. -/
def AtomicVertex.integralC (V : AtomicVertex) (φ : V.ι → ℂ) : ℂ :=
  ∑ i : V.ι, (V.mass i : ℂ) * φ i

/-- Mass assigned by an atomic vertex measure to a real interval `[a, b]`. -/
def AtomicVertex.intervalMass (V : AtomicVertex) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => a ≤ V.coord i ∧ V.coord i ≤ b), V.mass i

end ThreeCommuting
