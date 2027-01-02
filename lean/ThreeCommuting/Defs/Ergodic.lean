-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import RigidProducts.Defs.Registry
public import ThreeCommuting.Defs.Finite

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace Classical

set_option warn.classDefReducibility false

namespace ThreeCommuting

/-! ### Arbitrary probability spaces and commuting invertible measure-preserving maps -/

/-- Three commuting invertible measure-preserving transformations `A, B, C`
with measurable inverses on an arbitrary probability space `(X, μ)`
(Section 1.2, Theorem 1.1 `sc:ergodic`). -/
structure CommutingTriple where
  X : Type*
  [meas : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  A : X ≃ᵐ X
  B : X ≃ᵐ X
  C : X ≃ᵐ X
  hA : MeasurePreserving A μ μ
  hB : MeasurePreserving B μ μ
  hC : MeasurePreserving C μ μ
  commAB : ∀ x, A (B x) = B (A x)
  commAC : ∀ x, A (C x) = C (A x)
  commBC : ∀ x, B (C x) = C (B x)

attribute [instance] CommutingTriple.meas CommutingTriple.prob

/-- Bounded measurable complex-valued function on `X`. -/
def BoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M

/-- The triple ergodic average `N⁻¹ ∑_{n=1}^N f(A^n x) g(B^n x) h(C^n x)`
from Section 1.2 (Theorem 1.1 `sc:ergodic`). -/
def tripleAvg (T : CommutingTriple) (f g h : T.X → ℂ) (N : ℕ) (x : T.X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (T.A^[n] x) * g (T.B^[n] x) * h (T.C^[n] x)

/-- Weighted triple ergodic average `N⁻¹ ∑_{n=1}^N w_n f(A^n x) g(B^n x) h(C^n x)`. -/
def weightedTripleAvg (T : CommutingTriple) (w : ℕ → ℂ) (f g h : T.X → ℂ)
    (N : ℕ) (x : T.X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, w n * f (T.A^[n] x) * g (T.B^[n] x) * h (T.C^[n] x)

/-- Weighted multi-map average `N⁻¹ ∑_{n=1}^N w_n f(A^n x) g(B^n x) ∏_{i=1}^q h_i(S_i^n x)`
(Theorem 3.1 `sb:main`). -/
def weightedMultiAvg {X : Type*} [MeasurableSpace X] {q : ℕ} (A B : X ≃ᵐ X) (S : Fin q → (X ≃ᵐ X))
    (w : ℕ → ℂ) (f g : X → ℂ) (h : Fin q → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
    w n * f (A^[n] x) * g (B^[n] x) * ∏ i : Fin q, h i ((S i)^[n] x)

/-- Pointwise convergence of a complex sequence `(a_N)_{N ≥ 1}`. -/
def Converges (a : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Tendsto a atTop (𝓝 L)

/-! ### Nilsequences (Section 1.3) -/

/-- Data of a basic `s`-step nilsequence `n ↦ F(a^n • u)` on a compact quotient
`G ⧸ Γ` of an `s`-step nilpotent topological group `G` by a closed cocompact
subgroup `Γ` (Section 1.3, lines 224–231). -/
structure BasicNilsequence (s : ℕ) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [isTopGrp : IsTopologicalGroup G]
  nilp : Subgroup.upperCentralSeries G s = ⊤
  Γ : Subgroup G
  [compactQuot : CompactSpace (G ⧸ Γ)]
  F : C(G ⧸ Γ, ℂ)
  a : G
  u : G ⧸ Γ

attribute [instance] BasicNilsequence.grp BasicNilsequence.top
  BasicNilsequence.isTopGrp BasicNilsequence.compactQuot

/-- Evaluation of a basic `s`-step nilsequence at time `n : ℕ`. -/
def BasicNilsequence.eval {s : ℕ} (d : BasicNilsequence s) (n : ℕ) : ℂ :=
  d.F ((d.a ^ n) • d.u)

/-- An `s`-step nilsequence is a uniform limit of basic `s`-step nilsequences. -/
def IsSStepNilsequence (s : ℕ) (w : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : BasicNilsequence s, ∀ n : ℕ, ‖w n - d.eval n‖ < ε

/-- A nilsequence is an `s`-step nilsequence for some `s : ℕ`. -/
def IsNilsequence (w : ℕ → ℂ) : Prop :=
  ∃ s : ℕ, IsSStepNilsequence s w

lemma BasicNilsequence.bounded {s : ℕ} (d : BasicNilsequence s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖d.eval n‖ ≤ M := by
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ d.F.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  exact (hM _ (Set.mem_univ _)).trans (le_max_left _ _)

lemma IsSStepNilsequence.bounded {s : ℕ} {w : ℕ → ℂ} (hw : IsSStepNilsequence s w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖w n‖ ≤ M := by
  obtain ⟨d, hd⟩ := hw 1 zero_lt_one
  obtain ⟨M, hM0, hMd⟩ := d.bounded
  refine ⟨M + 1, by linarith, fun n => ?_⟩
  calc ‖w n‖ = ‖(w n - d.eval n) + d.eval n‖ := by ring_nf
    _ ≤ ‖w n - d.eval n‖ + ‖d.eval n‖ := norm_add_le _ _
    _ ≤ 1 + M := by linarith [hd n, hMd n]
    _ = M + 1 := add_comm _ _

lemma IsNilsequence.bounded {w : ℕ → ℂ} (hw : IsNilsequence w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖w n‖ ≤ M := by
  rcases hw with ⟨s, hs⟩
  exact hs.bounded

/-! ### Standard probability spaces, factors, and connection to `RigidProducts` (332-P) -/

/-- A commuting triple `(A, B, C)` on a standard Borel probability space `(X, μ)`
(Sections 1.3 and 3–6), directly linked to `RigidProducts.System` from 332-P. -/
structure CommutingStandardTriple where
  X : Type
  [meas : MeasurableSpace X]
  [standard : StandardBorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  A : X ≃ᵐ X
  B : X ≃ᵐ X
  C : X ≃ᵐ X
  hA : MeasurePreserving A μ μ
  hB : MeasurePreserving B μ μ
  hC : MeasurePreserving C μ μ
  commAB : ∀ x, A (B x) = B (A x)
  commAC : ∀ x, A (C x) = C (A x)
  commBC : ∀ x, B (C x) = C (B x)

attribute [instance] CommutingStandardTriple.meas CommutingStandardTriple.standard
  CommutingStandardTriple.prob

/-- Forget the standard Borel hypothesis to view `T` as an arbitrary `CommutingTriple`. -/
def CommutingStandardTriple.toTriple (T : CommutingStandardTriple) : CommutingTriple where
  X := T.X
  μ := T.μ
  A := T.A
  B := T.B
  C := T.C
  hA := T.hA
  hB := T.hB
  hC := T.hC
  commAB := T.commAB
  commAC := T.commAC
  commBC := T.commBC

/-- Derived commuting automorphisms `T_AB = A ∘ B`, `D = A ∘ B⁻¹`, `E = C ∘ (A ∘ B)⁻¹`. -/
def CommutingStandardTriple.mapT (T : CommutingStandardTriple) : T.X ≃ᵐ T.X :=
  T.B.trans T.A

def CommutingStandardTriple.mapD (T : CommutingStandardTriple) : T.X ≃ᵐ T.X :=
  T.B.symm.trans T.A

def CommutingStandardTriple.mapE (T : CommutingStandardTriple) : T.X ≃ᵐ T.X :=
  T.mapT.symm.trans T.C

lemma CommutingStandardTriple.hT (T : CommutingStandardTriple) :
    MeasurePreserving T.mapT T.μ T.μ :=
  T.hA.comp T.hB

lemma CommutingStandardTriple.hD (T : CommutingStandardTriple) :
    MeasurePreserving T.mapD T.μ T.μ :=
  T.hA.comp (T.hB.symm T.B)

lemma CommutingStandardTriple.hE (T : CommutingStandardTriple) :
    MeasurePreserving T.mapE T.μ T.μ :=
  T.hC.comp (T.hT.symm T.mapT)

/-- View any invertible measure-preserving automorphism `G` on `T.X` as a
`RigidProducts.System` from our signed 332-P library. -/
def CommutingStandardTriple.sysOf (T : CommutingStandardTriple)
    (G : T.X ≃ᵐ T.X) (hG : MeasurePreserving G T.μ T.μ) : RigidProducts.System where
  Ω := T.X
  μ := T.μ
  T := G
  preserves := hG

def CommutingStandardTriple.sysA (T : CommutingStandardTriple) : RigidProducts.System :=
  T.sysOf T.A T.hA

def CommutingStandardTriple.sysB (T : CommutingStandardTriple) : RigidProducts.System :=
  T.sysOf T.B T.hB

def CommutingStandardTriple.sysC (T : CommutingStandardTriple) : RigidProducts.System :=
  T.sysOf T.C T.hC

def CommutingStandardTriple.sysD (T : CommutingStandardTriple) : RigidProducts.System :=
  T.sysOf T.mapD T.hD

def CommutingStandardTriple.sysE (T : CommutingStandardTriple) : RigidProducts.System :=
  T.sysOf T.mapE T.hE

/-- A finite commuting tuple `(A, B, S_1, ..., S_q)` on a standard probability space
(Section 3, Theorem 3.1 `sb:main`). -/
structure CommutingMultiSystem (q : ℕ) where
  X : Type
  [meas : MeasurableSpace X]
  [standard : StandardBorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  A : X ≃ᵐ X
  B : X ≃ᵐ X
  S : Fin q → (X ≃ᵐ X)
  hA : MeasurePreserving A μ μ
  hB : MeasurePreserving B μ μ
  hS : ∀ i, MeasurePreserving (S i) μ μ
  commAB : ∀ x, A (B x) = B (A x)
  commAS : ∀ i x, A (S i x) = S i (A x)
  commBS : ∀ i x, B (S i x) = S i (B x)
  commSS : ∀ i j x, S i (S j x) = S j (S i x)

attribute [instance] CommutingMultiSystem.meas CommutingMultiSystem.standard
  CommutingMultiSystem.prob

def CommutingMultiSystem.mapT {q : ℕ} (M : CommutingMultiSystem q) : M.X ≃ᵐ M.X :=
  M.B.trans M.A

def CommutingMultiSystem.mapD {q : ℕ} (M : CommutingMultiSystem q) : M.X ≃ᵐ M.X :=
  M.B.symm.trans M.A

def CommutingMultiSystem.mapE {q : ℕ} (M : CommutingMultiSystem q) (i : Fin q) : M.X ≃ᵐ M.X :=
  M.mapT.symm.trans (M.S i)

/-- Embed a single triple `(A, B, C)` as a `CommutingMultiSystem 1` with `S 0 = C`. -/
def CommutingStandardTriple.toMulti1 (T : CommutingStandardTriple) : CommutingMultiSystem 1 where
  X := T.X
  μ := T.μ
  A := T.A
  B := T.B
  S := fun _ => T.C
  hA := T.hA
  hB := T.hB
  hS := fun _ => T.hC
  commAB := T.commAB
  commAS := fun _ => T.commAC
  commBS := fun _ => T.commBC
  commSS := fun _ _ _ => rfl

/-! ### Invariant factors, joint pure point factor, box factors, and distal towers -/

/-- A sub-`σ`-algebra `m ≤ m₀` invariant under a family of measurable equivalences
and their inverses (Section 1.3). -/
def IsInvariantSubSigma {X : Type*} (m₀ : MeasurableSpace X)
    (maps : Set (@MeasurableEquiv X X m₀ m₀)) (m : MeasurableSpace X) : Prop :=
  m ≤ m₀ ∧ ∀ G ∈ maps, ∀ s, MeasurableSet[m] s →
    MeasurableSet[m] ((@MeasurableEquiv.toEquiv X X m₀ m₀ G) ⁻¹' s) ∧
    MeasurableSet[m] ((@MeasurableEquiv.toEquiv X X m₀ m₀ G).symm ⁻¹' s)

/-- The invariant sub-`σ`-algebra `ℐ(G)` of strictly `G`-invariant measurable sets. -/
def invariantSigma {X : Type*} [m₀ : MeasurableSpace X] (G : X ≃ᵐ X) : MeasurableSpace X where
  MeasurableSet' s := MeasurableSet[m₀] s ∧ G ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by rw [Set.preimage_compl, hs.2]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion (fun i => (hf i).1), by
    rw [Set.preimage_iUnion]; congr 1; funext i; exact (hf i).2⟩

lemma invariantSigma_le {X : Type*} [m₀ : MeasurableSpace X] (G : X ≃ᵐ X) :
    invariantSigma G ≤ m₀ := fun _ hs => hs.1

/-- A bounded measurable function `u` is a joint eigenfunction of `D` and `E`
with constant eigenvalues `α, β` (Sections 1.3 and 3). -/
def IsJointEigenfn {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D E : X ≃ᵐ X) (u : X → ℂ) : Prop :=
  BoundedMeasurable u ∧
  ∃ α β : ℂ, (∀ᵐ x ∂μ, u (D x) = α * u x) ∧ (∀ᵐ x ∂μ, u (E x) = β * u x)

/-- The joint pure point factor `𝒴` of `D` and `E`: the sub-`σ`-algebra generated
by all bounded joint eigenfunctions of `D` and `E` (Sections 1.3 and 3). -/
def jointPurePointFactor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D E : X ≃ᵐ X) : MeasurableSpace X :=
  ⨆ (u : { f : X → ℂ // IsJointEigenfn μ D E f }), MeasurableSpace.comap u.1 inferInstance

/-- The pure point factor of a single map `D` (Lemma 3.2 `sb:weighted`). -/
def purePointFactor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : X ≃ᵐ X) : MeasurableSpace X :=
  jointPurePointFactor μ D (MeasurableEquiv.refl X)

/-- Host's box seminorm `‖u‖_{G_1, …, G_m}` (Section 1.3, lines 234–243),
defined inductively by the `L²` norm of the conditional expectation onto `ℐ(G_1)`
and Cesàro limits of shifted multiplicative derivatives. -/
def boxSeminormPow {X : Type*} [m₀ : MeasurableSpace X] (μ : Measure X) :
    List (X ≃ᵐ X) → (X → ℂ) → ℝ
  | [], _ => 0
  | [G], u => ∫ x, ‖(μ[u | invariantSigma G]) x‖ ^ 2 ∂μ
  | G :: rest, u =>
      limUnder atTop (fun H : ℕ =>
        (H : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 H,
          boxSeminormPow μ rest (fun x => u (G^[n] x) * star (u x)))

/-- The box factor `𝒵_{G_1, …, G_m}`: the sub-`σ`-algebra generated by bounded
measurable functions orthogonal to every bounded function of zero box seminorm
(Section 1.3, lines 240–243). -/
def boxFactor {X : Type*} [m₀ : MeasurableSpace X] (μ : Measure X)
    (Gs : List (X ≃ᵐ X)) : MeasurableSpace X :=
  ⨆ (v : { f : X → ℂ // BoundedMeasurable f ∧
      ∀ u : X → ℂ, BoundedMeasurable u → boxSeminormPow μ Gs u = 0 →
        ∫ x, f x * star (u x) ∂μ = 0 }),
    MeasurableSpace.comap v.1 inferInstance

/-- A list `[A ∘ S⁻¹, B ∘ S⁻¹, S, ..., S]` with `r` copies of `S` for `𝒞_i`. -/
def boxDirections {X : Type*} [MeasurableSpace X] (A B S : X ≃ᵐ X) (r : ℕ) : List (X ≃ᵐ X) :=
  (S.symm.trans A) :: (S.symm.trans B) :: List.replicate r S

/-- The factor `𝒞 = ⋁_{r ≥ 1} 𝒵_{A S⁻¹, B S⁻¹, S^{[r]}}` (Section 3). -/
def directionalBoxFactor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B S : X ≃ᵐ X) : MeasurableSpace X :=
  ⨆ (r : ℕ) (_ : 1 ≤ r), boxFactor μ (boxDirections A B S r)

/-- A finite-rank `C`-invariant module over a sub-`σ`-algebra `F₁` inside `L²(μ)`:
spanned over bounded `F₁`-measurable scalars by finitely many bounded `F₂`-measurable
functions whose `C`-translates lie in the same `F₁`-linear span. -/
def IsFiniteRankModuleOver {X : Type*} [m₀ : MeasurableSpace X] (μ : Measure X)
    (C : X ≃ᵐ X) (F₁ F₂ : MeasurableSpace X) (M : Set (X → ℂ)) : Prop :=
  ∃ (k : ℕ) (φ : Fin k → X → ℂ),
    (∀ i, Measurable[F₂] (φ i) ∧ @BoundedMeasurable X m₀ (φ i)) ∧
    (∀ f ∈ M, ∃ c : Fin k → X → ℂ,
      (∀ i, Measurable[F₁] (c i) ∧ @BoundedMeasurable X m₀ (c i)) ∧
      ∀ᵐ x ∂μ, f x = ∑ i, c i x * φ i x) ∧
    (∀ i, ∃ c : Fin k → X → ℂ,
      (∀ j, Measurable[F₁] (c j) ∧ @BoundedMeasurable X m₀ (c j)) ∧
      ∀ᵐ x ∂μ, φ i (C x) = ∑ j, c j x * φ j x)

/-- Relatively compact extension `F₂ ≥ F₁` for `C` (Section 1.3): `L²(F₂)` is
approximated in `L²` by finite-rank `C`-invariant modules over `F₁`. -/
def IsRelCompactExt {X : Type*} [m₀ : MeasurableSpace X] (μ : Measure X)
    (C : X ≃ᵐ X) (F₁ F₂ : MeasurableSpace X) : Prop :=
  F₁ ≤ F₂ ∧ F₂ ≤ m₀ ∧
  ∀ f : X → ℂ, Measurable[F₂] f → @BoundedMeasurable X m₀ f →
    ∀ ε : ℝ, 0 < ε → ∃ M : Set (X → ℂ), @IsFiniteRankModuleOver X m₀ μ C F₁ F₂ M ∧
      ∃ g ∈ M, ∫ x, ‖f x - g x‖ ^ 2 ∂μ < ε ^ 2

/-- Transfinite tower of relatively compact extensions for `C` above `F₀`,
closed under joins at limit stages (Section 1.3). -/
inductive IsDistalTowerOver {X : Type*} (m₀ : MeasurableSpace X) (μ : @Measure X m₀)
    (C : @MeasurableEquiv X X m₀ m₀) (F₀ : MeasurableSpace X) : MeasurableSpace X → Prop
  | base : IsDistalTowerOver m₀ μ C F₀ F₀
  | compact {F₁ F₂} : IsDistalTowerOver m₀ μ C F₀ F₁ → @IsRelCompactExt X m₀ μ C F₁ F₂ →
      IsDistalTowerOver m₀ μ C F₀ F₂
  | join {ι : Type} (Fs : ι → MeasurableSpace X) :
      (∀ i, IsDistalTowerOver m₀ μ C F₀ (Fs i)) →
      IsDistalTowerOver m₀ μ C F₀ (⨆ i, Fs i)

/-- The maximal `C`-distal extension of `F₀` inside `(X, m₀, μ)` (Section 1.3). -/
def maxDistalExt {X : Type*} [m₀ : MeasurableSpace X] (μ : @Measure X m₀)
    (C : @MeasurableEquiv X X m₀ m₀) (F₀ : MeasurableSpace X) : MeasurableSpace X :=
  sSup { F : MeasurableSpace X | IsDistalTowerOver m₀ μ C F₀ F }

/-! ### Mild mixing, weak mixing, rigid functions, and conditional returns (Sections 1.3, 4–6) -/

/-- A function `v ∈ L²(μ)` is rigid for `G` if `v ∘ G^{m_i} → v` in `L²(μ)`
for some sequence `m_i → +∞` (Section 1.3, lines 279–282). -/
def IsRigidFn {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : X ≃ᵐ X) (v : X → ℂ) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
    Tendsto (fun i => ∫ x, ‖v (G^[m i] x) - v x‖ ^ 2 ∂μ) atTop (𝓝 0)

/-- Conditional return conditions (4.1)–(4.2) of Section 4 for a bounded observable `h`
over an invariant factor `Y` realized by `π : X → Y` with conditional measures `μ_y`
and base action `S` of `C`. -/
structure ConditionalReturnData (T : CommutingStandardTriple)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : T.X → Y) (S : Y ≃ᵐ Y) (μ_y : Y → Measure T.X)
    (h : T.X → ℂ) where
  hπ : MeasurePreserving π T.μ ν
  hS : MeasurePreserving S ν ν
  intertwine : ∀ᵐ x ∂T.μ, π (T.C x) = S (π x)
  prob_y : ∀ y, IsProbabilityMeasure (μ_y y)
  disint : ∀ E : Set T.X, MeasurableSet E →
    T.μ E = ∫⁻ y, μ_y y E ∂ν
  /-- Random positive integer times `n_j(y, u)` with `y ~ ν` and independent `u ~ Unif[0, 1]`. -/
  times : ℕ → Y → ℝ → ℕ
  times_pos : ∀ j y u, 1 ≤ times j y u
  times_meas : ∀ j, Measurable (fun p : Y × ℝ => times j p.1 p.2)
  /-- (4.1a) `n_j → ∞` in probability. -/
  times_tendsto_prob : ∀ M : ℕ,
    Tendsto (fun j =>
      (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        { p : Y × ℝ | times j p.1 p.2 ≤ M }) atTop (𝓝 0)
  /-- (4.1b) `S^{n_j(y, u)} y` has law `ν` for every `j`. -/
  times_preserve_law : ∀ j,
    (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
      (fun p : Y × ℝ => S^[times j p.1 p.2] p.1) = ν
  /-- (4.2) Conditional approximation in mean square by a finite list of bounded functions. -/
  finite_list_approx : ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (hm : 0 < m) (H : Fin m → T.X → ℂ),
      (∀ i, BoundedMeasurable (H i)) ∧
      ∃ δ : ℝ, δ < ε ^ 2 ∧
      ∀ j : ℕ,
        ∫ p : Y × ℝ,
          (Finset.univ.image (fun i : Fin m =>
            ∫ x, ‖h (T.C^[times j p.1 p.2] x) - H i x‖ ^ 2 ∂(μ_y p.1))).min'
            (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
          ∂(ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) ≤ δ

end ThreeCommuting
