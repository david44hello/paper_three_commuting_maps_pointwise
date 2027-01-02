-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

section

/-- An invertible measure-preserving transformation on a standard probability space. -/
structure System where
  Ω : Type
  [meas : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  T : Ω ≃ᵐ Ω
  preserves : MeasurePreserving T μ μ

attribute [instance] System.meas System.standard System.prob

abbrev System.H (X : System) := Lp ℂ 2 X.μ

def System.U (X : System) : X.H ≃ₗᵢ[ℂ] X.H :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ X.T X.preserves) (by
    intro f
    have hi := X.preserves.symm X.T
    refine ⟨Lp.compMeasurePreserving X.T.symm hi f, ?_⟩
    change Lp.compMeasurePreserving X.T X.preserves
      (Lp.compMeasurePreserving X.T.symm hi f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp)

def System.consts (X : System) : Submodule ℂ X.H :=
  LinearMap.range (Lp.constₗ 2 X.μ ℂ)

/-- All times are nonnegative integers. Convergence to infinity permits only finitely many zero terms. -/
abbrev Times := ℕ → ℕ

def Rigid (X : System) (n : Times) (f : X.H) : Prop :=
  Tendsto (fun j => (X.U ^ n j) f) atTop (𝓝 f)

def TrivialAt (X : System) (n : Times) : Prop :=
  ∀ f : X.H, Rigid X n f → f ∈ X.consts

def Mild (X : System) : Prop := ∀ n : Times, Tendsto n atTop atTop → TrivialAt X n

def ErgodicL2 (X : System) : Prop := ∀ f : X.H, X.U f = f → f ∈ X.consts

def Eigenvectors (X : System) : Set X.H := {f | ∃ z : ℂ, X.U f = z • f}

/-- Weak mixing expressed by the eigenfunction criterion. -/
def Weak (X : System) : Prop := ∀ f ∈ Eigenvectors X, f ∈ X.consts

def Pure (X : System) : Submodule ℂ X.H :=
  (Submodule.span ℂ (Eigenvectors X)).topologicalClosure

/-- A measurable map from X to B that pushes the measure forward to the base
and intertwines the dynamics almost everywhere. -/
structure Factor (X B : System) where
  π : X.Ω → B.Ω
  law : MeasurePreserving π X.μ B.μ
  intertwines : π ∘ X.T =ᵐ[X.μ] B.T ∘ π

def Factor.pull {X B : System} (p : Factor X B) : B.H →ₗᵢ[ℂ] X.H :=
  Lp.compMeasurePreservingₗᵢ ℂ p.π p.law

/-- Conditional probabilities over the factor, specified by the rectangle identity. -/
structure Extension (B : System) where
  X : System
  base : Factor X B
  law : B.Ω → Measure X.Ω
  [prob : ∀ b, IsProbabilityMeasure (law b)]
  measurable : ∀ A, MeasurableSet A → Measurable (fun b => law b A)
  disintegration : ∀ A D, MeasurableSet A → MeasurableSet D →
    X.μ (A ∩ base.π ⁻¹' D) = ∫⁻ b in D, law b A ∂B.μ

attribute [instance] Extension.prob

/-- Coordinate maps with relatively independent conditional laws and no extra variables. -/
structure Product {B : System} {ι : Type} (X : ι → Extension B) where
  total : Extension B
  coord : ∀ i, Factor total.X (X i).X
  common : ∀ i, (X i).base.π ∘ (coord i).π =ᵐ[total.X.μ] total.base.π
  joint : ∀ᵐ b ∂B.μ, (total.law b).map (fun x i => (coord i).π x) =
    Measure.infinitePi (fun i => (X i).law b)
  generates : ∃ r : (∀ i, (X i).X.Ω) → total.X.Ω, Measurable r ∧
    ∀ᵐ x ∂total.X.μ, r (fun i => (coord i).π x) = x

structure Pair {B : System} (X Y : Extension B) where
  total : Extension B
  left : Factor total.X X.X
  right : Factor total.X Y.X
  left_base : X.base.π ∘ left.π =ᵐ[total.X.μ] total.base.π
  right_base : Y.base.π ∘ right.π =ᵐ[total.X.μ] total.base.π
  joint : ∀ᵐ b ∂B.μ, (total.law b).map (fun x => (left.π x, right.π x)) =
    (X.law b).prod (Y.law b)
  generates : ∃ r : X.X.Ω × Y.X.Ω → total.X.Ω, Measurable r ∧
    ∀ᵐ x ∂total.X.μ, r (left.π x, right.π x) = x

def NoNew {B : System} (X : Extension B) : Prop :=
  ∀ (Y : Extension B) (p : Pair X Y) (n : Times), Tendsto n atTop atTop →
    ∀ f, Rigid p.total.X n f ↔ ∃ g, Rigid Y.X n g ∧ p.right.pull g = f

end

section

/-- Return to the same vector along a common sequence defines a scalar subspace. -/
def returning (Y : System) (n : Times) : Submodule ℂ Y.H where
  carrier := {f | Rigid Y n f}
  zero_mem' := by simp [Rigid]
  add_mem' := by
    intro x y hx hy
    change Rigid Y n x at hx
    change Rigid Y n y at hy
    simpa only [Set.mem_ofPred_eq, Rigid, map_add] using Tendsto.add hx hy
  smul_mem' := by
    intro z x hx
    change Rigid Y n x at hx
    simpa only [Set.mem_ofPred_eq, Rigid, map_smul] using Tendsto.const_smul hx z

/-- Abstract L² section and norm data. For an extension we also identify the
measures with its disintegration. Section identities hold almost everywhere for each input. -/
structure View (X Y : System) where
  ν : X.Ω → Measure Y.Ω
  size : Y.H → X.H
  norm_size : ∀ f, ‖size f‖ = ‖f‖
  dist_size : ∀ f g, dist (size f) (size g) ≤ dist f g
  equiv_size : ∀ f, size (Y.U f) = X.U (size f)
  part : ∀ x, Y.H → Lp ℂ 2 (ν x)
  represent : ∀ f : Y.H, ∀ᵐ x ∂X.μ, part x f =ᵐ[ν x] f
  part_size : ∀ f, ∀ᵐ x ∂X.μ, ‖part x f‖ = ‖size f x‖
  part_add : ∀ f g, ∀ᵐ x ∂X.μ, part x (f + g) = part x f + part x g
  part_smul : ∀ (z : ℂ) f, ∀ᵐ x ∂X.μ, part x (z • f) = z • part x f

def Stable (Y : System) (M : Submodule ℂ Y.H) : Prop :=
  M.map Y.U.toLinearEquiv.toLinearMap = M

def ScalarBlock (Y : System) (n : Times) (v : Y.H) : Prop :=
  ∃ S : Submodule ℂ Y.H, FiniteDimensional ℂ S ∧
    (∀ w ∈ S, Y.U w ∈ S) ∧ S ≤ returning Y n ∧ v ∈ S

end

section

variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Closed span of elementary tensors over a common base. Only integrable
squares enter this definition, even for unbounded sections. -/
def tensor [Fintype ι] (p : Product X) (M : ∀ i, Submodule ℂ (X i).X.H) :
    Submodule ℂ p.total.X.H :=
  (Submodule.span ℂ {v : p.total.X.H | ∃ f : ∀ i, (X i).X.H, (∀ i, f i ∈ M i) ∧
    ∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)}).topologicalClosure

/-- A finite subproduct including the base. -/
structure Window (p : Product X) where
  m : ℕ
  pos : 0 < m
  idx : Fin m ↪ ι
  small : Product (fun i => X (idx i))
  project : Factor p.total.X small.total.X
  base : small.total.base.π ∘ project.π =ᵐ[p.total.X.μ] p.total.base.π
  coordinates : ∀ i, (small.coord i).π ∘ project.π =ᵐ[p.total.X.μ] (p.coord (idx i)).π

end

abbrev Image {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : E →L[ℂ] E) := LinearMap.range L.toLinearMap

end RigidProducts

namespace RigidProducts.System
variable (B : System)

def idFactor : Factor B B where
  π := id
  law := MeasurePreserving.id B.μ
  intertwines := .rfl

/-- Over the identity factor the conditional law at each point is its Dirac mass. -/
def idExtension : Extension B where
  X := B
  base := B.idFactor
  law := Measure.dirac
  measurable A hA := by
    simp only [Measure.dirac_apply' _ hA]
    exact measurable_const.indicator hA
  disintegration A D hA _ := by
    change B.μ (A ∩ D) = ∫⁻ b in D, Measure.dirac b A ∂B.μ
    simp only [Measure.dirac_apply' _ hA, lintegral_indicator_one hA, Measure.restrict_apply hA]

end RigidProducts.System

namespace RigidProducts.Skew

abbrev haar : Measure UnitAddCircle := AddCircle.haarAddCircle

end RigidProducts.Skew

namespace RigidProducts.Joining

/-- The alphabet has Haar probability measure, since the circle has period one. -/
def haar : Measure UnitAddCircle := volume

instance haar_isAddHaarMeasure : Measure.IsAddHaarMeasure haar := by
  unfold haar
  infer_instance

instance haar_isProbabilityMeasure : IsProbabilityMeasure haar :=
  ⟨UnitAddCircle.measure_univ⟩

abbrev Path := ℤ → UnitAddCircle

/-- The law of the entire two-sided i.i.d. sequence. -/
def bernoulli : Measure Path := Measure.infinitePi (fun _ : ℤ => haar)

instance bernoulli_isProbabilityMeasure : IsProbabilityMeasure bernoulli := by
  unfold bernoulli
  infer_instance

/-- The invertible left shift on the two-sided path space. -/
def shift : Path ≃ᵐ Path :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℤ => UnitAddCircle) (Equiv.addRight 1)).symm

/-- The sole observation used by the factor map. -/
def difference (p : Path × Path) : UnitAddCircle := p.2 0 - p.1 0

end RigidProducts.Joining


open scoped ComplexConjugate
namespace RigidProducts

variable {B : System} {X : Extension B}

/-- Sections in the range take values in subspaces of dimension at most d on almost every fibre. -/
def Extension.RankBound (X : Extension B) (M : Submodule ℂ X.X.H) (d : ℕ) : Prop :=
  ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (X.law b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
      ∀ f ∈ M, ∀ᵐ b ∂B.μ, ∃ v ∈ S b, v =ᵐ[X.law b] f

/-- The full space of sections of a countably generated field of uniformly
bounded finite dimension, invariant under pullback in both directions. -/
def Extension.FiniteModule (X : Extension B) (M : Submodule ℂ X.X.H) : Prop :=
  Stable X.X M ∧ ∃ d : ℕ, ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (X.law b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
    (∀ f, f ∈ M ↔ ∀ᵐ b ∂B.μ, ∃ v ∈ S b, v =ᵐ[X.law b] f) ∧
    ∃ A : Set X.X.H, A.Countable ∧ A ⊆ (M : Set X.X.H) ∧
      ∀ᵐ b ∂B.μ, S b = Submodule.span ℂ {v : Lp ℂ 2 (X.law b) | ∃ f ∈ A, v =ᵐ[X.law b] f}

/-- Matrix coefficients of an integral operator on the relative square. -/
def Pair.Represents (s : Pair X X) (k : s.total.X.H) (T : X.X.H →L[ℂ] X.X.H) : Prop :=
  ∀ h f : X.X.H, ⟪h, T f⟫_ℂ =
    ∫ z, conj (s.left.pull h z) * k z * s.right.pull f z ∂s.total.X.μ

/-- The complex span of returning kernels whose operators satisfy LT = L. -/
def Pair.domain (s : Pair X X) (n : Times) (T : X.X.H →L[ℂ] X.X.H) :=
  Submodule.span ℂ {k : s.total.X.H | Rigid s.total.X n k ∧
    ∃ L : X.X.H →L[ℂ] X.X.H, s.Represents k L ∧ L.comp T = L}

section
variable {ι : Type} {Y : ι → Extension B}

/-- A rigid scalar block with finite tensor support in invariant finite-rank modules. -/
def Product.Approximant (p : Product Y) (n : Times) (v : p.total.X.H) : Prop :=
  ScalarBlock p.total.X n v ∧ ∃ w : Window p, ∃ u, w.project.pull u = v ∧
    ScalarBlock w.small.total.X n u ∧
    ∃ M : ∀ i, Submodule ℂ (Y (w.idx i)).X.H,
      (∀ i, (Y (w.idx i)).FiniteModule (M i)) ∧ u ∈ tensor w.small M
end

end RigidProducts
