-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Registry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace


namespace RigidProducts

section
variable {X Y : System}

/-- The sections lie in a field of subspaces of dimension at most d. -/
def View.Fits (V : View X Y) (M : Submodule ℂ Y.H) (d : ℕ) : Prop :=
  ∃ S : ∀ x, Submodule ℂ (Lp ℂ 2 (V.ν x)),
    (∀ᵐ x ∂X.μ, FiniteDimensional ℂ (S x) ∧ Module.finrank ℂ (S x) ≤ d) ∧
    ∀ f ∈ M, ∀ᵐ x ∂X.μ, V.part x f ∈ S x

/-- The full space of sections in a field, invariant under the pullback. -/
def View.FiniteModule (V : View X Y) (M : Submodule ℂ Y.H) : Prop :=
  Stable Y M ∧ ∃ d : ℕ, ∃ S : ∀ x, Submodule ℂ (Lp ℂ 2 (V.ν x)),
    (∀ᵐ x ∂X.μ, FiniteDimensional ℂ (S x) ∧ Module.finrank ℂ (S x) ≤ d) ∧
    ∀ f, f ∈ M ↔ ∀ᵐ x ∂X.μ, V.part x f ∈ S x

end

section
variable {B : System} {ι : Type} {X : ι → Extension B}

def Product.Good [Fintype ι] (p : Product X) (V : ∀ i, View B (X i).X)
    (n : Times) (v : p.total.X.H) : Prop :=
  ScalarBlock p.total.X n v ∧ ∃ M : ∀ i, Submodule ℂ (X i).X.H,
    (∀ i, (V i).FiniteModule (M i)) ∧ v ∈ tensor p M

def Product.Cylinder (p : Product X) (V : ∀ i, View B (X i).X) (n : Times)
    (v : p.total.X.H) : Prop :=
  ScalarBlock p.total.X n v ∧ ∃ w : Window p, ∃ u,
    w.small.Good (fun i => V (w.idx i)) n u ∧ w.project.pull u = v

end

section

variable {B : System} {X : Extension B} {s : Pair X X}

def Uniform {Y : System} (V : View B Y) (f : Y.H) (c : ℝ) : Prop :=
  ∀ᵐ b ∂B.μ, ‖V.part b f‖ ≤ c

def BoundedField {Y : System} (V : View B Y) (f : Y.H) : Prop :=
  ∃ c, Uniform V f c

/-- Direct integral data for sections and kernels. The operator on global L²
is used only for fields with essentially bounded Hilbert–Schmidt norm. -/
structure Kernels {B : System} {X : Extension B} (s : Pair X X) where
  sec : View B X.X
  sec_law : sec.ν = X.law
  hs : View B s.total.X
  hs_law : hs.ν = s.total.law
  rows : View X.X s.total.X
  row_prob : ∀ x, IsProbabilityMeasure (rows.ν x)
  row_meas : Measurable rows.ν
  row_law : ∀ A D, MeasurableSet A → MeasurableSet D →
    s.total.X.μ (A ∩ s.left.π ⁻¹' D) = ∫⁻ x in D, rows.ν x A ∂X.X.μ
  op : s.total.X.H → (X.X.H →L[ℂ] X.X.H)
  right : s.total.X.H → (s.total.X.H →L[ℂ] s.total.X.H)
  left : s.total.X.H → (s.total.X.H →L[ℂ] s.total.X.H)
  adj : s.total.X.H → s.total.X.H
  singular : ℕ → s.total.X.H → B.H

def Kernels.Proj (D : Kernels s) (P : s.total.X.H) (d : ℕ) : Prop :=
  BoundedField D.hs P ∧ D.adj P = P ∧ D.right P P = P ∧ D.sec.Fits (Image (D.op P)) d

def Kernels.J (D : Kernels s) (n : Times) (P : s.total.X.H) : Submodule ℂ s.total.X.H :=
  returning s.total.X n ⊓ LinearMap.ker ((D.right P).toLinearMap - LinearMap.id)

/-- The row integral formula for the operator and the right marginal of its rows. -/
structure KernelFormula {B : System} {X : Extension B} {s : Pair X X} (D : Kernels s) : Prop where
  op_apply : ∀ k, BoundedField D.hs k → ∀ f : X.X.H, ∀ᵐ x ∂X.X.μ,
    D.op k f x = ∫ y, k y * f (s.right.π y) ∂(D.rows.ν x)
  right_map : ∀ᵐ x ∂X.X.μ, (D.rows.ν x).map s.right.π = X.law (X.base.π x)
  ae_rows : ∀ {p : s.total.X.Ω → Prop}, (∀ᵐ y ∂s.total.X.μ, p y) →
    ∀ᵐ x ∂X.X.μ, ∀ᵐ y ∂D.rows.ν x, p y

/-- A family of fibre operators representing the kernel and its ordered
approximation numbers, with the operator norm bounded by the kernel norm. -/
structure SingularModel (D : Kernels s) : Prop where
  realise : ∃ F : ∀ b, s.total.X.H → Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b),
    (∀ k l, ∀ᵐ b ∂B.μ, ‖F b k - F b l‖ ≤ ‖D.hs.part b (k-l)‖) ∧
    (∀ (j : ℕ) k, ∀ᵐ b ∂B.μ, D.singular j k b =
      (Metric.infDist (F b k) {R : Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b) | R.toLinearMap.rank ≤ j} : ℝ)) ∧
    ∀ k, BoundedField D.hs k → ∀ f : X.X.H, ∀ᵐ b ∂B.μ,
      D.sec.part b (D.op k f) = F b k (D.sec.part b f)

def AdjointFormula (D : Kernels s) : Prop :=
  ∀ k : s.total.X.H, ∀ᵐ z ∂s.total.X.μ,
    D.adj k z = star (k (s.generates.choose (s.right.π z, s.left.π z)))

/-- Standard multiplication and transport identities in a measurable Hilbert
bundle. All equations are at the level of equivalence classes modulo null sets. -/
structure OperatorLaws (D : Kernels s) : Prop where
  faith : ∀ k l, BoundedField D.hs k → BoundedField D.hs l → D.op k = D.op l → k = l
  formula : KernelFormula D
  estimate : ∀ k c, Uniform D.hs k c →
    ‖D.op k‖ ≤ c ∧ ‖D.left k‖ ≤ c ∧ ‖D.right k‖ ≤ c
  mul : ∀ k l, BoundedField D.hs k → BoundedField D.hs l →
    D.left k l = D.right l k ∧ D.op (D.right l k) = D.op k * D.op l
  prod_bound : ∀ k l, BoundedField D.hs k → BoundedField D.hs l →
    BoundedField D.hs (D.right l k)
  transpose : AdjointFormula D
  singular : SingularModel D
  adj_op : ∀ k, BoundedField D.hs k → D.op (D.adj k) = (D.op k).adjoint

end

end RigidProducts

namespace RigidProducts.GeneralSpectral
variable {B Y : System}

abbrev Fibre (W : View B Y) (b : B.Ω) := Lp ℂ 2 (W.ν b)

abbrev Slot := ℕ × Bool

def padded (d : ℕ → ℝ) (i : Slot) : ℝ := if i.2 then d i.1 else 0

structure MeasurableFrame (W : View B Y) where
  vec : ∀ b, Slot → Fibre W b
  measurable : ∀ i, ∃ u : Y.H, ∀ᵐ b ∂B.μ, W.part b u = vec b i
  orthonormal : ∀ᵐ b ∂B.μ, Orthonormal ℂ (fun i : {i // vec b i ≠ 0} => vec b i)
  total : ∀ᵐ b ∂B.μ, Dense (Submodule.span ℂ (Set.range (vec b)) : Set (Fibre W b))

def number {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (j : ℕ) : ℝ :=
  Metric.infDist T {R : E →L[ℂ] E | R.toLinearMap.rank ≤ j}

structure PositiveCompact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : Prop where
  symmetric : T.toLinearMap.IsSymmetric
  positive : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re
  compact : IsCompactOperator T

def SingleFieldSpectralTheorem (W : View B Y) : Prop :=
  ∀ T : ∀ b, Fibre W b →L[ℂ] Fibre W b,
    (∀ u : Y.H, ∃ v : Y.H, ∀ᵐ b ∂B.μ, W.part b v = T b (W.part b u)) →
    (∀ᵐ b ∂B.μ, PositiveCompact (T b)) →
    ∃ E : MeasurableFrame W, ∀ᵐ b ∂B.μ,
      (∀ i, T b (E.vec b i) = (padded (number (T b)) i : ℂ) • E.vec b i) ∧
      ∀ j, number (T b) j ≠ 0 → E.vec b (j, true) ≠ 0

end RigidProducts.GeneralSpectral

namespace RigidProducts

/-- The relative square of one coordinate, with the usual kernel calculus. -/
structure Coordinate {B : System} (X : Extension B) where
  square : Pair X X
  D : Kernels square
  ops : OperatorLaws D
  spectral : GeneralSpectral.SingleFieldSpectralTheorem D.sec

end RigidProducts

namespace RigidProducts

section

variable {B : System} {X : Extension B} {s : Pair X X}

/-- The image sections of a bounded projection lie in a field on which finite
orthonormal families satisfy Bessel's inequality, with equality for a basis. -/
def ProjectionFrame (D : Kernels s) : Prop :=
  ∀ P, BoundedField D.hs P → D.adj P = P → D.right P P = P →
    ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (D.sec.ν b)),
      (∀ f ∈ Image (D.op P), ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b) ∧
      ∀ᵐ b ∂B.μ, ∀ (m : ℕ) (v : Fin m → ↥(S b)), Orthonormal ℂ v →
        (∑ i, ‖v i‖ ^ 2) ≤ ‖D.hs.part b P‖ ^ 2 ∧
        (Submodule.span ℂ (Set.range v) = ⊤ →
          (∑ i, ‖v i‖ ^ 2) = ‖D.hs.part b P‖ ^ 2)

end

section

variable {B : System} {X Z : Extension B} {C : Coordinate X}

abbrev Coordinate.K (C : Coordinate X) := C.square.total.X.H

def Coordinate.spectrum (C : Coordinate X) (k : C.K) (j : ℕ) : ℝ :=
  ‖C.D.singular j k‖

def Coordinate.Homogeneous (C : Coordinate X) (k : C.K) : Prop :=
  ∀ j, C.D.singular j k ∈ B.consts

/-- The two operations are the cross product of rectangular kernels and the
action of a square kernel on one coordinate. The laws appear below. -/
structure Axis {B : System} {X Z : Extension B} (C : Coordinate X) (V : View B Z.X) where
  cross : Z.X.H → Z.X.H → C.K
  act : C.K → (Z.X.H →L[ℂ] Z.X.H)

variable {V : View B Z.X}

def Axis.gram (a : Axis C V) (f : Z.X.H) := a.cross f f

end

section

def mark (δ t : ℝ) : ℝ := if δ < t then 1 else 0

end

section

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- Conditional Hilbert–Schmidt bounds. Each exceptional set may depend on the inputs. -/
structure FibreEstimates (a : Axis C V) : Prop where
  cross : ∀ f g, BoundedField V g →
    ∀ᵐ b ∂B.μ, ‖C.D.hs.part b (a.cross f g)‖ ≤ ‖V.part b f‖ * ‖V.part b g‖
  act : ∀ P Q v, BoundedField C.D.hs P → BoundedField C.D.hs Q →
    ∀ᵐ b ∂B.μ, ‖V.part b (a.act P v - a.act Q v)‖ ≤ ‖C.D.hs.part b (P - Q)‖ * ‖V.part b v‖

/-- Tensoring with the identity preserves adjoints and products of bounded kernels. -/
structure ActionRepresentation (a : Axis C V) : Prop where
  adj : ∀ P, BoundedField C.D.hs P →
    a.act (C.D.adj P) = ContinuousLinearMap.adjoint (a.act P)
  mul : ∀ P Q, BoundedField C.D.hs P → BoundedField C.D.hs Q →
    a.act (C.D.right Q P) = (a.act P).comp (a.act Q)

end

section

variable {B : System} {A Y : Extension B}

/-- Only the left coordinate needs a field of kernels. The right factor is
an arbitrary square-integrable section and is unchanged by the action. -/
structure PairAction (p : Pair A Y) (C : Coordinate A)
    (V : View B p.total.X) (axis : Axis C V) : Prop where
  on_pure : ∀ P d, C.D.Proj P d → ∀ f : A.X.H, BoundedField C.D.sec f →
    ∀ (g : Y.X.H) (v : p.total.X.H),
    (∀ᵐ x ∂p.total.X.μ, v x = f (p.left.π x) * g (p.right.π x)) →
    ∀ᵐ x ∂p.total.X.μ, axis.act P v x = C.D.op P f (p.left.π x) * g (p.right.π x)

end

section

variable {B : System} {ι : Type} {X : ι → Extension B}

/-- A projection acts on an elementary tensor by replacing just its own coordinate. -/
structure ElementaryAction [Fintype ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (V : View B p.total.X) (axis : ∀ i, Axis (C i) V) : Prop where
  on_pure : ∀ [DecidableEq ι] (i : ι) (P : (C i).K) (d : ℕ), (C i).D.Proj P d →
    ∀ f : ∀ j, (X j).X.H, (∀ j, BoundedField (C j).D.sec (f j)) →
    ∀ v : p.total.X.H, (∀ᵐ x ∂p.total.X.μ, v x = ∏ j, f j ((p.coord j).π x)) →
    ∀ᵐ x ∂p.total.X.μ, (axis i).act P v x =
      ∏ j, (Function.update f i ((C i).D.op P (f i))) j ((p.coord j).π x)

end

namespace GeneralSpectral
variable {B Y : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

abbrev field (C : Coordinate X) (k : C.K) (b : B.Ω) :=
  C.ops.singular.realise.choose b k

def PositiveField (C : Coordinate X) (k : C.K) : Prop :=
  BoundedField C.D.hs k ∧ ∀ᵐ b ∂B.μ, PositiveCompact (field C k b)

def HilbertSchmidtEntries (C : Coordinate X) : Prop :=
  ∀ (E F : MeasurableFrame C.D.sec) (σ : ℕ ≃ Slot × Slot),
    ∃ Φ : C.K →ₗ[ℂ] (ℕ → B.H),
      (∀ k, HasSum (fun j => ‖Φ k j‖^2) (‖k‖^2)) ∧
      ∀ k j, ∀ᵐ b ∂B.μ,
        Φ k j b = ⟪E.vec b (σ j).1, field C k b (F.vec b (σ j).2)⟫_ℂ

end GeneralSpectral

namespace Schmidt
variable {B : System} {X : Extension B}

def entry (C : Coordinate X) (k : C.K) (b : B.Ω) (e : Lp ℂ 2 (C.D.sec.ν b)) : ℂ :=
  ⟪e, C.ops.singular.realise.choose b k e⟫_ℂ

end Schmidt

section
open scoped ComplexConjugate
variable {B : System}
variable {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

def CrossFormula (a : Axis C V) (p : Factor Z.X X.X) {W : System} (q : Factor Z.X W) : Prop :=
  ∀ f g, BoundedField V f → BoundedField V g →
    ∀ F G : W.H →L[ℂ] X.X.H,
    (∀ (h : X.X.H) (u : W.H), ⟪h, F u⟫_ℂ =
      ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ) →
    (∀ (h : X.X.H) (u : W.H), ⟪h, G u⟫_ℂ =
      ∫ z, conj (p.pull h z) * g z * q.pull u z ∂Z.X.μ) →
    C.D.op (a.cross f g) = F.comp G.adjoint

end


section
variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Nested pullback ranges with at least one window containing each coordinate. -/
structure WindowTower (p : Product X) where
  stage : ℕ → Window p
  nested : Monotone fun k => Set.range (stage k).project.pull
  covers : ∀ i, ∃ k j, (stage k).idx j = i

/-- Fiberwise multiplication represents each square-integrable elementary tensor. -/
structure TensorMap [Fintype ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (V : View B p.total.X) : Prop where
  on_pure : ∃ T : ∀ b, (Π i, Lp ℂ 2 ((C i).D.sec.ν b)) →ₘₗ[ℂ] Lp ℂ 2 (V.ν b),
    ∀ (f : ∀ i, (X i).X.H) (v : p.total.X.H),
      (∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)) →
      ∀ᵐ b ∂B.μ, V.part b v = T b (fun i => (C i).D.sec.part b (f i))


end

namespace GeneralSpectral
variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

def CutAction (C : Coordinate X) (cut : ℝ → C.K → C.K) : Prop :=
  ∀ k, PositiveField C k → C.Homogeneous k → ∀ δ > 0,
    ∀ᵐ b ∂B.μ, ∀ (t : ℝ) (v : Fibre C.D.sec b),
      field C k b v = (t : ℂ) • v → field C (cut δ k) b v = (mark δ t : ℂ) • v

def BoundedCuts (C : Coordinate X) (cut : ℝ → C.K → C.K) : Prop :=
  ∀ k, PositiveField C k → C.Homogeneous k → ∀ δ > 0,
    BoundedField C.D.hs (cut δ k) ∧ BoundedField C.D.hs (C.D.adj (cut δ k))

def RankOneTensorCoordinates (a : Axis C V) : Prop :=
  ∀ E : MeasurableFrame C.D.sec, ∃ S : Slot → Submodule ℂ Z.X.H,
    ∃ (_ : ∀ i, (S i).HasOrthogonalProjection),
      (∀ j, ∃ k, BoundedField C.D.hs k ∧ (S j).starProjection = a.act k) ∧
      OrthogonalFamily ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ) ∧
      (∀ u, BoundedField V u → ∀ i,
        ⟪(S i).starProjection u, u⟫_ℂ = ∫ b, Schmidt.entry C (a.gram u) b (E.vec b i) ∂B.μ) ∧
      ∀ k, BoundedField C.D.hs k → ∀ (i : Slot) (z : ℂ),
        (∀ᵐ b ∂B.μ, field C k b (E.vec b i) = z • E.vec b i) →
        ∀ v ∈ S i, a.act k v = z • v


end GeneralSpectral

section
open GeneralSpectral
variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

def Coordinate.IsCut (C : Coordinate X) (δ : ℝ) (k P : C.K) : Prop :=
  BoundedField C.D.hs P ∧ ∀ᵐ b ∂B.μ, ∀ (t : ℝ) (v : Fibre C.D.sec b),
    field C k b v = (t : ℂ) • v → field C P b v = (mark δ t : ℂ) • v

open Classical in
/-- Use the cut constructed for positive homogeneous kernels at positive thresholds. -/
def Axis.cut (_a : Axis C V) (δ : ℝ) (k : C.K) : C.K :=
  if h : ∃ P, C.IsCut δ k P then h.choose else 0

end




section

variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Conditional expectations on increasing finite coordinate sets, viewed
as contractions into the smaller spaces and then pulled back. -/
structure Exhaustion (p : Product X) where
  stage : ℕ → Window p
  expect : ∀ k, p.total.X.H →L[ℂ] (stage k).small.total.X.H
  intertwine : ∀ k f, expect k (p.total.X.U f) = (stage k).small.total.X.U (expect k f)
  dense : ∀ f, Tendsto (fun k => (stage k).project.pull (expect k f)) atTop (𝓝 f)

def BaseSpace (Z : Extension B) := LinearMap.range Z.base.pull.toLinearMap

end

section

variable {B : System} {X : Extension B} {s : Pair X X}

/-- A single step conjugates the operators, and bounded kernels are closed
under composition. -/
structure Covariance (D : Kernels s) : Prop where
  conj : ∀ k, BoundedField D.hs k → ∀ v,
    D.op (s.total.X.U k) (X.X.U v) = X.X.U (D.op k v)
  prod_bound : ∀ k l, BoundedField D.hs k → BoundedField D.hs l →
    BoundedField D.hs (D.right l k)

end

section

variable {B : System} {X : Extension B} {s : Pair X X}

/-- On a common conull domain, embed the section fibers into the row spaces
by conjugate-linear isometries. In the relative square these maps conjugate
and pull back along the right coordinate. Only the exceptional set for the
row identity may depend on the kernel `k`. -/
def Kernels.RowWitness (D : Kernels s) : Prop :=
  ∀ P d, D.Proj P d →
    ∀ S : ∀ b, Submodule ℂ (Lp ℂ 2 (D.sec.ν b)),
      (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) →
      (∀ f ∈ Image (D.op P), ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b) →
      ∃ A ∈ ae X.X.μ, ∃ e : ∀ x ∈ A,
        Lp ℂ 2 (D.sec.ν (X.base.π x)) →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 (D.rows.ν x),
        ∀ k, D.right P k = k → ∀ᵐ x ∂X.X.μ,
          ∃ hx : x ∈ A, ∃ v ∈ S (X.base.π x), e x hx v = D.rows.part x k

end

section

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Each full space of sections of uniformly bounded fibre rank has a unique
bounded self-adjoint idempotent kernel with that range. -/
structure ProjectionLaw (D : Kernels s) : Prop where
  existsUnique : ∀ N : Submodule ℂ X.X.H,
    (∃ d : ℕ, ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (D.sec.ν b)),
      (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
      ∀ f, f ∈ N ↔ ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b) →
    ∃! k, BoundedField D.hs k ∧ D.adj k = k ∧ D.right k k = k ∧ Image (D.op k) = N

end

section

/-- All square-integrable sections of a field of fibre dimension at most `d`. -/
def View.Full {B Y : System} (V : View B Y) (M : Submodule ℂ Y.H) (d : ℕ) : Prop :=
  ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
    ∀ f, f ∈ M ↔ ∀ᵐ b ∂B.μ, V.part b f ∈ S b

variable {B : System} {X : Extension B} {s : Pair X X}

end

section

variable {B : System} {X : Extension B} {s : Pair X X}

/-- A bounded kernel acts by a fixed family of fibre operators. The exceptional
set for the action identity may depend on the input section. -/
structure PointAction (D : Kernels s) : Prop where
  action : ∀ k, BoundedField D.hs k →
    ∃ F : ∀ b, Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b),
      ∀ x : X.X.H, ∀ᵐ b ∂B.μ, D.sec.part b (D.op k x) = F b (D.sec.part b x)

/-- For a bounded projection, the image sections lie in finite-dimensional
fibres whose ranks equal the squared Hilbert–Schmidt norms. -/
def RankTrace (D : Kernels s) : Prop :=
  ∀ P, BoundedField D.hs P → D.adj P = P → D.right P P = P →
    ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (D.sec.ν b)),
      (∀ f ∈ Image (D.op P), ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b) ∧
      ∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧
        (Module.finrank ℂ (S b) : ℝ) = ‖D.hs.part b P‖ ^ 2

/-- The same fibre operators act on sections and on conjugated rows. The row
isometries are fixed on a common conull domain for all kernels and multipliers. -/
structure RowComposition (D : Kernels s) : Prop where
  operators : ∃ A : ∀ b, s.total.X.H → Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b),
    (∀ P, BoundedField D.hs P → ∀ f, ∀ᵐ b ∂B.μ,
      D.sec.part b (D.op P f) = A b P (D.sec.part b f)) ∧
    ∃ E ∈ ae X.X.μ, ∃ e : ∀ x ∈ E,
      Lp ℂ 2 (D.sec.ν (X.base.π x)) →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 (D.rows.ν x),
      ∀ P, BoundedField D.hs P → D.adj P = P → ∀ k, ∀ᵐ x ∂X.X.μ,
        ∃ hx : x ∈ E, ∃ v, e x hx v = D.rows.part x k ∧
          e x hx (A (X.base.π x) P v) = D.rows.part x (D.right P k)
  dense : ∃ F : ℕ → X.X.H, ∀ᵐ b ∂B.μ, DenseRange (fun j => D.sec.part b (F j))

/-- Rank and projection correspondences for direct integrals. No recurrence or
mixing hypotheses occur here. -/
structure ModuleLaws (D : Kernels s) : Prop where
  rows : RowComposition D
  projections : ProjectionLaw D

end

section

variable {B : System} {X Z : Extension B} {C : Coordinate X}

/-- Quantitative separation from the spectrum, including its limit point zero. -/
def Gap (a : ℕ → ℝ) (δ ε : ℝ) : Prop := ε ≤ δ ∧ ∀ j, ε ≤ |a j - δ|

variable {V : View B Z.X}

end

section

/-- The same integrated squared overlaps of two eigenbases expand the squared
distances of the Gram operators and of their cuts at every positive threshold. -/
structure OverlapLaw {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    (a : Axis C V) : Prop where
  expansion : ∀ f g, BoundedField V f → BoundedField V g →
    C.Homogeneous (a.gram f) → C.Homogeneous (a.gram g) →
    ∃ l m w : ℕ → ℝ,
      (∀ j, l j ∈ {0} ∪ Set.range (C.spectrum (a.gram f))) ∧
      (∀ j, m j ∈ {0} ∪ Set.range (C.spectrum (a.gram g))) ∧
      0 ≤ w ∧
      HasSum (fun j => w j * (l j - m j)^2) (‖a.gram g - a.gram f‖^2) ∧
      ∀ δ > 0, HasSum (fun j => w j * (mark δ (l j) - mark δ (m j))^2)
        (‖a.cut δ (a.gram g) - a.cut δ (a.gram f)‖^2)

end

section

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- For a homogeneous Gram field the spectral projection above a positive
threshold has fibre rank at most the number of selected eigenvalue indices. -/
structure CutRankLaw (a : Axis C V) : Prop where
  proj : ∀ f δ, BoundedField V f → C.Homogeneous (a.gram f) → 0 < δ →
    {j | δ < C.spectrum (a.gram f) j}.Finite →
    C.D.Proj (a.cut δ (a.gram f)) {j | δ < C.spectrum (a.gram f) j}.ncard

/-- For each homogeneous Gram field, one family of coordinate multipliers
satisfies weighted Parseval. The positive support fixes the section, and
strictly positive thresholds give the prescribed cut actions on it. -/
structure DiagonalLaw (a : Axis C V) : Prop where
  diagonal : ∀ f, BoundedField V f → C.Homogeneous (a.gram f) →
    ∃ M : (ℝ → ℝ) → (Z.X.H →L[ℂ] Z.X.H),
      M (mark 0) f = f ∧
      (∀ δ > 0, M (mark δ) f = a.act (a.cut δ (a.gram f)) f) ∧
      ∀ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 1) → φ 0 = 0 →
        HasSum (fun j => C.spectrum (a.gram f) j * (φ (C.spectrum (a.gram f) j))^2)
          (‖M φ f‖^2)

/-- Flatten a bounded section against the global L² space of the complementary
product. The same unitary on that space transports every flattened operator. -/
def Flattening (a : Axis C V) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (U : E ≃ₗᵢ[ℂ] E) (F : Z.X.H → E →L[ℂ] X.X.H),
    (∀ f g, BoundedField V f → BoundedField V g →
      BoundedField C.D.hs (a.cross f g) ∧
        C.D.op (a.cross f g) = (F f).comp (F g).adjoint) ∧
    ∀ f, BoundedField V f → ∀ x, F (Z.X.U f) (U x) = X.X.U (F f x)

/-- Matrix entries in two fibrewise eigenbases, one for each Gram operator.
The index enumerates pairs of basis vectors. Their inner products over the base
give the same coefficients `c` for both Gram operators and all their cuts. -/
structure CombinedBases (a : Axis C V) : Prop where
  entries : ∀ f g, BoundedField V f → BoundedField V g →
    C.Homogeneous (a.gram f) → C.Homogeneous (a.gram g) →
    ∃ l m : ℕ → ℝ,
      (∀ j, l j ∈ {0} ∪ Set.range (C.spectrum (a.gram f))) ∧
      (∀ j, m j ∈ {0} ∪ Set.range (C.spectrum (a.gram g))) ∧
      ∃ (c : ℕ → B.H) (Φ : C.K →ₗ[ℂ] (ℕ → B.H)),
        (∀ k, HasSum (fun j => ‖Φ k j‖^2) (‖k‖^2)) ∧
        (∀ j, Φ (a.gram f) j = l j • c j) ∧
        (∀ j, Φ (a.gram g) j = m j • c j) ∧
        (∀ δ > 0, ∀ j, Φ (a.cut δ (a.gram f)) j = mark δ (l j) • c j) ∧
        (∀ δ > 0, ∀ j, Φ (a.cut δ (a.gram g)) j = mark δ (m j) • c j)

/-- One family of fibre eigenvectors serves all positive cuts of a homogeneous
Gram field. Zero entries of the spectrum are padded with zero vectors. -/
def SpectralBasis (a : Axis C V) : Prop :=
  ∀ f, BoundedField V f → C.Homogeneous (a.gram f) →
    ∃ e : ∀ b, ℕ → Lp ℂ 2 (C.D.sec.ν b),
      (∀ b j, C.spectrum (a.gram f) j = 0 → e b j = 0) ∧
      (∀ᵐ b ∂B.μ, ∀ j, C.spectrum (a.gram f) j ≠ 0 →
        Module.End.HasEigenvector (C.ops.singular.realise.choose b (a.gram f)).toLinearMap
          (C.spectrum (a.gram f) j : ℂ) (e b j)) ∧
      ∀ δ > 0, let P := a.cut δ (a.gram f)
        BoundedField C.D.hs P ∧ C.D.adj P = P ∧ C.D.right P P = P ∧
        ∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) ∈
          (Submodule.span ℂ (Set.range fun j : {j // δ < C.spectrum (a.gram f) j} =>
            e b j)).topologicalClosure

/-- Eigenbasis coordinates resolve the positive support of the flattening.
Each coordinate of the original section has squared norm equal to its Gram eigenvalue. -/
def EigenResolution (a : Axis C V) : Prop :=
  ∀ f, BoundedField V f → C.Homogeneous (a.gram f) →
    ∃ (M : (ℝ → ℝ) → (Z.X.H →L[ℂ] Z.X.H)) (E : Z.X.H →ₗ[ℂ] (ℕ → Z.X.H)),
      M (mark 0) f = f ∧
      (∀ δ > 0, M (mark δ) f = a.act (a.cut δ (a.gram f)) f) ∧
      (∀ v, HasSum (fun j => ‖E v j‖ ^ 2) (‖M (mark 0) v‖ ^ 2)) ∧
      (∀ φ : ℝ → ℝ, (∃ c : ℝ, ∀ t, |φ t| ≤ c) → φ 0 = 0 →
        (∀ j, E (M φ f) j = φ (C.spectrum (a.gram f) j) • E f j) ∧
        M (mark 0) (M φ f) = M φ f) ∧
      ∀ j, ‖E f j‖ ^ 2 = C.spectrum (a.gram f) j

/-- Fiberwise Hilbert–Schmidt inequalities, spectral calculus, and the trace
identity for a single tensor factor. All parameters are arbitrary bounded
sections. No limiting or recurrence property is required. -/
structure SpectralLaws (a : Axis C V) : Prop where
  flatten : Flattening a
  sub_left : ∀ f g u, BoundedField V f → BoundedField V g → BoundedField V u → a.cross (f - g) u = a.cross f u - a.cross g u
  sub_right : ∀ f g u, BoundedField V f → BoundedField V g → BoundedField V u → a.cross u (f - g) = a.cross u f - a.cross u g
  estimates : FibreEstimates a
  resolution : EigenResolution a
  basis : SpectralBasis a
  cut_tr : ∀ f δ (m : ℕ), BoundedField V f → C.Homogeneous (a.gram f) → 0 < δ →
    a.cut δ ((C.square.total.X.U ^ m) (a.gram f)) =
      (C.square.total.X.U ^ m) (a.cut δ (a.gram f))
  paired : CombinedBases a
  representation : ActionRepresentation a

end

section

variable {B : System} {ι : Type} {X : ι → Extension B}

/-- Finite windows increasing by inclusion of their pullback ranges. -/
structure WindowChain (p : Product X) where
  stage : ℕ → Window p
  nested : Monotone fun k => Set.range (stage k).project.pull
  dense : Dense (⋃ k, Set.range (stage k).project.pull)

end

section

variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Compose a list of operators with the head acting last. -/
def folded (P : ι → E →L[ℂ] E) (l : List ι) : E →L[ℂ] E :=
  l.foldr (fun i T => (P i).comp T) (ContinuousLinearMap.id ℂ E)

end

section

variable {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B}

/-- Applying each axis once acts on these tensors coordinate by coordinate. -/
structure TensorAction (p : Product X) (C : ∀ i, Coordinate (X i))
    (V : View B p.total.X) (axis : ∀ i, Axis (C i) V) : Prop where
  on_pure : ∀ (P : ∀ i, (C i).K) (d : ι → ℕ), (∀ i, (C i).D.Proj (P i) (d i)) →
    ∀ l : List ι, l.Nodup → (∀ i, i ∈ l) →
    ∀ f : ∀ i, (X i).X.H, (∀ i, BoundedField (C i).D.sec (f i)) →
    ∀ v : p.total.X.H, (∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)) →
    ∀ᵐ x ∂p.total.X.μ, folded (fun i => (axis i).act (P i)) l v x =
      ∏ i, (C i).D.op (P i) (f i) ((p.coord i).π x)

end



end RigidProducts
