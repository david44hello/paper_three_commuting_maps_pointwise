-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralRows
public import RigidProducts.Proofs.DenseFibres

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts
variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

def FibreRows {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : ℝ) : Prop :=
  ∃ R : Ω → Lp ℂ 2 μ, Integrable (fun x => ‖R x‖^2) μ ∧
    (∫ x, ‖R x‖^2 ∂μ) = t ∧ ∀ v : Lp ℂ 2 μ, ∀ᵐ x ∂μ, T v x = ⟪R x, v⟫_ℂ

def BasisNorm (A : OperatorLaws D) : Prop :=
  ∀ k, BoundedField D.hs k → ∀ᵐ b ∂B.μ, ∀ (ι : Type) [Countable ι]
    (e : HilbertBasis ι ℂ (Lp ℂ 2 (D.sec.ν b))),
    HasSum (fun i => ‖A.singular.realise.choose b k (e i)‖^2) (‖D.hs.part b k‖^2)

end RigidProducts
