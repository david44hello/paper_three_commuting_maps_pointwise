-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.RankOneKernel
public import RigidProducts.Proofs.PairDensity

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate
namespace RigidProducts

variable {B : System} {X Y : Extension B}

/-- Conditional integration in the first variable, with the other variable fixed. -/
structure Lift (p : Pair X Y) (C : Coordinate X) where
  act : C.K → (p.total.X.H →L[ℂ] p.total.X.H)
  bound : ∀ P, BoundedField C.D.hs P → ∀ v,
    ∀ᵐ b ∂B.μ, ‖p.total.view.part b (act P v)‖ ≤ ‖C.D.hs.part b P‖ * ‖p.total.view.part b v‖
  pure : ∀ P, BoundedField C.D.hs P → ∀ f : X.X.H, BoundedField C.D.sec f →
    ∀ (g : Y.X.H) (v : p.total.X.H),
    (∀ᵐ z ∂p.total.X.μ, v z = f (p.left.π z) * g (p.right.π z)) →
    ∀ᵐ z ∂p.total.X.μ, act P v z = C.D.op P f (p.left.π z) * g (p.right.π z)
end RigidProducts
