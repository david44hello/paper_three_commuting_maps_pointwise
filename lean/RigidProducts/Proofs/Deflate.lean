-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
open scoped InnerProductSpace
noncomputable section
namespace RigidProducts.GeneralSpectral
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A top direction, padded by zero exactly when the operator vanishes. -/
def TopDirection (T : H →L[ℂ] H) (x : H) : Prop :=
  T x = (‖T‖ : ℂ) • x ∧ (T = 0 → x = 0) ∧ (T ≠ 0 → ‖x‖ = 1)

/-- Subtract one top direction from a positive compact operator. -/
def removeTop (T : H →L[ℂ] H) (x : H) : H →L[ℂ] H :=
  T - (‖T‖ : ℂ) • (innerSL ℂ x).smulRight x

theorem removeTop_apply (T : H →L[ℂ] H) (x v : H) :
    removeTop T x v = T v - (‖T‖ : ℂ) • (⟪x,v⟫_ℂ • x) := rfl
end RigidProducts.GeneralSpectral
