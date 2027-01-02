-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.MakeSquare
public import RigidProducts.Proofs.MeasurableSpectral
public import RigidProducts.Proofs.FixedModule
public import RigidProducts.Proofs.ActualErgodic

@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace RigidProducts
variable {B : System} {X : Extension B}

/-- All the operator laws and measurable spectral data are available for any
chosen realization of the relative square. -/
theorem Pair.coordinate (s : Pair X X) :
    ∃ C : Coordinate X, C.square = s ∧ C.D.sec = X.view := by
  obtain ⟨D, hD, he, _⟩ := Square.exists_data s
  have h : GeneralSpectral.SingleFieldSpectralTheorem D.sec := by
    rw [he]
    exact WeakField.spectral X
  exact ⟨⟨s, D, hD, h⟩, rfl, he⟩

end RigidProducts
