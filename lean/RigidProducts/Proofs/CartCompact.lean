-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Cartesian
public import RigidProducts.Proofs.MakeSquare
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.FromRows
public import RigidProducts.Proofs.MeasurableSpectral

@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace RigidProducts

variable {X : System}

private theorem atPoint {p : System.point.Ω → Prop} (h : ∀ᵐ b ∂System.point.μ, p b) :
    p () := by
  obtain ⟨b, hb⟩ := h.exists
  exact hb

/-- Restriction to the unique fibre is the identity on global L². -/
private theorem compact_overPoint {V : View System.point X} (hV : V = X.overPoint.view)
    (T : X.H →L[ℂ] X.H) (F : Lp ℂ 2 (V.ν ()) →L[ℂ] Lp ℂ 2 (V.ν ()))
    (hc : IsCompactOperator F) (ha : ∀ v, V.part () (T v) = F (V.part () v)) :
    IsCompactOperator T := by
  subst V
  have hp (v : X.H) : X.overPoint.view.part () v = v :=
    Lp.ext (atPoint (X.overPoint.view.represent v))
  have he : T = F := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [hp] using! ha v
  rw [he]
  exact hc

/-- A diagonally invariant Cartesian kernel represents a compact operator
commuting with the dynamics, as does its adjoint. -/
theorem cart_operator (k : X.cartesian.H) (hk : X.cartesian.U k = k) :
    ∃ T : X.H →L[ℂ] X.H, X.selfPair.Represents k T ∧ IsCompactOperator T ∧
      (∀ v, T (X.U v) = X.U (T v)) ∧
      (∀ v, T.adjoint (X.U v) = X.U (T.adjoint v)) := by
  obtain ⟨D, A, hsec, hop⟩ := Square.exists_data X.selfPair
  have hb (l : X.cartesian.H) : BoundedField D.hs l :=
    ⟨‖D.hs.part () l‖, Eventually.of_forall fun _ => le_rfl⟩
  have comm (l : X.cartesian.H) (hl : X.cartesian.U l = l) (v : X.H) :
      D.op l (X.U v) = X.U (D.op l v) := by
    have h := A.covariance.conj l (hb l) v
    change X.selfPair.total.X.U l = l at hl
    rwa [hl] at h
  refine ⟨D.op k, ?_, ?_, comm k hk, ?_⟩
  · obtain ⟨_, hc⟩ := Flattening.exists_integralBound_of_indepFun
      X.selfPair.left X.selfPair.right D.hs_law X.selfPair.indepFun (hb k)
    rw [hop]
    exact hc.inner_operator
  · have hs : GeneralSpectral.SingleFieldSpectralTheorem D.sec := by
      rw [hsec]
      exact WeakField.spectral X.overPoint
    let C : Coordinate X.overPoint := ⟨X.selfPair, D, A, hs⟩
    exact compact_overPoint hsec (D.op k) (GeneralSpectral.field C k ())
      (atPoint (C.entries.compactFields hs k (hb k)))
      (fun v => atPoint (A.singular.realise.choose_spec.2.2 k (hb k) v))
  · erw [← A.adj_op k (hb k)]
    exact comm (D.adj k) ((A.adj_tr k).symm.trans (congrArg D.adj hk))

end RigidProducts
