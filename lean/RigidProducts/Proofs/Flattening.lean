-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.Transport

@[expose] public section

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

namespace Flattening

variable {a : Axis C V}

private theorem bounded_step {Y : System} {W : View B Y} {u : Y.H}
    (hu : BoundedField W u) : BoundedField W (Y.U u) := by
  obtain ⟨c, hc⟩ := hu
  exact ⟨c, by simpa only [pow_one] using W.tr_uniform u c 1 hc⟩

private theorem cross_step (h : Flattening a) (f g : Z.X.H)
    (hf : BoundedField V f) (hg : BoundedField V g) :
    a.cross (Z.X.U f) (Z.X.U g) = C.square.total.X.U (a.cross f g) := by
  obtain ⟨E, _, _, _, U, F, cross, tr⟩ := h
  have transport (u : Z.X.H) (hu : BoundedField V u) :
      F (Z.X.U u) = ((X.X.U : X.X.H →L[ℂ] X.X.H).comp (F u)).comp (U.symm : E →L[ℂ] E) := by
    apply ContinuousLinearMap.ext
    intro x
    change F (Z.X.U u) x = X.X.U (F u (U.symm x))
    rw [← tr u hu, U.apply_symm_apply]
  obtain ⟨hb, hop⟩ := cross f g hf hg
  obtain ⟨hb', hop'⟩ := cross _ _ (bounded_step hf) (bounded_step hg)
  apply C.ops.faith _ _ hb' (bounded_step hb)
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := X.X.U.surjective w
  rw [C.ops.covariance.conj _ hb v, hop, hop', transport f hf, transport g hg,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    U.symm.adjoint_eq_symm, X.X.U.adjoint_eq_symm, U.symm_symm]
  change X.X.U (F f (U.symm (U ((F g).adjoint (X.X.U.symm (X.X.U v)))))) =
    X.X.U (F f ((F g).adjoint v))
  rw [X.X.U.symm_apply_apply, U.symm_apply_apply]

/-- Transport both factors of a cross by the same iterate. -/
theorem cross_tr (h : Flattening a) :
    ∀ f g (m : ℕ), BoundedField V f → BoundedField V g →
      a.cross ((Z.X.U ^ m) f) ((Z.X.U ^ m) g) = (C.square.total.X.U ^ m) (a.cross f g) := by
  intro f g m hf hg
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ Z.X.U, pow_succ C.square.total.X.U]
    exact (ih _ _ (bounded_step hf) (bounded_step hg)).trans
      (congrArg (C.square.total.X.U ^ m) (h.cross_step f g hf hg))

end Flattening

end RigidProducts
