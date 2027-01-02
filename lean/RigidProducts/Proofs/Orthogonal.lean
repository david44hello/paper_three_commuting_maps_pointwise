-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

variable {a : Axis C V} (h : ActionRepresentation a)

include h

theorem ActionRepresentation.idem (P : C.K) (d : ℕ) (hp : C.D.Proj P d) (v : Z.X.H) :
    a.act P (a.act P v) = a.act P v := by
  change ((a.act P).comp (a.act P)) v = a.act P v
  rw [← h.mul P P hp.1 hp.1, hp.2.2.1]

theorem ActionRepresentation.pyth (P : C.K) (d : ℕ) (hp : C.D.Proj P d) (v : Z.X.H) :
    ‖v‖^2 = ‖a.act P v‖^2 + ‖v - a.act P v‖^2 := by
  have horth := (a.act P).adjoint_inner_left (v - a.act P v) v
  rw [← h.adj P hp.1, hp.2.1, map_sub, h.idem P d hp v, sub_self, inner_zero_right] at horth
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_comm, sub_add_cancel] at hsq
  simpa only [pow_two] using hsq

end RigidProducts
