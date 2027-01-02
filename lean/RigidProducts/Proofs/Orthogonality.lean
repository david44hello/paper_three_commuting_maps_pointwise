-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}
    (A : OperatorLaws D) {P : s.total.X.H} {d : ℕ}

include A

/-- The kernel identities give a self-adjoint idempotent on global L²
without any bound on fibre rank. -/
theorem OperatorLaws.op_isStarProjection_of_bounded (hb : BoundedField D.hs P)
    (ha : D.adj P = P) (hi : D.right P P = P) : IsStarProjection (D.op P) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change D.op P * D.op P = D.op P
    rw [← (A.mul P P hb hb).2, hi]
  · rw [← A.adj_op P hb, ha]

/-- The range admits an orthogonal projection, which is precisely the kernel operator. -/
theorem OperatorLaws.op_eq_starProjection_of_bounded (hb : BoundedField D.hs P)
    (ha : D.adj P = P) (hi : D.right P P = P) :
    ∃ (_ : (Image (D.op P)).HasOrthogonalProjection),
      D.op P = (Image (D.op P)).starProjection :=
  isStarProjection_iff_eq_starProjection_range.mp (A.op_isStarProjection_of_bounded hb ha hi)

theorem OperatorLaws.op_pyth_of_bounded (hb : BoundedField D.hs P)
    (ha : D.adj P = P) (hi : D.right P P = P) (v : X.X.H) :
    ‖v‖ ^ 2 = ‖D.op P v‖ ^ 2 + ‖v - D.op P v‖ ^ 2 := by
  obtain ⟨hproj, heq⟩ := A.op_eq_starProjection_of_bounded hb ha hi
  have h := (Image (D.op P)).norm_sq_eq_add_norm_sq_starProjection v
  rw [Submodule.starProjection_orthogonal_val, ← heq] at h
  exact h

theorem OperatorLaws.op_isStarProjection (hp : D.Proj P d) : IsStarProjection (D.op P) :=
  A.op_isStarProjection_of_bounded hp.1 hp.2.1 hp.2.2.1

/-- A projection kernel acts as ordinary orthogonal projection onto its image in global L². -/
theorem OperatorLaws.op_eq_starProjection (hp : D.Proj P d) :
    ∃ (_ : (Image (D.op P)).HasOrthogonalProjection),
      D.op P = (Image (D.op P)).starProjection :=
  A.op_eq_starProjection_of_bounded hp.1 hp.2.1 hp.2.2.1

theorem OperatorLaws.op_pyth (hp : D.Proj P d) (v : X.X.H) :
    ‖v‖ ^ 2 = ‖D.op P v‖ ^ 2 + ‖v - D.op P v‖ ^ 2 :=
  A.op_pyth_of_bounded hp.1 hp.2.1 hp.2.2.1 v

end RigidProducts
