-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.ConstructOperators
public import RigidProducts.Proofs.FieldParseval
public import RigidProducts.Proofs.ProjParseval
public import RigidProducts.Proofs.ProveEntries

@[expose] public section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

theorem OperatorLaws.basisNorm (A : OperatorLaws D) : BasisNorm A :=
  A.basisNorm_of_rows A.fibreRows

theorem OperatorLaws.projectionFrame (A : OperatorLaws D) : ProjectionFrame D :=
  A.basisNorm.projectionFrame A

theorem Coordinate.entries (C : Coordinate X) :
    GeneralSpectral.HilbertSchmidtEntries C := by
  apply entries_of_matrix
  intro E F σ k hk
  filter_upwards [C.ops.basisNorm k hk, E.orthonormal, E.total, F.orthonormal, F.total]
    with b hb ho he ho' he'
  exact matrix_parseval _ _ _ _ σ ho he ho' he' hb
end RigidProducts
