-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Fits
public import RigidProducts.Proofs.FiberSpan
public import RigidProducts.Proofs.ProjectionField
public import RigidProducts.Proofs.Hull
public import RigidProducts.Proofs.ScalarKernel
public import RigidProducts.Proofs.ProductRank

@[expose] public section

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- The translates over one period fit in an invariant module of finite fibre rank. -/
theorem invariant_cover (D : Kernels s) (Q : Submodule ℂ X.X.H) {d h : ℕ}
    (hd : D.sec.Fits Q d) (hh : 0 < h)
    (hr : Q.map (X.X.U ^ h).toLinearEquiv.toLinearMap = Q) :
    ∃ N, D.sec.FiniteModule N ∧ Q ≤ N := by
  have hfit : D.sec.Fits (fiberSpan X.X.U Q h) (h * d) :=
    D.sec.fits_iSup (fun i : Fin h => Q.map (X.X.U ^ i.val).toLinearEquiv.toLinearMap)
      (fun i => D.translate X.law_preserving Q d i.val hd)
  obtain ⟨N, hn, hle⟩ := D.hull _ _ hfit (map_fiberSpan X.X.U Q hh hr)
  exact ⟨N, hn, (le_fiberSpan X.X.U Q hh).trans hle⟩

/-- Ergodicity makes the projection kernel constant, so every section comes from the base. -/
theorem invariant_is_base (A : OperatorLaws D) (L : ModuleLaws D) (he : ErgodicL2 s.total.X)
    {N : Submodule ℂ X.X.H} (hn : D.sec.FiniteModule N) :
    N ≤ LinearMap.range X.base.pull.toLinearMap := by
  obtain ⟨k, _, rfl, hk⟩ := L.projections.projection A N hn
  exact A.formula.scalar k (he k hk)

end RigidProducts
