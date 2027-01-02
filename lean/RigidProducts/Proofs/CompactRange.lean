-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RigidProducts.Proofs.Dynamics
public import RigidProducts.Proofs.SpectralSpan

@[expose] public section
noncomputable section

open Module.End
open scoped InnerProductSpace

namespace RigidProducts

variable {X : System}

/-- For a weakly mixing system, a compact operator commuting with the Koopman
operator takes values in the constants. -/
theorem Weak.compact_range (h : Weak X) (T : X.H →L[ℂ] X.H)
    (ht : IsCompactOperator T) (hc : ∀ v, T (X.U v) = X.U (T v)) :
    Image T ≤ X.consts := by
  have ha (v : X.H) : T.adjoint (X.U v) = X.U (T.adjoint v) := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨u, rfl⟩ := X.U.surjective w
    rw [T.adjoint_inner_left, hc, X.U.inner_map_map, X.U.inner_map_map, T.adjoint_inner_left]
  let G := T.comp T.adjoint
  have hg : IsCompactOperator G := ht.comp_clm T.adjoint
  have hs : G.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪T (T.adjoint v), w⟫_ℂ = ⟪v, T (T.adjoint w)⟫_ℂ
    rw [← T.adjoint_inner_right, T.adjoint_inner_left]
  -- Every nonzero eigenvalue gives a finite-dimensional invariant subspace.
  have he (z : ℂ) (hz : z ≠ 0) : eigenspace G.toLinearMap z ≤ X.consts := by
    refine le_trans ?_ h.pure_le
    refine le_trans ?_ (Submodule.le_topologicalClosure _)
    refine finite_invariant_in_span X.U _ (G.finite_dimensional_eigenspace hg z hz) ?_
    intro v hv
    have hv' : G v = z • v := mem_eigenspace_iff.mp hv
    apply mem_eigenspace_iff.mpr
    change T (T.adjoint (X.U v)) = z • X.U v
    rw [ha, hc, show T (T.adjoint v) = z • v from hv', map_smul]
  -- On the orthogonal complement of the constants, G has zero component
  -- in every eigenspace, including the kernel by symmetry.
  have hk : X.constsᗮ ≤ T.adjoint.ker := by
    rw [← T.ker_self_comp_adjoint]
    intro v hv
    change G v = 0
    rw [← Submodule.mem_bot (R := ℂ),
      ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hg hs,
      ← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun z => ?_
    rw [Submodule.mem_orthogonal]
    intro w hw
    change ⟪w, G.toLinearMap v⟫_ℂ = 0
    rw [← hs w v, mem_eigenspace_iff.mp hw]
    apply (X.consts.mem_orthogonal v).mp hv
    by_cases hz : z = 0
    · rw [hz, zero_smul]
      exact X.consts.zero_mem
    · exact X.consts.smul_mem z (he z hz hw)
  have hr := Submodule.orthogonal_le hk
  rw [T.adjoint.orthogonal_ker, ContinuousLinearMap.adjoint_adjoint,
    Submodule.orthogonal_orthogonal_eq_closure, X.isClosed_consts.submodule_topologicalClosure_eq] at hr
  exact T.range.le_topologicalClosure.trans hr

end RigidProducts
