-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.HullTransport
public import RigidProducts.Proofs.HullLeast

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Both translates of the least full space contain the stable subspace.
Minimality in the two directions gives equality with its forward translate. -/
theorem Kernels.hull (D : Kernels s) :
    ∀ M d, D.sec.Fits M d → Stable X.X M →
      ∃ N, D.sec.FiniteModule N ∧ M ≤ N := by
  intro M d hfit hM
  obtain ⟨N, ⟨hMN, hN⟩, hleast⟩ := D.least_full M d hfit
  refine ⟨N, ⟨?_, d, hN⟩, hMN⟩
  unfold Stable at hM ⊢
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.comap_equiv_eq_map_symm]
    refine hleast ⟨?_, D.hull_inverse N d hN⟩
    intro f hf
    exact ⟨X.X.U f, hMN (hM.le ⟨f, hf, rfl⟩), X.X.U.symm_apply_apply f⟩
  · exact hleast ⟨hM.ge.trans (Submodule.map_mono hMN), D.hull_forward N d hN⟩

end RigidProducts
