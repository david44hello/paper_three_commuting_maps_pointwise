-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Recurrence

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace RigidProducts

theorem System.isClosed_consts (X : System) : IsClosed (X.consts : Set X.H) := by
  unfold System.consts
  exact Submodule.isClosed_of_finiteDimensional _

theorem Mild.weak {X : System} (h : Mild X) : Weak X := by
  rintro f ⟨z, hz⟩
  obtain ⟨n, hn, hf⟩ := eigen_return X.U hz
  exact h n hn f hf

theorem Weak.ergodic {X : System} (h : Weak X) : ErgodicL2 X := by
  intro f hf
  exact h f ⟨1, by rw [one_smul, hf]⟩

theorem Weak.pure_le {X : System} (h : Weak X) : Pure X ≤ X.consts := by
  apply Submodule.topologicalClosure_minimal _ _ X.isClosed_consts
  exact Submodule.span_le.mpr fun f hf => h f hf

theorem Weak.mild_of_pure {X : System} (h : Weak X)
    (hr : ∀ n : Times, Tendsto n atTop atTop → ∀ f, Rigid X n f → f ∈ Pure X) : Mild X := by
  intro n hn f hf
  exact h.pure_le (hr n hn f hf)

private theorem pull_mem_consts {X B : System} (p : Factor X B) {g : B.H}
    (hg : g ∈ B.consts) : p.pull g ∈ X.consts := by
  obtain ⟨c, rfl⟩ := hg
  exact ⟨c, rfl⟩

theorem NoNew.square {B : System} {X : Extension B} (h : NoNew X) (hm : Mild X.X)
    (s : Pair X X) : Mild s.total.X := by
  intro n hn f hf
  obtain ⟨g, hg, rfl⟩ := (h X s n hn f).mp hf
  exact pull_mem_consts s.right (hm n hn g hg)

end RigidProducts
