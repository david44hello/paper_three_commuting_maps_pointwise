-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

theorem Factor.pull_U {X B : System} (p : Factor X B) (f : B.H) :
    p.pull (B.U f) = X.U (p.pull f) := by
  change Lp.compMeasurePreserving p.π p.law (Lp.compMeasurePreserving B.T B.preserves f) =
    Lp.compMeasurePreserving X.T X.preserves (Lp.compMeasurePreserving p.π p.law f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply Subtype.ext
  exact f.val.compMeasurePreserving_congr (B.preserves.comp p.law)
    (p.law.comp X.preserves).measurable p.intertwines.symm

theorem Factor.pull_rigid_iff {X B : System} (p : Factor X B) (n : Times) (f : B.H) :
    Rigid X n (p.pull f) ↔ Rigid B n f := by
  have hpow (k : ℕ) : p.pull ((B.U ^ k) f) = (X.U ^ k) (p.pull f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' B.U, pow_succ' X.U]
      change p.pull (B.U ((B.U ^ k) f)) = X.U ((X.U ^ k) (p.pull f))
      rw [p.pull_U, ih]
  unfold Rigid
  simp only [← hpow]
  exact (p.pull.isometry.tendsto_nhds_iff (g := fun j => (B.U ^ n j) f)).symm

theorem Factor.pull_const_iff {X B : System} (p : Factor X B) (f : B.H) :
    p.pull f ∈ X.consts ↔ f ∈ B.consts := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, p.pull.injective ?_⟩
    exact hc
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

theorem Factor.trivialAt {X B : System} (p : Factor X B) {n : Times} (h : TrivialAt X n) :
    TrivialAt B n := by
  intro f hf
  exact (p.pull_const_iff f).mp (h _ ((p.pull_rigid_iff n f).mpr hf))

end RigidProducts
