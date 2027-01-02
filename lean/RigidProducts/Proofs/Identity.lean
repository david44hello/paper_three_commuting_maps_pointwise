-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Witness
public import RigidProducts.Proofs.Pull
public import RigidProducts.Proofs.Dynamics

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

/-- Measurable recovery almost everywhere gives a preimage of every L² vector. -/
theorem Factor.pull_surjective_of_recovery {X B : System} (p : Factor X B)
    (r : B.Ω → X.Ω) (hr : Measurable r) (h : r ∘ p.π =ᵐ[X.μ] id) :
    Function.Surjective p.pull := by
  have hpres : MeasurePreserving r B.μ X.μ := by
    refine ⟨hr, ?_⟩
    rw [← p.law.map_eq, Measure.map_map hr p.law.measurable, Measure.map_congr h,
      Measure.map_id]
  intro f
  refine ⟨Lp.compMeasurePreserving r hpres f, ?_⟩
  change Lp.compMeasurePreserving p.π p.law (Lp.compMeasurePreserving r hpres f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (hpres.comp p.law)).trans (h.fun_comp f))

variable {B : System}

/-- The base of the right coordinate recovers the left coordinate. -/
theorem Pair.right_pull_surjective_id {Y : Extension B} (p : Pair B.idExtension Y) :
    Function.Surjective p.right.pull := by
  obtain ⟨r, hr, hrec⟩ := p.generates
  refine p.right.pull_surjective_of_recovery (fun y => r (Y.base.π y, y))
    (hr.comp (Y.base.law.measurable.prodMk measurable_id)) ?_
  have he : Y.base.π ∘ p.right.π =ᵐ[p.total.X.μ] p.left.π :=
    p.right_base.trans p.left_base.symm
  filter_upwards [he, hrec] with x hx hxrec
  exact (congrArg (fun b => r (b, p.right.π x)) hx).trans hxrec

/-- The identity extension introduces no rigid vectors over any second extension. -/
theorem System.noNew_idExtension (B : System) : NoNew B.idExtension := by
  intro Y p n _ f
  constructor
  · intro hf
    obtain ⟨g, rfl⟩ := p.right_pull_surjective_id f
    exact ⟨g, (p.right.pull_rigid_iff n g).mp hf, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact (p.right.pull_rigid_iff n g).mpr hg

/-- For the identity extension of a mildly mixing base, Theorem 2 holds for every
realization of the relative square. -/
theorem theorem2_idExtension (hm : Mild B) (s : Pair B.idExtension B.idExtension) :
    (ErgodicL2 s.total.X ↔ NoNew B.idExtension) ∧
    (NoNew B.idExtension ↔ Mild s.total.X) := by
  have h := B.noNew_idExtension
  have hs : Mild s.total.X := h.square hm s
  exact ⟨⟨fun _ => h, fun _ => hs.weak.ergodic⟩, ⟨fun _ => hs, fun _ => h⟩⟩

variable {ι : Type} [Countable ι]

/-- On a common conull set the coordinate tuple is the diagonal of the base point. -/
theorem Product.base_pull_surjective_id (p : Product (fun _ : ι => B.idExtension)) :
    Function.Surjective p.total.base.pull := by
  obtain ⟨r, hr, hrec⟩ := p.generates
  have hd : Measurable (fun b : B.Ω => fun _ : ι => b) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  refine p.total.base.pull_surjective_of_recovery (fun b => r (fun _ => b)) (hr.comp hd) ?_
  have he : ∀ᵐ x ∂p.total.X.μ, ∀ i, p.total.base.π x = (p.coord i).π x :=
    ae_all_iff.mpr fun i => (p.common i).symm
  filter_upwards [he, hrec] with x hx hxrec
  exact (congrArg r (funext hx)).trans hxrec

/-- Countable products of identity extensions inherit mild mixing from the base. -/
theorem Product.mild_idExtension (p : Product (fun _ : ι => B.idExtension)) (hm : Mild B) :
    Mild p.total.X := by
  intro n hn f hf
  obtain ⟨g, rfl⟩ := p.base_pull_surjective_id f
  exact (p.total.base.pull_const_iff g).mpr
    (hm n hn g ((p.total.base.pull_rigid_iff n g).mp hf))

end RigidProducts
