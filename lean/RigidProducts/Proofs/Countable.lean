-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Block

@[expose] public section

open Filter

namespace RigidProducts

variable {B : System} {ι : Type} {X : ι → Extension B} {p : Product X}
  {V : ∀ i, View B (X i).X} {n : Times}

/-- Finite-window approximation of rigid vectors passes to the exhausted product. -/
theorem cylinders (e : Exhaustion p)
    (hfin : ∀ (w : Window p) (u : w.small.total.X.H), Rigid w.small.total.X n u →
      u ∈ closure {v | w.small.Good (fun i => V (w.idx i)) n v})
    {f : p.total.X.H} (hf : Rigid p.total.X n f) :
    f ∈ closure {v | p.Cylinder V n v} := by
  refine isClosed_closure.mem_of_tendsto (e.dense f) (Eventually.of_forall fun k => ?_)
  have hpow (m : ℕ) : e.expect k ((p.total.X.U ^ m) f) =
      ((e.stage k).small.total.X.U ^ m) (e.expect k f) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, e.intertwine, ih]
  have hr : Rigid (e.stage k).small.total.X n (e.expect k f) := by
    unfold Rigid at hf ⊢
    simpa only [Function.comp_def, hpow] using ((e.expect k).continuous.tendsto f).comp hf
  let w := e.stage k
  have hmap : Set.MapsTo w.project.pull
      {u | w.small.Good (fun i => V (w.idx i)) n u} {v | p.Cylinder V n v} := by
    intro u hu
    exact ⟨ScalarBlock.pull hu.1 w.project, w, u, hu, rfl⟩
  exact hmap.closure w.project.pull.continuous (hfin w _ hr)

/-- The closed pure point subspace contains every limit of cylinders. -/
theorem pure_of_cylinders {f : p.total.X.H} (hc : f ∈ closure {v | p.Cylinder V n v}) :
    f ∈ Pure p.total.X := by
  have hclosed : IsClosed (Pure p.total.X : Set p.total.X.H) := isClosed_closure
  refine closure_minimal ?_ hclosed hc
  intro v hv
  exact ScalarBlock.pure hv.1

end RigidProducts
