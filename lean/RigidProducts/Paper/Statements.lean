-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Finite
public import RigidProducts.Proofs.Countable
public import RigidProducts.Proofs.BaseTensor
public import RigidProducts.Proofs.PairBase
public import RigidProducts.Proofs.Dynamics
public import RigidProducts.Proofs.Exhaust
public import RigidProducts.Proofs.WindowDensity
public import RigidProducts.Proofs.ChooseWindows
public import RigidProducts.Proofs.FieldMeas

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {ι : Type} {X : ι → Extension B} {p : Product X}
    {C : ∀ i, Coordinate (X i)}

/-- Proposition 5. The sequence is fixed before imposing the condition on
the coordinates. Approximants have finite coordinate support over the base. -/
theorem proposition5_from_fields [Countable ι] [Nonempty ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (n : Times) (hn : Tendsto n atTop atTop) (ht : ∀ i, TrivialAt (X i).X n)
    (f : p.total.X.H) (hf : Rigid p.total.X n f) :
    f ∈ closure {v | p.Cylinder (fun i => (C i).D.sec) n v} ∧ f ∈ Pure p.total.X := by
  have hc : f ∈ closure {v | p.Cylinder (fun i => (C i).D.sec) n v} := by
    obtain ⟨tower⟩ := p.windowTower
    apply cylinders tower.toWindowChain.toExhaustion _ hf
    intro w u hu
    let : NeZero w.m := ⟨w.pos.ne'⟩
    exact (w.small.data (fun i => C (w.idx i))).finite_approx hn (fun i => ht (w.idx i)) hu
  exact ⟨hc, pure_of_cylinders hc⟩

/-- Theorem 1. Pure point spectrum and the spectral criterion for mild mixing
of a nonempty finite or countable relatively independent product. -/
theorem theorem1_from_fields [Countable ι] [Nonempty ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (hm : ∀ i, Mild (X i).X) :
    (∀ n : Times, Tendsto n atTop atTop → ∀ f, Rigid p.total.X n f → f ∈ Pure p.total.X) ∧
    (Mild p.total.X ↔ Weak p.total.X) := by
  have hp : ∀ n : Times, Tendsto n atTop atTop → ∀ f, Rigid p.total.X n f → f ∈ Pure p.total.X :=
    fun n hn f hf => (proposition5_from_fields p C n hn (fun i => hm i n hn) f hf).2
  exact ⟨hp, Mild.weak, fun hw => hw.mild_of_pure hp⟩

/-- Corollary 6, including the sufficient condition on all relative squares. -/
theorem corollary6_from_fields [Countable ι] [Nonempty ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (hm : ∀ i, Mild (X i).X) :
    (Mild p.total.X ↔ ErgodicL2 p.total.X ∧ Weak p.total.X) ∧
    ((∀ i, ErgodicL2 (C i).square.total.X) → Mild p.total.X) := by
  refine ⟨⟨fun h => ⟨h.weak.ergodic, h.weak⟩, fun h => (theorem1_from_fields p C hm).2.mpr h.2⟩, ?_⟩
  intro he n hn f hf
  have hc := (proposition5_from_fields p C n hn (fun i => hm i n hn) f hf).1
  have hb : f ∈ BaseSpace p.total := by
    refine closure_minimal ?_ (base_closed p.total) hc
    rintro v ⟨_, w, u, ⟨_, M, hM, hu⟩, rfl⟩
    exact cylinder_base w (tensor_base w.small M (fun i =>
      invariant_is_base (C (w.idx i)).ops ((C (w.idx i)).modules (C (w.idx i)).spectral) (he (w.idx i)) (hM i)) hu)
  obtain ⟨g, rfl⟩ := hb
  have ht := (X (Classical.arbitrary ι)).base.trivialAt (hm _ n hn)
  exact (p.total.base.pull_const_iff g).mpr (ht g ((p.total.base.pull_rigid_iff n g).mp hf))

variable {A : Extension B} {F : Coordinate A}

/-- Section 4. Only the first extension is assumed mildly mixing. -/
theorem arbitrary_second (F : Coordinate A)
    (hm : Mild A.X) (he : ErgodicL2 F.square.total.X) : NoNew A := by
  intro Y q n hn f
  constructor
  · intro hf
    let T := q.data F
    let a := T.axis
    have hb := A.base.trivialAt (hm n hn)
    obtain ⟨δ, hd, _, hδ, ha⟩ := common_thresholds
      (fun _ : Unit => F.spectrum (a.gram f))
    let r := fun k => a.act (a.cut (δ k) (a.gram f)) f
    have hr : ∀ k, r k ∈ LinearMap.range q.right.pull.toLinearMap := by
      intro k
      obtain ⟨d, N, hp, _, hN, hi⟩ := T.laws.cut_module (hm n hn) hn hf (hd k) (ha k ())
      exact T.right_range hp (hi.trans (invariant_is_base F.ops (F.modules F.spectral) he hN)) f
    have ht : Tendsto r atTop (𝓝 f) := by
      have hl := T.laws.loss_zero hb hf (T.laws.gram_homogeneous hb hf) δ hd hδ
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hl.eventually (gt_mem_nhds (pow_pos hε 2))] with k hk
      rw [dist_comm, dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hk
    obtain ⟨g, hg⟩ := q.right.closed_range.mem_of_tendsto ht (Eventually.of_forall hr)
    exact ⟨g, (q.right.pull_rigid_iff n g).mp (by rw [show q.right.pull g = f from hg]; exact hf), hg⟩
  · rintro ⟨g, hg, rfl⟩
    exact (q.right.pull_rigid_iff n g).mpr hg

/-- Theorem 2. Equivalence of relative weak mixing, preservation of each
rigid subspace for every second extension, and mild mixing of the square. -/
theorem theorem2_from_fields (F : Coordinate A)
    (hm : Mild A.X) :
    (ErgodicL2 F.square.total.X ↔ NoNew A) ∧
    (NoNew A ↔ Mild F.square.total.X) := by
  have h1 := arbitrary_second F hm
  have h2 : NoNew A → Mild F.square.total.X := fun h => h.square hm F.square
  have h3 : Mild F.square.total.X → ErgodicL2 F.square.total.X := fun h => h.weak.ergodic
  exact ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

end RigidProducts
