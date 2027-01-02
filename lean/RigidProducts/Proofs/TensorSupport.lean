-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Commuting
public import RigidProducts.Proofs.PairDensity
public import RigidProducts.Proofs.ProductDensity

@[expose] public section

open MeasureTheory

namespace RigidProducts

/-- Linearity extends the generator rule to the span, and continuity extends it
to the whole space when that span is dense. -/
private theorem mem_closedSpan_of_dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s t : Set E} (T : E →L[ℂ] E) (hd : Dense (Submodule.span ℂ s : Set E))
    (hT : ∀ x ∈ s, T x ∈ t) (v : E) :
    T v ∈ (Submodule.span ℂ t).topologicalClosure := by
  have hspan : Submodule.span ℂ s ≤ (Submodule.span ℂ t).comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    change T x ∈ Submodule.span ℂ t
    exact Submodule.subset_span (hT x hx)
  have hc : IsClosed (T ⁻¹' closure (Submodule.span ℂ t : Set E)) :=
    isClosed_closure.preimage T.continuous
  refine closure_minimal ?_ hc (hd v)
  intro x hx
  change T x ∈ closure (Submodule.span ℂ t : Set E)
  exact subset_closure (hspan hx)

variable {B : System}

section Product

variable {ι : Type} [Fintype ι] {X : ι → Extension B}

variable {p : Product X} {C : ∀ i, Coordinate (X i)} {V : View B p.total.X}
    {axis : ∀ i, Axis (C i) V}

/-- Every full fold takes values in the tensor product of the coordinate ranges. -/
theorem TensorAction.folded_mem_tensor (h : TensorAction p C V axis)
    (P : ∀ i, (C i).K) (d : ι → ℕ) (hp : ∀ i, (C i).D.Proj (P i) (d i))
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l) (v : p.total.X.H) :
    folded (fun i => (axis i).act (P i)) l v ∈ tensor p (fun i => Image ((C i).D.op (P i))) := by
  refine mem_closedSpan_of_dense (folded (fun i => (axis i).act (P i)) l) (p.dense_bounded_tensors (fun i => (C i).D.sec) (fun i => (C i).D.sec_law)) ?_ v
  rintro w ⟨f, hf, hw⟩
  exact ⟨fun i => (C i).D.op (P i) (f i), fun i => ⟨f i, rfl⟩,
    h.on_pure P d hp l hn hl f hf w hw⟩

/-- A common fixed vector is unchanged by a full fold in any order. -/
theorem TensorAction.support (h : TensorAction p C V axis)
    (P : ∀ i, (C i).K) (d : ι → ℕ) (hp : ∀ i, (C i).D.Proj (P i) (d i))
    (v : p.total.X.H) (hv : ∀ i, (axis i).act (P i) v = v) :
    v ∈ tensor p (fun i => Image ((C i).D.op (P i))) := by
  have hfix (l : List ι) : folded (fun i => (axis i).act (P i)) l v = v := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [folded_cons_apply, ih, hv i]
  have hmem := h.folded_mem_tensor P d hp Finset.univ.toList
    (Finset.nodup_toList _) (by simp) v
  rwa [hfix] at hmem

end Product

section Pair

variable {A Y : Extension B}

variable {p : Pair A Y} {C : Coordinate A} {V : View B p.total.X} {axis : Axis C V}

theorem PairAction.support (h : PairAction p C V axis)
    (P : C.K) (d : ℕ) (hp : C.D.Proj P d) (v : p.total.X.H) :
    axis.act P v ∈ (Submodule.span ℂ {w : p.total.X.H |
      ∃ u ∈ Image (C.D.op P), ∃ g : Y.X.H,
        ∀ᵐ x ∂p.total.X.μ, w x = u (p.left.π x) * g (p.right.π x)}).topologicalClosure := by
  refine mem_closedSpan_of_dense (axis.act P) (p.dense_tensors C) ?_ v
  rintro w ⟨f, hf, g, hw⟩
  exact ⟨C.D.op P f, ⟨f, rfl⟩, g, h.on_pure P d hp f hf g w hw⟩

end Pair

end RigidProducts
