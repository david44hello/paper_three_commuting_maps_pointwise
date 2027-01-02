-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.HSAnalytic

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [TopologicalSpace.SeparableSpace H]

/-- Each vector is isolated in the orthonormal set by its own inner product. -/
private theorem countable_orthonormal_set {w : Set H}
    (hw : Orthonormal ℂ (Subtype.val : w → H)) : Countable w := by
  classical
  have : DiscreteTopology w := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun i => ?_
    have he : ({i} : Set w) = {j : w | ⟪(i : H), (j : H)⟫_ℂ ≠ 0} := by
      ext j
      simp [orthonormal_iff_ite.mp hw, eq_comm]
    rw [he]
    exact isOpen_ne_fun (continuous_const.inner continuous_subtypeVal) continuous_const
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Extend a finite family in the range to an ambient Hilbert basis. If the family
spans the range, self-adjointness kills all the added vectors. -/
private theorem projection_basis_sum [CompleteSpace H] (T : H →L[ℂ] H) (t : ℝ)
    (hsa : T.adjoint = T) (hid : ∀ x, T (T x) = T x)
    (hs : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℂ H),
      HasSum (fun i => ‖T (e i)‖ ^ 2) t)
    (m : ℕ) (v : Fin m → Image T) (hv : Orthonormal ℂ v) :
    (∑ i, ‖v i‖ ^ 2) ≤ t ∧
    (Submodule.span ℂ (Set.range v) = ⊤ → (∑ i, ‖v i‖ ^ 2) = t) := by
  classical
  have hfix (x : Image T) : T x = (x : H) := by
    obtain ⟨y, hy⟩ := x.property
    change T y = (x : H) at hy
    rw [← hy, hid]
  let u : Fin m → H := fun i => v i
  have hu : Orthonormal ℂ u := ⟨hv.1, hv.2⟩
  obtain ⟨w, e, hsub, he⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  have : Countable w := countable_orthonormal_set (by rw [← he]; exact e.orthonormal)
  let a : Fin m ↪ w :=
    ⟨fun i => ⟨u i, hsub (Set.mem_range_self i)⟩,
      fun _ _ h => hu.linearIndependent.injective (congrArg (Subtype.val : w → H) h)⟩
  have ha (i) : e (a i) = (v i : H) := by rw [he]; rfl
  have hsum : (∑ i, ‖v i‖ ^ 2) = ∑ j ∈ Finset.univ.map a, ‖T (e j)‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, hfix]
    rfl
  rw [hsum]
  refine ⟨sum_le_hasSum _ (fun _ _ => sq_nonneg _) (hs w e), fun hspan => ?_⟩
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) (hs w e)
  intro j hj
  have hz : (⟨T (e j), e j, rfl⟩ : Image T) = 0 := by
    refine InnerProductSpace.ext_inner_left_basis (Module.Basis.mk hv.linearIndependent hspan.ge) ?_
    intro i
    rw [Module.Basis.mk_apply, inner_zero_right]
    change ⟪(v i : H), T (e j)⟫_ℂ = 0
    rw [← T.adjoint_inner_left, hsa, hfix, ← ha]
    exact e.orthonormal.inner_eq_zero fun hij =>
      hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hij⟩)
  have ht : T (e j) = 0 := congrArg Subtype.val hz
  simp [ht]

end

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- The basis norm identity gives the projection frame on the ranges of the
realised fibre operators. -/
theorem BasisNorm.projectionFrame (A : OperatorLaws D) (h : BasisNorm A) : ProjectionFrame D := by
  intro P hP hsa hi
  obtain ⟨F, hd⟩ := D.sec.dense_parts D.sec_law
  let T := fun b => A.singular.realise.choose b P
  have hT : ∀ f, ∀ᵐ b ∂B.μ, D.sec.part b (D.op P f) = T b (D.sec.part b f) :=
    A.singular.realise.choose_spec.2.2 P hP
  have hsymm := GeneralRows.fibre_selfAdjoint A P hP hsa T hT F hd
  have hop : D.op P * D.op P = D.op P :=
    (A.mul P P hP hP).2.symm.trans (congrArg D.op hi)
  have hfix (f) : D.op P (D.op P f) = D.op P f := DFunLike.congr_fun hop f
  refine ⟨fun b => Image (T b), ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    filter_upwards [hT f] with b hb
    exact ⟨D.sec.part b f, hb.symm⟩
  filter_upwards [hd, hsymm, h P hP, ae_all_iff.mpr fun i => hT (F i),
    ae_all_iff.mpr fun i => hT (D.op P (F i))] with b hden hs hb ht htt
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (D.sec.ν b)) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ hden
  have hid (x) : T b (T b x) = T b x := by
    refine hden.induction_on x
      (isClosed_eq ((T b).continuous.comp (T b).continuous) (T b).continuous) ?_
    intro i
    rw [← ht i, ← htt i, hfix]
  exact projection_basis_sum (T b) _ hs hid hb

end RigidProducts
