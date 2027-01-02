-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralProjection
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.LinearOp

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- A kernel for one frame slot, including the fibres where the slot vanishes. -/
private structure SlotKernel (E : MeasurableFrame C.D.sec) (i : Slot) (P : C.K) : Prop where
  bounded : BoundedField C.D.hs P
  part : ∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) =
    ⟪E.vec b i, C.D.sec.part b u⟫_ℂ • E.vec b i
  test : ∀ k : C.K, BoundedField C.D.hs k →
    ⟪P, k⟫_ℂ = ∫ b, Schmidt.entry C k b (E.vec b i) ∂B.μ

variable {E : MeasurableFrame C.D.sec} {i : Slot} {P : C.K}

private theorem SlotKernel.adj (s : SlotKernel E i P) : C.D.adj P = P := by
  have hb := BoundedAdjoints.of_conj_swap (D := C.D) C.ops.transpose P s.bounded
  apply C.ops.faith _ _ hb s.bounded
  rw [C.ops.adj_op _ s.bounded]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, (inner_integral C u (C.D.op P v)).2,
    (inner_integral C (C.D.op P u) v).2]
  apply integral_congr_ae
  filter_upwards [s.part u, s.part v] with b hu hv
  rw [hu, hv, inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

/-- A fibre eigenvalue on this slot gives a scalar product identity for kernels. -/
private theorem SlotKernel.mul (s : SlotKernel E i P) {k : C.K}
    (hk : BoundedField C.D.hs k) {z : ℂ}
    (hz : ∀ᵐ b ∂B.μ, field C k b (E.vec b i) = z • E.vec b i) :
    C.D.right P k = z • P := by
  have hbound : BoundedField C.D.hs (z • P) := by
    obtain ⟨c, hc⟩ := s.bounded
    refine ⟨‖z‖ * c, ?_⟩
    filter_upwards [hc, C.D.hs.part_smul z P] with b hb hs
    rw [hs, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg z)
  apply C.ops.faith _ _ (C.ops.prod_bound k P hk s.bounded) hbound
  rw [(C.ops.mul k P hk s.bounded).2, C.ops.formula.smul z P s.bounded]
  apply ContinuousLinearMap.ext
  intro u
  change C.D.op k (C.D.op P u) = z • C.D.op P u
  apply ext_inner_right ℂ
  intro v
  rw [(inner_integral C _ v).2, (inner_integral C (z • C.D.op P u) v).2]
  apply integral_congr_ae
  filter_upwards [C.ops.singular.realise.choose_spec.2.2 k hk (C.D.op P u),
    C.D.sec.part_smul z (C.D.op P u), s.part u, hz] with b hop hs hp he
  rw [hop, hs, hp, map_smul, he, smul_comm]

/-- The slot kernel fixes its own vector and kills every other frame vector. -/
private theorem SlotKernel.on_frame (s : SlotKernel E i P) (j : Slot) :
    ∀ᵐ b ∂B.μ, field C P b (E.vec b j) = (if i = j then (1 : ℂ) else 0) • E.vec b j := by
  obtain ⟨u, hu⟩ := E.measurable j
  filter_upwards [hu, C.ops.singular.realise.choose_spec.2.2 P s.bounded u, s.part u,
    E.orthonormal] with b he hop hp ho
  rw [he] at hop hp
  rw [← hop, hp]
  by_cases hij : i = j
  · subst j
    by_cases hi : E.vec b i = 0
    · simp [hi]
    have hn : ‖E.vec b i‖ = 1 := ho.1 ⟨i, hi⟩
    rw [ite_eq_left rfl, inner_self_eq_one_of_norm_eq_one hn]
  rw [ite_eq_right hij]
  by_cases hi : E.vec b i = 0
  · simp [hi]
  by_cases hj : E.vec b j = 0
  · simp [hj]
  have hzero : ⟪E.vec b i, E.vec b j⟫_ℂ = 0 :=
    ho.inner_eq_zero (show (⟨i, hi⟩ : {l // E.vec b l ≠ 0}) ≠ ⟨j, hj⟩ from
      fun h => hij (congrArg Subtype.val h))
  rw [hzero, zero_smul, zero_smul]

/-- Tensor the rank-one kernels of a measurable frame with the identity.
Their ranges give the orthogonal coordinates and the diagonal tests. -/
theorem rankOneTensorCoordinates {a : Axis C V} (rep : ActionRepresentation a)
    (h : ∀ k, BoundedField C.D.hs k → ∀ u, BoundedField V u →
      ⟪a.act k u, u⟫_ℂ = ⟪k, a.gram u⟫_ℂ)
    (r : ∀ e : X.X.H, Uniform C.D.sec e 1 →
      ∃ P : C.K, BoundedField C.D.hs P ∧
        (∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) =
          ⟪C.D.sec.part b e, C.D.sec.part b u⟫_ℂ • C.D.sec.part b e) ∧
        ∀ k : C.K, BoundedField C.D.hs k → ⟪P, k⟫_ℂ = ⟪e, C.D.op k e⟫_ℂ)
    (hgram : ∀ u, BoundedField V u → BoundedField C.D.hs (a.gram u))
    (ha : ∀ k, BoundedField C.D.hs k → ∀ z : ℂ, a.act (z • k) = z • a.act k) :
    RankOneTensorCoordinates a := by
  intro E
  have exists_slot (i : Slot) : ∃ P : C.K, SlotKernel E i P := by
    obtain ⟨e, he⟩ := E.measurable i
    have hu : Uniform C.D.sec e 1 := by
      filter_upwards [he, E.norm_le_one i] with b hb hn
      rwa [hb]
    obtain ⟨P, hp, hop, ht⟩ := r e hu
    refine ⟨P, hp, ?_, ?_⟩
    · intro u
      filter_upwards [he, hop u] with b hb hpart
      rw [hpart, hb]
    · intro k hk
      rw [ht k hk, (inner_integral C e (C.D.op k e)).2]
      apply integral_congr_ae
      filter_upwards [he, C.ops.singular.realise.choose_spec.2.2 k hk e] with b hb hpart
      rw [hpart, hb]
      rfl
  choose P s using exists_slot
  let S (i : Slot) := Image (a.act (P i))
  have hact (k : C.K) (hk : BoundedField C.D.hs k) (i : Slot) (z : ℂ)
      (hz : ∀ᵐ b ∂B.μ, field C k b (E.vec b i) = z • E.vec b i) :
      (a.act k).comp (a.act (P i)) = z • a.act (P i) := by
    rw [← rep.mul k (P i) hk (s i).bounded, (s i).mul hk hz, ha _ (s i).bounded]
  have proj (i : Slot) : ∃ (_ : (S i).HasOrthogonalProjection),
      a.act (P i) = (S i).starProjection := by
    apply isStarProjection_iff_eq_starProjection_range.mp
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
    · change (a.act (P i)).comp (a.act (P i)) = a.act (P i)
      rw [hact (P i) (s i).bounded i _ ((s i).on_frame i), ite_eq_left rfl, one_smul]
    · rw [← rep.adj _ (s i).bounded, (s i).adj]
  have hp : ∀ i, (S i).HasOrthogonalProjection := fun i => (proj i).choose
  refine ⟨S, hp, fun j => ⟨P j, (s j).bounded, (proj j).choose_spec.symm⟩, ?_, ?_, ?_⟩
  · refine OrthogonalFamily.of_pairwise fun i j hij => ?_
    apply Submodule.starProjection_comp_starProjection_eq_zero_iff.mp
    rw [← (proj i).choose_spec, ← (proj j).choose_spec]
    rw [hact (P i) (s i).bounded j _ ((s i).on_frame j), ite_eq_right hij]
    exact zero_smul ℂ (a.act (P j))
  · intro u hu i
    rw [← (proj i).choose_spec, h _ (s i).bounded u hu, (s i).test _ (hgram u hu)]
  · intro k hk i z hz v hv
    obtain ⟨u, rfl⟩ := hv
    exact DFunLike.congr_fun (hact k hk i z hz) u

end RigidProducts.GeneralSpectral
