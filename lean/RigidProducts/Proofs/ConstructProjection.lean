-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.ProjectSection
public import RigidProducts.Proofs.RankOneKernel
public import RigidProducts.Proofs.FrameTransport
public import RigidProducts.Proofs.ChooseCut

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts
open GeneralSpectral
variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- A finite sum of actual rank-one kernels gives the cut kernel. -/
theorem Axis.isCut (a : Axis C V) (hs : SingleFieldSpectralTheorem C.D.sec)
    (k : C.K) (hp : PositiveField C k) (hom : C.Homogeneous k) (δ : ℝ) (hδ : 0 < δ) :
    C.IsCut δ k (a.cut δ k) := by
  classical
  have h : ∃ P, C.IsCut δ k P := chooseCut C hs k hp hom δ hδ (finite_kernel C)
  rw [Axis.cut, dite_eq_left h]
  exact h.choose_spec

theorem Axis.cutAction (a : Axis C V) (hs : SingleFieldSpectralTheorem C.D.sec) :
    CutAction C a.cut := fun k hp hom δ hδ => (a.isCut hs k hp hom δ hδ).2

theorem Axis.boundedCuts (a : Axis C V) (hs : SingleFieldSpectralTheorem C.D.sec) :
    BoundedCuts C a.cut := by
  intro k hp hom δ hδ
  have h := (a.isCut hs k hp hom δ hδ).1
  exact ⟨h, BoundedAdjoints.of_conj_swap C.ops.transpose _ h⟩

/-- The full module's orthogonal projection is represented by a sum of at most
d rank-one kernels. Faithfulness gives both projection identities and uniqueness. -/
theorem Coordinate.projectionLaw (C : Coordinate X) (hs : SingleFieldSpectralTheorem C.D.sec) :
    ProjectionLaw C.D := by
  constructor
  rintro M ⟨d, hM⟩
  change C.D.sec.Full M d at hM
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  have hrange : Image M.starProjection = M := M.range_starProjection
  obtain ⟨e, he, hm⟩ := projection_expansion C hs hM
  obtain ⟨k, hk, hsum⟩ := finite_kernel C d e he
  have hop : C.D.op k = M.starProjection := by
    apply ContinuousLinearMap.ext
    intro f
    apply eq_of_parts C.D.sec
    filter_upwards [hm f, hsum f] with b h₁ h₂
    exact h₂.trans h₁.symm
  refine ⟨k, ⟨hk, ?_, ?_, ?_⟩, ?_⟩
  · apply C.ops.faith _ _ (BoundedAdjoints.of_conj_swap C.ops.transpose k hk) hk
    rw [C.ops.adj_op k hk, hop, (isSelfAdjoint_starProjection M).adjoint_eq]
  · apply C.ops.faith _ _ (C.ops.covariance.prod_bound k k hk hk) hk
    rw [(C.ops.mul k k hk hk).2, hop]
    exact M.isIdempotentElem_starProjection
  · rw [hop, hrange]
  · rintro l ⟨hl, hal, hil, hr⟩
    apply C.ops.faith _ _ hl hk
    rw [hop]
    obtain ⟨_, heq⟩ := C.ops.op_eq_starProjection_of_bounded hl hal hil
    subst M
    exact heq

end RigidProducts
