-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.TraceAll
public import RigidProducts.Proofs.LocalSlots
public import RigidProducts.Proofs.TotalSlots

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts
namespace GeneralSpectral

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- If all frame projections of a bounded vector vanish, its Gram vanishes.
A bounded residual orthogonal to all the slots must therefore be zero. -/
theorem full_frame_support {a : Axis C V} (hgram : GramFields a)
    (hν : V.ν = Z.law) (hest : FibreEstimates a) (hzero : a.act 0 = 0)
    (detect : ∀ u, BoundedField V u → C.D.op (a.gram u) = 0 → u = 0)
    (E : MeasurableFrame C.D.sec) (S : Slot → Submodule ℂ Z.X.H)
    [∀ j, (S j).HasOrthogonalProjection]
    (hp : ∀ j, ∃ k, BoundedField C.D.hs k ∧ (S j).starProjection = a.act k)
    (ht : ∀ u, BoundedField V u → ∀ i, ⟪(S i).starProjection u, u⟫_ℂ =
      ∫ b, Schmidt.entry C (a.gram u) b (E.vec b i) ∂B.μ)
    (f : Z.X.H) (hf : BoundedField V f) :
    (⨆ j, S j).topologicalClosure.starProjection f = f := by
  let M := (⨆ j, S j).topologicalClosure
  let u := f - M.starProjection f
  have hu : BoundedField V u := bounded_residual hν hest hzero S hp f hf
  suffices hu0 : u = 0 from (sub_eq_zero.mp hu0).symm
  apply detect u hu
  apply zero_of_slot_tests E _ (hgram u hu)
  intro i
  rw [← ht u hu i]
  have hm : (S i).starProjection u ∈ M :=
    Submodule.le_topologicalClosure _ ((le_iSup S i) ((S i).starProjection_apply_mem u))
  exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f _ hm)

/-- One diagonalization supplies all the Schmidt directions. Discard the
kernel slots and use the zero space wherever the ordered spectrum vanishes.
Each positive cut then acts by its indicator on the retained coordinates. -/
theorem schmidtLaw_of_gramFields {a : Axis C V} (hgram : GramFields a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hb : BoundedCuts C a.cut) (hν : V.ν = Z.law)
    (hest : FibreEstimates a) (hzero : a.act 0 = 0)
    (detect : ∀ u, BoundedField V u → C.D.op (a.gram u) = 0 → u = 0)
    (hrank : RankOneTensorCoordinates a) : Schmidt.Law a := by
  intro f hf hom
  have pf := hgram f hf
  obtain ⟨E, he, hn⟩ := hs.diagonalize pf hom
  obtain ⟨S, hproj, hlift, ho, htest, hact⟩ := hrank E
  have hfull := full_frame_support hgram hν hest hzero detect E S hlift htest f hf
  have htrace := slot_trace (a := a) E he hn S ho (htest f hf) hfull
  let d := C.spectrum (a.gram f)
  let R (j : ℕ) : Submodule ℂ Z.X.H := if d j = 0 then ⊥ else S (j, true)
  have hp : ∀ j, (R j).HasOrthogonalProjection := by
    intro j
    unfold R
    split
    · infer_instance
    · exact hproj _
  refine ⟨{
    e := fun b => positivePart d (E.vec b)
    eigen := ?_
    pad := Eventually.of_forall fun _ _ hz => ite_eq_left hz
    trace := htrace
    S := R
    projectable := hp
    orthogonal := ?_
    zero := fun _ hz => ite_eq_left hz
    test := ?_
    cut := ?_
  }⟩
  · filter_upwards [he, hn, E.orthonormal] with b hd hne hon
    intro j hj
    rw [positivePart, ite_eq_right hj]
    exact ⟨⟨Module.End.mem_eigenspace_iff.mpr (hd (j, true)), hne j hj⟩,
      hon.1 ⟨(j, true), hne j hj⟩⟩
  · have hle (j : ℕ) : R j ≤ S (j, true) := by
      unfold R
      split
      · exact bot_le
      · exact le_rfl
    refine OrthogonalFamily.of_pairwise fun i j hij => ?_
    have hne : (i, true) ≠ (j, true) := fun h => hij (congrArg Prod.fst h)
    change R i ≤ (R j)ᗮ
    intro x hx
    have hx' : x ∈ (S (j, true))ᗮ := ho.isOrtho hne (hle i hx)
    rw [Submodule.mem_orthogonal] at hx' ⊢
    exact fun y hy => hx' y (hle j hy)
  · intro u hu j
    by_cases hj : d j = 0
    · simp [R, positivePart, hj, Schmidt.entry]
    · simpa only [R, positivePart, ite_eq_right hj] using htest u hu (j, true)
  · intro δ hδ j v hv
    by_cases hj : d j = 0
    · have hz : v = 0 := by simpa [R, hj] using hv
      rw [hz, map_zero, smul_zero]
    have hδj := (he.cut hcut pf hom hδ).mono fun b h => h (j, true)
    have hm : v ∈ S (j, true) := by simpa only [R, ite_eq_right hj] using hv
    exact (hact _ (hb _ pf hom δ hδ).1 (j, true) (mark δ (d j) : ℂ) hδj v hm).trans
      (IsScalarTower.algebraMap_smul ℂ (mark δ (d j)) v)

end GeneralSpectral
end RigidProducts
