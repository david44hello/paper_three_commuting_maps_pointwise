-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.ProveSubtract
public import RigidProducts.Proofs.ProveSlots
public import RigidProducts.Proofs.ConstructProjection
public import RigidProducts.Proofs.ProveTensorMap
public import RigidProducts.Proofs.FrameResolution
public import RigidProducts.Proofs.FrameTransport
public import RigidProducts.Proofs.GroupComplement
public import RigidProducts.Proofs.FromRows
public import RigidProducts.Proofs.BuildLift
public import RigidProducts.Proofs.LiftLaws
public import RigidProducts.Proofs.DualCross
public import RigidProducts.Proofs.CrossTest
public import RigidProducts.Proofs.RankMap
public import RigidProducts.Proofs.RankAdjoint

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate

namespace RigidProducts
open GeneralSpectral

variable {B : System}

section
variable {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

variable {a : Axis C V}

/-- Conditional independence gives the pairing bound. Riesz representation
then constructs the flattening, including the transport on the complementary space. -/
theorem CrossFormula.flatten (p : Factor Z.X X.X) {W : System} (q : Factor Z.X W)
    (h : CrossFormula a p q) (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) : Flattening a := by
  apply Flattening.of_indepFun p q hν hi
  intro f g hf hg
  have bf := Flattening.exists_integralBound_of_indepFun p q hν hi hf
  have bg := Flattening.exists_integralBound_of_indepFun p q hν hi hg
  exact ⟨hest.bounded_cross hf hg, h f g hf hg _ _
    bf.choose_spec.inner_operator bg.choose_spec.inner_operator⟩

end

section
variable {X Y : Extension B} {C : Coordinate X} {p : Pair X Y}

namespace Lift

variable (L : Lift p C)

def axis : Axis C p.total.view where
  act := L.act
  cross := L.cross

theorem linear : Linear L := ⟨L.add, L.smul⟩

theorem estimates : FibreEstimates L.axis where
  cross := L.bound_cross L.linear
  act P Q v hP hQ := by
    have hd : BoundedField C.D.hs (P - Q) := (MatrixEntries.bounded C).sub_mem hP hQ
    have h := L.bound _ hd v
    rw [L.linear.diff hP hQ] at h
    exact h

theorem crossFormula : CrossFormula L.axis p.left p.right := by
  intro f g hf hg F G hF hG
  rw [Flattening.eq_operator_of_integral hF, Flattening.eq_operator_of_integral hG]
  apply L.cross_test f g (L.cross f g) (L.estimates.bounded_cross hf hg)
    (L.pairing L.linear f g hg)
  intro e he P hp hr
  obtain ⟨T, hT, h⟩ := exists_rankMap p C e he
  rw [L.rank_projection e he P hp hr T hT]
  exact h f g hf hg

theorem detect (u : p.total.X.H) (hu : BoundedField p.total.view u)
    (h : C.D.op (L.axis.gram u) = 0) : u = 0 := by
  apply flatten_detect p.left p.right p.generates (Z := p.total) rfl p.indepFun u hu
  apply zero_of_comp_adjoint (X := X)
  have hbf := (Flattening.exists_integralBound_of_indepFun p.left p.right (Z := p.total)
    (V := p.total.view) rfl p.indepFun hu).choose_spec
  exact (L.crossFormula u u hu hu _ _ hbf.inner_operator hbf.inner_operator).symm.trans h

theorem act_zero : L.axis.act 0 = 0 := by
  have h := L.smul 0 (MatrixEntries.bounded C).zero_mem 0
  rw [zero_smul] at h
  exact h.trans (zero_smul ℂ (L.act 0))

theorem spectralLaws : SpectralLaws L.axis := by
  have F := L.crossFormula.flatten p.left p.right rfl L.estimates p.indepFun
  have hs := C.spectral
  have hgram := gramFields F (C.entries.compactFields hs)
  have hc := L.axis.cutAction hs
  have hb := L.axis.boundedCuts hs
  have rep : ActionRepresentation L.axis := L.representation L.cross
  have hslot := rankOneTensorCoordinates rep
    (fun k hk u hu => (L.pairing L.linear u u hu k hk).symm) (rankOne_kernel C)
    (fun u hu => (hgram u hu).1) L.smul
  have hS := schmidtLaw_of_gramFields hgram hs hc hb rfl L.estimates L.act_zero L.detect hslot
  exact {
    flatten := F
    sub_left := L.crossFormula.sub_left p.left p.right rfl L.estimates p.indepFun
    sub_right := L.crossFormula.sub_right p.left p.right rfl L.estimates p.indepFun
    estimates := L.estimates
    representation := rep
    basis := spectralBasis_of_gramFields hgram hs hc hb
    paired := combinedBases_of_gramFields hgram hs hc C.entries
    resolution := hS.eigenResolution
    cut_tr := cut_tr_of_gramFields hgram hs hc hb F
  }

end Lift

/-- The analytic data of a pair, constructed by integration in the first variable. -/
structure PairData (p : Pair X Y) (C : Coordinate X) where
  axis : Axis C p.total.view
  laws : SpectralLaws axis
  action : PairAction p C p.total.view axis

def Pair.data (p : Pair X Y) (C : Coordinate X) : PairData p C :=
  let L := (p.exists_lift C).some
  ⟨L.axis, L.spectralLaws, ⟨fun k _ hk => L.pure k hk.1⟩⟩

end

variable {ι : Type} [Fintype ι] {X : ι → Extension B}

structure TensorData (p : Product X) (C : ∀ i, Coordinate (X i)) where
  V : View B p.total.X
  law : V.ν = p.total.law
  axis : ∀ i, Axis (C i) V
  laws : ∀ i, SpectralLaws (axis i)
  elementary : ElementaryAction p C V axis

theorem TensorData.tensors {p : Product X} {C : ∀ i, Coordinate (X i)}
    (D : TensorData p C) : TensorMap p C D.V :=
  p.tensorMap C D.V D.law

/-- Splitting off each coordinate leaves another extension of the same base. -/
def Product.data (p : Product X) (C : ∀ i, Coordinate (X i)) : TensorData p C :=
  let D := fun i => (p.asPair i).data (C i)
  ⟨p.total.view, rfl, fun i => (D i).axis, fun i => (D i).laws,
    p.elementaryAction C _ (fun i => (D i).action)⟩

end RigidProducts
