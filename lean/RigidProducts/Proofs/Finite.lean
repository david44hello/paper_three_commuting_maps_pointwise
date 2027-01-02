-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Inputs
public import RigidProducts.Proofs.TensorTransport
public import RigidProducts.Proofs.Action
public import RigidProducts.Proofs.Cutoff
public import RigidProducts.Proofs.Gram
public import RigidProducts.Proofs.Folding
public import RigidProducts.Proofs.TensorStable
public import RigidProducts.Proofs.TensorSupport
public import RigidProducts.Proofs.TensorRank
public import RigidProducts.Proofs.Closure
public import RigidProducts.Proofs.AxisCommutation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {A Z : Extension B} {C : Coordinate A} {V : View B Z.X}
    {a : Axis C V} {n : Times}

/-- A single coordinate cutoff, for an arbitrary remaining factor. -/
theorem SpectralLaws.cut_module (L : SpectralLaws a)
    (ht : TrivialAt A.X n) (hn : Tendsto n atTop atTop)
    {f : Z.X.H} (hf : Rigid Z.X n f) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ j, C.spectrum (a.gram f) j ≠ δ) :
    ∃ d N, C.D.Proj (a.cut δ (a.gram f)) d ∧
      Rigid C.square.total.X n (a.cut δ (a.gram f)) ∧
      C.D.sec.FiniteModule N ∧ Image (C.D.op (a.cut δ (a.gram f))) ≤ N := by
  have hb := A.base.trivialAt ht
  obtain ⟨d, hp⟩ := L.basis.cut_rank.spectral L.resolution.diagonal.trace f δ ⟨_, uniform_return V hb f hf⟩
    (L.gram_homogeneous hb hf) hd
  have hr := L.rigid_cut hb hf (L.rigid_gram hb hf) (L.gram_homogeneous hb hf) hd ha
  obtain ⟨N, hN, hi⟩ := returning_projection C.ops ht hn hp hr
  exact ⟨d, N, hp, hr, hN, hi⟩

variable {ι : Type} [Fintype ι] {X : ι → Extension B} {p : Product X}
    {F : ∀ i, Coordinate (X i)} (D : TensorData p F)

/-- A finite product cutoff is rigid. Polarization on the resulting tensor
module puts it inside a finite-dimensional invariant scalar subspace. -/
theorem TensorData.good_fold (hb : TrivialAt B n) (f : p.total.X.H)
    (hf : Rigid p.total.X n f) (l : List ι) (hl : ∀ i, i ∈ l)
    (P : ∀ i, (F i).K) (d : ι → ℕ) (N : ∀ i, Submodule ℂ (X i).X.H)
    (hp : ∀ i, (F i).D.Proj (P i) (d i))
    (hr : ∀ i, Rigid (F i).square.total.X n (P i))
    (hm : ∀ i, (F i).D.sec.FiniteModule (N i))
    (hi : ∀ i, Image ((F i).D.op (P i)) ≤ N i) :
    p.Good (fun i => (F i).D.sec) n (folded (fun i => (D.axis i).act (P i)) l f) := by
  let R := fun i => (D.axis i).act (P i)
  have hv : Rigid p.total.X n (folded R l f) := by
    clear hl
    induction l with
    | nil => exact hf
    | cons i l ih => exact (D.laws i).rigid_act hb (hp i) (D.elementary.act_tr i _ _ (hp i)) (hr i) ih
  have hfix := folded_fixed R (D.elementary.commute P d hp)
    (fun i => (D.laws i).representation.idem _ _ (hp i)) l f
  have hmem : folded R l f ∈ tensor p N :=
    tensor_mono p hi (D.elementary.action.support P d hp _ fun i => hfix i (hl i))
  choose r hfit using fun i => (hm i).fits
  have hsmall := D.tensors.rank (fun h => h.closure) N r hfit
  have hdim := D.V.scalar_dimension hb
    (show tensor p N ⊓ returning p.total.X n ≤ returning p.total.X n from inf_le_right)
    (hsmall.mono inf_le_left)
  exact ⟨scalarBlock_of_dim (tensor_stable p N fun i => (hm i).1) hdim.1 hmem hv,
    N, hm, hmem⟩

include D

/-- Proposition 5 for a finite, nonempty family, on a single sequence. -/
theorem TensorData.finite_approx [Nonempty ι] (hn : Tendsto n atTop atTop)
    (ht : ∀ i, TrivialAt (X i).X n) {f : p.total.X.H} (hf : Rigid p.total.X n f) :
    f ∈ closure {v | p.Good (fun i => (F i).D.sec) n v} := by
  have hb := (X (Classical.arbitrary ι)).base.trivialAt (ht _)
  obtain ⟨δ, hd, _, hδ, ha⟩ := common_thresholds
    (fun i => (F i).spectrum ((D.axis i).gram f))
  let P := fun k i => (D.axis i).cut (δ k) ((D.axis i).gram f)
  choose d N hp hr hm hi using
    fun k i => (D.laws i).cut_module (ht i) hn hf (hd k) (ha k i)
  let R := fun k i => (D.axis i).act (P k i)
  let l := (Finset.univ : Finset ι).toList
  have htend : Tendsto (fun k => folded (R k) l f) atTop (𝓝 f) :=
    folded_tendsto R (fun k i => (D.laws i).representation.pyth _ _ (hp k i))
      (fun k => D.elementary.commute _ _ (hp k)) (fun k i => (D.laws i).representation.idem _ _ (hp k i)) l f
      (fun i => (D.laws i).loss_zero hb hf ((D.laws i).gram_homogeneous hb hf) δ hd hδ)
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun k =>
    D.good_fold hb f hf l (by simp [l]) (P k) (d k) (N k) (hp k) (hr k) (hm k) (hi k))

end RigidProducts
