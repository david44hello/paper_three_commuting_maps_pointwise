-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Frames
public import RigidProducts.Proofs.Ranges
public import RigidProducts.Proofs.Subspaces
public import RigidProducts.Proofs.Algebra
public import RigidProducts.Proofs.Block
public import RigidProducts.Proofs.RankWitness
public import RigidProducts.Proofs.RowSupport
public import RigidProducts.Proofs.GeneralRows
public import RigidProducts.Proofs.DenseFibres
public import RigidProducts.Proofs.ConstructProjection
public import RigidProducts.Proofs.LinearOp

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}
  {n : Times} {P : s.total.X.H} {d : ℕ}

theorem uniform_return {Y : System} (V : View B Y) (ht : TrivialAt B n)
    (f : Y.H) (hf : Rigid Y n f) : Uniform V f ‖f‖ :=
  (V.ae_norm ht hf).mono fun _ he => he.le

theorem OperatorLaws.rows (A : OperatorLaws D) : RowComposition D :=
  A.rowComposition (D.sec.dense_parts D.sec_law)

theorem Coordinate.modules (C : Coordinate X)
    (hs : GeneralSpectral.SingleFieldSpectralTheorem C.D.sec) : ModuleLaws C.D :=
  ⟨C.ops.rows, C.projectionLaw hs⟩

/-- Lemma 3. Equip the rows with their L² norms, then polarize. -/
theorem row_dimension_bound (A : OperatorLaws D) (ht : TrivialAt X.X n) (hp : D.Proj P d) :
    FiniteDimensional ℂ (D.J n P) ∧ Module.finrank ℂ (D.J n P) ≤ d :=
  D.rows.scalar_dimension ht (show D.J n P ≤ returning s.total.X n from inf_le_left)
    ((A.rows.witness.rows P d hp).mono inf_le_right)

theorem mem_domain {k : s.total.X.H} :
    k ∈ D.J n P ↔ Rigid s.total.X n k ∧ D.right P k = k := by
  change (_ ∧ D.right P k - k = 0) ↔ _
  rw [sub_eq_zero]
  rfl

private theorem bound (ht : TrivialAt B n) {k : s.total.X.H} (hk : Rigid s.total.X n k) :
    BoundedField D.hs k := ⟨_, uniform_return D.hs ht k hk⟩

private theorem op_dist (A : OperatorLaws D) (ht : TrivialAt B n)
    {k l : s.total.X.H} (hk : Rigid s.total.X n k) (hl : Rigid s.total.X n l) :
    ‖D.op k - D.op l‖ ≤ ‖k-l‖ := by
  have hs : Rigid s.total.X n (k-l) := (returning _ n).sub_mem hk hl
  have h := A.formula.add _ _ (bound ht hs) (bound ht hl)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
  exact (A.estimate _ _ (uniform_return D.hs ht _ hs)).1

private def evaluate (A : OperatorLaws D) (ht : TrivialAt B n) (P : s.total.X.H) :
    D.J n P →ₗ[ℂ] (X.X.H →L[ℂ] X.X.H) where
  toFun k := D.op k
  map_add' k l := A.formula.add k l (bound ht k.property.1) (bound ht l.property.1)
  map_smul' z k := A.formula.smul z k (bound ht k.property.1)

private def compress (A : OperatorLaws D) (ht : TrivialAt B n) (hp : D.Proj P d)
    (hr : Rigid s.total.X n P) (h : ℕ) : D.J n P →ₗ[ℂ] D.J n P where
  toFun k := by
    let u := (s.total.X.U ^ h) (k : s.total.X.H)
    have hu : Rigid s.total.X n u := rigid_pow k.property.1 h
    have ha := A.rigid_mul (uniform_return D.hs ht) hu hr
    refine ⟨D.right P u, mem_domain.mpr ⟨ha, ?_⟩⟩
    have ht' := A.rigid_mul (uniform_return D.hs ht) ha hr
    apply A.faith _ _ (bound ht ht') (bound ht ha)
    have hid := (A.mul P P hp.1 hp.1).2
    rw [hp.2.2.1] at hid
    rw [(A.mul _ _ (bound ht ha) hp.1).2, (A.mul _ _ (bound ht hu) hp.1).2,
      mul_assoc, ← hid]
  map_add' k l := by apply Subtype.ext; simp
  map_smul' z k := by apply Subtype.ext; simp

private theorem compress_range (A : OperatorLaws D) (ht : TrivialAt B n)
    (hp : D.Proj P d) (hr : Rigid s.total.X n P) {h : ℕ}
    (hc : ‖(s.total.X.U ^ h) P - P‖ < 1) (k : D.J n P) :
    Image (D.op (compress A ht hp hr h k)) =
      (Image (D.op k)).map (X.X.U ^ h).toLinearEquiv.toLinearMap := by
  let U := s.total.X.U ^ h
  have hk := (mem_domain.mp k.property)
  have htK := bound (D := D) ht (rigid_pow hk.1 h)
  have htP := bound (D := D) ht (rigid_pow hr h)
  have hprod : D.op (U k) * D.op (U P) = D.op (U k) := by
    rw [← (A.mul _ _ htK htP).2, ← A.covariance.tr_mul A _ _ h (bound ht hk.1) hp.1, hk.2]
  change Image (D.op (D.right P (U k))) = _
  rw [(A.mul _ _ htK hp.1).2, ← A.covariance.tr_range _ h (bound ht hk.1)]
  exact range_mul_of_near _ _ _ hprod ((op_dist A ht (rigid_pow hr h) hr).trans_lt hc)

/-- Lemma 4. Right compression after a short return preserves ranges.
It gives an injective endomorphism of the finite-dimensional domain space,
so all the translated ranges together generate exactly the original sum. -/
theorem returning_projection (A : OperatorLaws D)
    (ht : TrivialAt X.X n) (hn : Tendsto n atTop atTop)
    (hp : D.Proj P d) (hr : Rigid s.total.X n P) :
    ∃ N, D.sec.FiniteModule N ∧ Image (D.op P) ≤ N := by
  have hb := X.base.trivialAt ht
  have := (row_dimension_bound A ht hp).1
  have hclose : ∀ᶠ j in atTop, ‖(s.total.X.U ^ n j) P - P‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (show Tendsto (fun j => (s.total.X.U ^ n j) P) atTop (𝓝 P) from hr).eventually
        (Metric.ball_mem_nhds P zero_lt_one)
  obtain ⟨j, hj, hc⟩ := ((hn.eventually (eventually_gt_atTop 0)).and hclose).exists
  let T := compress A hb hp hr (n j)
  let F := evaluate A hb P
  let Q := ⨆ k : D.J n P, Image (D.op k)
  have hfit : D.sec.Fits Q (Module.finrank ℂ (D.J n P) * d) := by
    refine fits_ranges D.sec F d ?_ (fun S h => D.sec.fits_iSup S h)
    intro k
    have hk := mem_domain.mp k.property
    have hm := A.rows.pointAction.rank_mul A P d hp k (bound hb hk.1)
    rw [hk.2] at hm
    exact hm
  have him (k : D.J n P) : Image (D.op (T k)) =
      (Image (D.op k)).map (X.X.U ^ n j).toLinearEquiv.toLinearMap :=
    compress_range A hb hp hr hc k
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro k hk
    have he := him k
    rw [hk] at he
    have hzero : D.op 0 = 0 := F.map_zero
    have he' : D.op k = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have hh : (X.X.U ^ n j) (D.op k x) ∈ Image (D.op ((0 : D.J n P) : s.total.X.H)) :=
        he.ge ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := hh
      change D.op 0 z = _ at hz
      rw [hzero] at hz
      change 0 = (X.X.U ^ n j) (D.op k x) at hz
      change D.op k x = 0
      apply (X.X.U ^ n j).injective
      rw [map_zero]
      exact hz.symm
    apply Subtype.ext
    exact A.faith _ _ (bound hb k.property.1)
      (bound hb ((returning _ n).zero_mem)) (he'.trans hzero.symm)
  have hsur := LinearMap.injective_iff_surjective.mp hinj
  have ret : Q.map (X.X.U ^ n j).toLinearEquiv.toLinearMap = Q := by
    unfold Q
    rw [Submodule.map_iSup]
    simp_rw [← him]
    exact hsur.iSup_comp (fun k : D.J n P => Image (D.op k))
  obtain ⟨N, hN, hQN⟩ := invariant_cover D Q hfit hj ret
  refine ⟨N, hN, le_trans ?_ hQN⟩
  exact le_iSup (fun k : D.J n P => Image (D.op k)) ⟨P, mem_domain.mpr ⟨hr, hp.2.2.1⟩⟩

end RigidProducts
