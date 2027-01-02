-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.MakeSquare
public import RigidProducts.Proofs.Return

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {n : Times}
  {P : s.total.X.H} {T : X.X.H →L[ℂ] X.X.H}

private theorem op_of_represents (D : Kernels s)
    (hop : D.op = Flattening.operator s.left s.right) (hp : s.Represents P T) :
    D.op P = T := by
  rw [hop]
  symm
  apply Flattening.eq_operator_of_integral
  exact hp

/-- Rigidity bounds the kernel, so faithfulness transfers the projection
identities from the represented operator to the kernel. -/
theorem proj_identities (D : Kernels s) (A : OperatorLaws D)
    (hop : D.op = Flattening.operator s.left s.right)
    (ht : TrivialAt X.X n) (hr : Rigid s.total.X n P) (hp : s.Represents P T)
    (ha : IsStarProjection T) :
    D.op P = T ∧ BoundedField D.hs P ∧ D.adj P = P ∧ D.right P P = P := by
  have hPT := op_of_represents D hop hp
  have hb : BoundedField D.hs P := ⟨_, uniform_return D.hs (X.base.trivialAt ht) P hr⟩
  refine ⟨hPT, hb, ?_, ?_⟩
  · apply A.faith _ _ (BoundedAdjoints.of_conj_swap A.transpose P hb) hb
    rw [A.adj_op P hb, hPT]
    exact ContinuousLinearMap.isSelfAdjoint_iff'.mp ha.2
  · apply A.faith _ _ (A.prod_bound P P hb hb) hb
    rw [(A.mul P P hb hb).2, hPT]
    exact ha.1

/-- Every generator of the intrinsic domain is fixed by right multiplication
by the kernel. The dimension bound therefore descends from the row space. -/
theorem intrinsic_dimension (D : Kernels s) (A : OperatorLaws D)
    (hsec : D.sec = X.view) (hop : D.op = Flattening.operator s.left s.right)
    {d : ℕ} (ht : TrivialAt X.X n) (hr : Rigid s.total.X n P) (hp : s.Represents P T)
    (ha : IsStarProjection T) (hd : X.RankBound (Image T) d) :
    FiniteDimensional ℂ (s.domain n T) ∧ Module.finrank ℂ (s.domain n T) ≤ d := by
  obtain ⟨hPT, hb, hadj, hid⟩ := proj_identities D A hop ht hr hp ha
  have hproj : D.Proj P d := by
    refine ⟨hb, hadj, hid, ?_⟩
    rw [hsec, hPT]
    obtain ⟨S, hdim, hmem⟩ := hd
    refine ⟨S, hdim, fun f hf => ?_⟩
    filter_upwards [hmem f hf, X.view.represent f] with b hv hf'
    obtain ⟨v, hv, he⟩ := hv
    have heq : X.view.part b f = v := Lp.ext (hf'.trans he.symm)
    rwa [heq]
  have hle : s.domain n T ≤ D.J n P := by
    apply Submodule.span_le.mpr
    rintro k ⟨hk, L, hL, hcomp⟩
    have hbk : BoundedField D.hs k := ⟨_, uniform_return D.hs (X.base.trivialAt ht) k hk⟩
    refine mem_domain.mpr ⟨hk, ?_⟩
    apply A.faith _ _ (A.prod_bound k P hbk hb) hbk
    rw [(A.mul k P hbk hb).2, hPT, op_of_represents D hop hL]
    exact hcomp
  obtain ⟨hfin, hdim⟩ := row_dimension_bound A ht hproj
  exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hdim⟩

end RigidProducts
