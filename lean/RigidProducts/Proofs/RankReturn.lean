-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Return
public import RigidProducts.Proofs.RankParseval
public import RigidProducts.Proofs.FromRows
public import RigidProducts.Proofs.Orthogonality

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

variable {D : Kernels s} {n : Times} {P : s.total.X.H}

/-- A returning projection has constant fibre rank almost everywhere.
Its global squared norm determines the common rank, including rank zero. -/
theorem RankTrace.constant_rank (T : RankTrace D) (ht : TrivialAt B n)
    (hr : Rigid s.total.X n P) (ha : D.adj P = P) (hi : D.right P P = P) :
    ∃ d : ℕ, (d : ℝ) = ‖P‖ ^ 2 ∧
      ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (D.sec.ν b)),
        (∀ f ∈ Image (D.op P), ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b) ∧
        ∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) = d := by
  obtain ⟨S, hmem, htrace⟩ := T P ⟨_, uniform_return D.hs ht P hr⟩ ha hi
  have hdim : ∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧
      (Module.finrank ℂ (S b) : ℝ) = ‖P‖ ^ 2 := by
    filter_upwards [htrace, D.hs.ae_norm ht hr] with b hb he
    exact ⟨hb.1, by rw [hb.2, he]⟩
  obtain ⟨b₀, _, h₀⟩ := hdim.exists
  refine ⟨Module.finrank ℂ (S b₀), h₀, S, hmem, ?_⟩
  filter_upwards [hdim] with b hb
  exact ⟨hb.1, Nat.cast_injective (hb.2.trans h₀.symm)⟩

/-- The common rank supplies the uniform bound required by `Kernels.Proj`. -/
theorem RankTrace.proj_of_return (T : RankTrace D) (ht : TrivialAt B n)
    (hr : Rigid s.total.X n P) (ha : D.adj P = P) (hi : D.right P P = P) :
    ∃ d, D.Proj P d := by
  obtain ⟨d, _, S, hmem, hdim⟩ := T.constant_rank ht hr ha hi
  refine ⟨d, ⟨_, uniform_return D.hs ht P hr⟩, ha, hi, S, ?_, hmem⟩
  exact hdim.mono fun _ hb => ⟨hb.1, hb.2.le⟩

/-- Lemma 4 with the rank bound deduced from the projection trace identity. -/
theorem ProjectionFrame.range_in_module (A : OperatorLaws D)
    (ht : TrivialAt X.X n) (hn : Tendsto n atTop atTop)
    (hr : Rigid s.total.X n P) (ha : D.adj P = P) (hi : D.right P P = P) :
    IsStarProjection (D.op P) ∧ ∃ N, D.sec.FiniteModule N ∧ Image (D.op P) ≤ N := by
  obtain ⟨d, hp⟩ := A.projectionFrame.rankTrace.proj_of_return (X.base.trivialAt ht) hr ha hi
  exact ⟨A.op_isStarProjection hp, RigidProducts.returning_projection A ht hn hp hr⟩

end RigidProducts
