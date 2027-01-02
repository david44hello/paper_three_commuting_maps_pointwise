-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Paper.Statements
public import RigidProducts.Proofs.WeakMixing
public import RigidProducts.Proofs.FullAnalysis
public import RigidProducts.Proofs.Intrinsic
public import RigidProducts.Proofs.RankReturn

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace RigidProducts
variable {B : System}

section
variable {ι : Type} {X : ι → Extension B}

private theorem coordinates (X : ι → Extension B) :
    ∃ C : ∀ i, Coordinate (X i), ∀ i, (C i).D.sec = (X i).view := by
  choose C h using fun i => ((X i).exists_pair (X i)).some.coordinate
  exact ⟨C, fun i => (h i).2⟩

/-- Proposition 5. In the relatively independent product of a nonempty finite or
countable family over a common factor, fix a sequence tending to infinity along
which only constant vectors return in each system.
Every returning product vector has pure point spectrum and admits returning
approximants in finite scalar blocks and finite tensor products of invariant
finite-rank modules over the base. -/
theorem proposition5 [Countable ι] [Nonempty ι] (p : Product X)
    (n : Times) (hn : Tendsto n atTop atTop) (ht : ∀ i, TrivialAt (X i).X n)
    (f : p.total.X.H) (hf : Rigid p.total.X n f) :
    f ∈ closure {v | p.Approximant n v} ∧ f ∈ Pure p.total.X ∧
    f ∈ (Submodule.span ℂ {v : p.total.X.H | ∃ S : Submodule ℂ p.total.X.H,
      FiniteDimensional ℂ S ∧ (∀ w ∈ S, p.total.X.U w ∈ S) ∧ v ∈ S}).topologicalClosure := by
  obtain ⟨C, he⟩ := coordinates X
  obtain ⟨hc, hp⟩ := proposition5_from_fields p C n hn ht f hf
  rw [funext he] at hc
  refine ⟨closure_mono (fun _ h => intrinsic_approximant p h) hc, hp, ?_⟩
  rwa [← pure_eq_finite_span]

/-- Theorem 1. In a nonempty finite or countable relatively independent product
of mildly mixing systems, each L² vector returning along times tending to infinity
has pure point spectrum. Mild mixing of the product is equivalent both to absence
of nonconstant eigenfunctions and to ergodicity of its Cartesian square. -/
theorem theorem1 [Countable ι] [Nonempty ι] (p : Product X)
    (hm : ∀ i, Mild (X i).X) :
    (∀ n : Times, Tendsto n atTop atTop → ∀ f, Rigid p.total.X n f → f ∈ Pure p.total.X) ∧
    (Mild p.total.X ↔ Weak p.total.X) ∧
    (Mild p.total.X ↔ Ergodic (Prod.map p.total.X.T p.total.X.T)
      (p.total.X.μ.prod p.total.X.μ)) := by
  obtain ⟨hp, hw⟩ := theorem1_from_fields p (coordinates X).choose hm
  exact ⟨hp, hw, hw.trans (weak_iff_cartesian _)⟩

/-- Corollary 6. For a nonempty finite or countable family of mildly mixing
systems over a common factor, the relatively independent product is mildly mixing
exactly when ergodic with only constant eigenfunctions. Ergodicity of the
individual relative squares suffices. -/
theorem corollary6 [Countable ι] [Nonempty ι] (p : Product X)
    (hm : ∀ i, Mild (X i).X) :
    (Mild p.total.X ↔ Ergodic p.total.X.T p.total.X.μ ∧ Weak p.total.X) ∧
    ((∀ i, ∃ s : Pair (X i) (X i), Ergodic s.total.X.T s.total.X.μ) → Mild p.total.X) := by
  rw [← ergodicL2_iff p.total.X]
  refine ⟨(corollary6_from_fields p (coordinates X).choose hm).1, ?_⟩
  intro h
  choose s hs using h
  choose C hC using fun i => (s i).coordinate
  apply (corollary6_from_fields p C hm).2
  intro i
  rw [(hC i).1]
  exact (ergodicL2_iff _).mpr (hs i)
end

section
variable {A : Extension B}

/-- Theorem 2. For a mildly mixing first system, its relative square is ergodic
exactly when, for every second extension and every sequence tending to infinity,
the returning vectors on the relative product are precisely the pullbacks of
the returning vectors of the second extension. This is also equivalent to mild
mixing of the relative square. -/
theorem theorem2 (s : Pair A A) (hm : Mild A.X) :
    (Ergodic s.total.X.T s.total.X.μ ↔ NoNew A) ∧
    (NoNew A ↔ Mild s.total.X) := by
  obtain ⟨C, hc, _⟩ := s.coordinate
  rw [← ergodicL2_iff s.total.X, ← hc]
  exact theorem2_from_fields C hm
end

section
variable {X : Extension B} {s : Pair X X} {n : Times} {P : s.total.X.H}
  {T : X.X.H →L[ℂ] X.X.H}

/-- Lemma 3. Fix a sequence of nonnegative integer times along which only
constants return on the original system. Let P be a returning L² kernel
representing an orthogonal projection of fibre rank at most d. The span of
returning kernels K with KP = K has complex dimension at most d. -/
theorem domain_dimension {d : ℕ}
    (ht : TrivialAt X.X n) (hr : Rigid s.total.X n P) (hp : s.Represents P T)
    (ha : IsStarProjection T) (hd : X.RankBound (Image T) d) :
    FiniteDimensional ℂ (s.domain n T) ∧ Module.finrank ℂ (s.domain n T) ≤ d := by
  obtain ⟨D, A, hsec, hop⟩ := Square.exists_data s
  exact intrinsic_dimension D A hsec hop ht hr hp ha hd

/-- Lemma 4. Suppose only constants return on the original system along a
sequence tending to infinity. The range of any orthogonal projection represented
by a returning L² kernel lies in an invariant finite-rank module. -/
theorem ProjectionFrame.returning_projection
    (ht : TrivialAt X.X n) (hn : Tendsto n atTop atTop)
    (hr : Rigid s.total.X n P) (hp : s.Represents P T) (ha : IsStarProjection T) :
    ∃ M, X.FiniteModule M ∧ Image T ≤ M := by
  obtain ⟨D, A, hsec, hop⟩ := Square.exists_data s
  obtain ⟨hT, _, h₁, h₂⟩ := proj_identities D A hop ht hr hp ha
  obtain ⟨_, M, hM, hle⟩ := ProjectionFrame.range_in_module A ht hn hr h₁ h₂
  rw [hsec] at hM
  rw [hT] at hle
  exact ⟨M, intrinsic_module hM, hle⟩
end

end RigidProducts
