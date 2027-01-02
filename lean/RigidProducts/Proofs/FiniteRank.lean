-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

theorem dimension_from_frames {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) (d : ℕ)
    (h : ∀ m : ℕ, ∀ v : Fin m → E, (∀ i, v i ∈ S) → Orthonormal ℂ v → m ≤ d) :
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ d := by
  have bound (U : Submodule ℂ E) (hUS : U ≤ S) [FiniteDimensional ℂ U] :
      Module.finrank ℂ U ≤ d := by
    let b := stdOrthonormalBasis ℂ U
    refine h _ (fun i => (b i : E)) (fun i => hUS (b i).property) ?_
    constructor
    · intro i
      exact b.orthonormal.1 i
    · intro i j hij
      exact b.orthonormal.2 hij
  have hfd : FiniteDimensional ℂ S := by
    by_contra hS
    have grow (n : ℕ) : ∃ U : Submodule ℂ E, U ≤ S ∧
        FiniteDimensional ℂ U ∧ n ≤ Module.finrank ℂ U := by
      induction n with
      | zero =>
          exact ⟨⊥, bot_le, inferInstance, Nat.zero_le _⟩
      | succ n ih =>
          obtain ⟨U, hUS, hU, hn⟩ := ih
          let : FiniteDimensional ℂ U := hU
          have hlt : U < S := by
            refine lt_of_le_of_ne hUS ?_
            intro heq
            exact hS (heq ▸ hU)
          obtain ⟨x, hxS, hxU⟩ := exists_mem_notMem_of_lt hlt
          let V : Submodule ℂ E := U ⊔ Submodule.span ℂ ({x} : Set E)
          have hVS : V ≤ S := by
            refine sup_le hUS (Submodule.span_le.mpr ?_)
            exact Set.singleton_subset_iff.mpr hxS
          have hxV : x ∈ V := by
            exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
          have hUV : U < V := by
            refine lt_of_le_of_ne (show U ≤ V from le_sup_left) ?_
            intro heq
            apply hxU
            rw [heq]
            exact hxV
          let : FiniteDimensional ℂ V := by
            unfold V
            infer_instance
          refine ⟨V, hVS, inferInstance, Nat.succ_le_of_lt ?_⟩
          exact lt_of_le_of_lt hn (Submodule.finrank_lt_finrank_of_lt hUV)
    obtain ⟨U, hUS, hU, hn⟩ := grow (d + 1)
    let : FiniteDimensional ℂ U := hU
    exact (Nat.not_succ_le_self d) (hn.trans (bound U hUS))
  let : FiniteDimensional ℂ S := hfd
  exact ⟨hfd, bound S le_rfl⟩

end RigidProducts
