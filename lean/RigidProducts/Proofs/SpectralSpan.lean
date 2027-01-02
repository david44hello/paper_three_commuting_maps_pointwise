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

theorem finite_invariant_in_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (S : Submodule ℂ E) (hS : FiniteDimensional ℂ S)
    (h : ∀ v ∈ S, U v ∈ S) :
    S ≤ Submodule.span ℂ {v : E | ∃ z : ℂ, U v = z • v} := by
  let : FiniteDimensional ℂ S := hS
  let f : E →ₗ[ℂ] E := U.toLinearEquiv.toLinearMap
  let P := Submodule.span ℂ {v : E | ∃ z : ℂ, U v = z • v}
  let W : Submodule ℂ E := S ⊓ P
  have hWS : W ≤ S := inf_le_left
  have finite_of_le (A : Submodule ℂ E) (hA : A ≤ S) :
      FiniteDimensional ℂ A := by
    apply FiniteDimensional.of_injective (Submodule.inclusion hA)
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : S => (z : E)) hxy)
  let : FiniteDimensional ℂ W := finite_of_le W hWS
  have hP : P ≤ P.comap f := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨z, hz⟩
    change U x ∈ P
    rw [hz]
    exact P.smul_mem z (Submodule.subset_span ⟨z, hz⟩)
  have hW : ∀ x ∈ W, f x ∈ W := by
    intro x hx
    exact ⟨h x hx.1, hP hx.2⟩
  let g : Module.End ℂ W := f.restrict hW
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply U.injective
    exact congrArg (fun w : W => (w : E)) hxy
  have hg : Function.Surjective g :=
    LinearMap.injective_iff_surjective.mp hg_inj
  let T : Submodule ℂ E := S ⊓ Wᗮ
  have hTS : T ≤ S := inf_le_left
  let : FiniteDimensional ℂ T := finite_of_le T hTS
  have hT : ∀ x ∈ T, f x ∈ T := by
    intro x hx
    refine ⟨h x hx.1, ?_⟩
    change U x ∈ Wᗮ
    have hxo : x ∈ Wᗮ := hx.2
    rw [Submodule.mem_orthogonal] at hxo ⊢
    intro y hy
    obtain ⟨w, hw⟩ := hg ⟨y, hy⟩
    have hwy : U (w : E) = y :=
      congrArg (fun a : W => (a : E)) hw
    rw [← hwy, U.inner_map_map]
    exact hxo w w.property
  have hzero : ∀ t : T, t = 0 := by
    intro t
    by_contra ht
    let : Nontrivial T := ⟨⟨t, 0, ht⟩⟩
    let F : Module.End ℂ T := f.restrict hT
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue F
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    have hxU : U (x : E) = z • (x : E) :=
      congrArg (fun a : T => (a : E)) hx.apply_eq_smul
    have hxW : (x : E) ∈ W :=
      ⟨x.property.1, Submodule.subset_span ⟨z, hxU⟩⟩
    have hxo : (x : E) ∈ Wᗮ := x.property.2
    rw [Submodule.mem_orthogonal] at hxo
    have hx0 : (x : E) = 0 := by
      simpa only [inner_self_eq_zero] using hxo (x : E) hxW
    exact hx.2 (Subtype.ext hx0)
  have hsum : W ⊔ Wᗮ = ⊤ := W.sup_orthogonal_of_hasOrthogonalProjection
  intro x hx
  have hxsum : x ∈ W ⊔ Wᗮ := by
    rw [hsum]
    exact Submodule.mem_top
  obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hxsum
  have htS : t ∈ S := by
    simpa only [add_sub_cancel_left] using S.sub_mem hx (hWS hw)
  have ht0 : t = 0 :=
    congrArg (fun a : T => (a : E)) (hzero ⟨t, htS, ht⟩)
  rw [ht0, add_zero]
  exact hw.2

end RigidProducts
