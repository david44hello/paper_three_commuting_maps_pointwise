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

/-- In a complex normed space, suppose two continuous linear idempotents have
operator distance less than one and ranges of the same finite dimension.
Then the second maps the range of the first onto its own range. -/
theorem onto_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →L[ℂ] E) (hP : ∀ x, P (P x) = P x) (_hQ : ∀ x, Q (Q x) = Q x)
    (hclose : ‖Q - P‖ < 1)
    (_hfinP : FiniteDimensional ℂ (LinearMap.range P.toLinearMap))
    (hfin : FiniteDimensional ℂ (LinearMap.range Q.toLinearMap))
    (heq : Module.finrank ℂ (LinearMap.range Q.toLinearMap) =
      Module.finrank ℂ (LinearMap.range P.toLinearMap)) :
    ∀ y, ∃ x, Q (P x) = Q y := by
  let f : LinearMap.range P.toLinearMap →ₗ[ℂ] LinearMap.range Q.toLinearMap :=
    Q.toLinearMap.rangeRestrict.comp (LinearMap.range P.toLinearMap).subtype
  have hfix (z : LinearMap.range P.toLinearMap) : P (z : E) = (z : E) := by
    obtain ⟨x, hx⟩ := z.property
    change P x = (z : E) at hx
    rw [← hx]
    exact hP x
  have hf : Function.Injective f := by
    intro u v huv
    have huv' := congrArg (fun w : LinearMap.range Q.toLinearMap => (w : E)) huv
    change Q (u : E) = Q (v : E) at huv'
    apply Subtype.ext
    by_contra hne
    have hpos : 0 < ‖(u : E) - (v : E)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt := ((Q - P).le_opNorm ((u : E) - (v : E))).trans_lt
      (mul_lt_mul_of_pos_right hclose hpos)
    change ‖Q ((u : E) - (v : E)) - P ((u : E) - (v : E))‖ <
      (1 : ℝ) * ‖(u : E) - (v : E)‖ at hlt
    rw [map_sub Q, map_sub P, huv', sub_self, hfix u, hfix v,
      zero_sub, norm_neg, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hr : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact (LinearEquiv.ofInjective f hf).finrank_eq.symm.trans heq.symm
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp hr
  intro y
  obtain ⟨u, hu⟩ := hs (Q.toLinearMap.rangeRestrict y)
  obtain ⟨x, hx⟩ := u.property
  change P x = (u : E) at hx
  refine ⟨x, ?_⟩
  rw [hx]
  have hu' := congrArg (fun w : LinearMap.range Q.toLinearMap => (w : E)) hu
  exact hu'

end RigidProducts
