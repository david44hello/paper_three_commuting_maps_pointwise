-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Dynamics.Ergodic.Function
public import RigidProducts.Defs.Registry

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

/-- The Koopman fixed space consists of constants exactly when the system is ergodic. -/
theorem ergodicL2_iff (X : System) : ErgodicL2 X ↔ Ergodic X.T X.μ := by
  constructor
  · intro h
    apply Ergodic.of_preimage_eq X.preserves
    intro s hs hinv
    let f := indicatorConstLp 2 hs (measure_ne_top X.μ s) (1 : ℂ)
    have he : f =ᵐ[X.μ] s.indicator (1 : X.Ω → ℂ) := indicatorConstLp_coeFn
    have hfix : X.U f = f := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving f X.preserves).trans ?_
      refine (X.preserves.quasiMeasurePreserving.ae_eq_comp he).trans ?_
      refine EventuallyEq.trans ?_ he.symm
      refine Eventually.of_forall fun x => ?_
      rw [Function.comp_apply, ← Set.indicator_comp_right, hinv, Pi.one_comp]
    obtain ⟨c, hc⟩ := h f hfix
    have hconst : ∀ᵐ x ∂X.μ, f x = c := by
      rw [← hc]
      exact Lp.coeFn_const 2 X.μ c
    rw [EventuallyEmptyOrUniv, eventuallyConst_iff_exists_eventuallyEq]
    refine ⟨c = 1, ?_⟩
    filter_upwards [he, hconst] with x hx hcx
    rw [← Set.indicator_eq_one_iff_mem ℂ, ← hx, hcx]
  · intro h f hf
    have hu : X.U f =ᵐ[X.μ] f ∘ X.T := Lp.coeFn_compMeasurePreserving f X.preserves
    rw [hf] at hu
    obtain ⟨c, hc⟩ := h.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable f) hu.symm
    exact ⟨c, Lp.ext ((Lp.coeFn_const 2 X.μ c).trans hc.symm)⟩

end RigidProducts
