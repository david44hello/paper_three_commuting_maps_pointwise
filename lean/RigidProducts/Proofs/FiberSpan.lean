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

namespace RigidProducts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The sum of the first `h` translates of `Q`, starting with `Q` itself. -/
noncomputable def fiberSpan (U : E ≃ₗᵢ[ℂ] E) (Q : Submodule ℂ E) (h : ℕ) : Submodule ℂ E :=
  ⨆ i : Fin h, Q.map (U ^ i.val).toLinearEquiv.toLinearMap

theorem le_fiberSpan (U : E ≃ₗᵢ[ℂ] E) (Q : Submodule ℂ E) {h : ℕ} (hh : 0 < h) :
    Q ≤ fiberSpan U Q h := by
  unfold fiberSpan
  refine le_iSup_of_le (⟨0, hh⟩ : Fin h) ?_
  change Q ≤ Q.map (U ^ (0 : ℕ)).toLinearEquiv.toLinearMap
  rw [pow_zero]
  exact (Submodule.map_id Q).ge

/-- Applying `U` rotates the summands, with the last one returning to `Q`. -/
theorem map_fiberSpan (U : E ≃ₗᵢ[ℂ] E) (Q : Submodule ℂ E) {h : ℕ} (hh : 0 < h)
    (hret : Q.map (U ^ h).toLinearEquiv.toLinearMap = Q) :
    (fiberSpan U Q h).map U.toLinearEquiv.toLinearMap = fiberSpan U Q h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [fiberSpan, Submodule.map_iSup]
  refine (finRotate (n + 1)).iSup_congr fun i => ?_
  have step : (Q.map (U ^ i.val).toLinearEquiv.toLinearMap).map U.toLinearEquiv.toLinearMap =
      Q.map (U ^ (i.val + 1)).toLinearEquiv.toLinearMap := by
    rw [← Submodule.map_comp, pow_succ']
    rfl
  rw [step, coe_finRotate]
  split
  · subst i
    rw [Fin.val_last, hret, pow_zero]
    exact Submodule.map_id Q
  · rfl

/-- A sum of `h` finite-dimensional subspaces of dimension at most `d` has dimension
at most `h * d`, including when the family is empty. -/
theorem finiteDimensional_finrank_iSup_le {h d : ℕ} (S : Fin h → Submodule ℂ E)
    (hfin : ∀ i, FiniteDimensional ℂ (S i)) (hd : ∀ i, Module.finrank ℂ (S i) ≤ d) :
    FiniteDimensional ℂ ↥(⨆ i, S i) ∧ Module.finrank ℂ ↥(⨆ i, S i) ≤ h * d := by
  refine ⟨inferInstance, ?_⟩
  have bound (s : Finset (Fin h)) : Module.finrank ℂ ↥(s.sup S) ≤ s.card * d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm _ d]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (hd i) ih)
  rw [← Finset.sup_univ_eq_iSup S]
  simpa only [Finset.card_univ, Fintype.card_fin] using bound Finset.univ

/-- The dimension bound for translates when `Q` is finite-dimensional. -/
theorem finiteDimensional_finrank_fiberSpan_le (U : E ≃ₗᵢ[ℂ] E) (Q : Submodule ℂ E)
    [FiniteDimensional ℂ Q] (h : ℕ) :
    FiniteDimensional ℂ (fiberSpan U Q h) ∧
      Module.finrank ℂ (fiberSpan U Q h) ≤ h * Module.finrank ℂ Q := by
  refine finiteDimensional_finrank_iSup_le
    (fun i : Fin h => Q.map (U ^ i.val).toLinearEquiv.toLinearMap) ?_ ?_
  · intro i
    infer_instance
  · intro i
    exact ((U ^ i.val).toLinearEquiv.finrank_map_eq Q).le

end RigidProducts
