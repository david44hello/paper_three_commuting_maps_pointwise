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

theorem eigen_return {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) {v : E} {z : ℂ} (hv : U v = z • v) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun j => (U ^ n j) v) atTop (𝓝 v) := by
  by_cases hv0 : v = 0
  · subst v
    refine ⟨id, tendsto_id, ?_⟩
    simp only [map_zero]
    exact tendsto_const_nhds
  have hz : ‖z‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0)
    rw [one_mul, ← norm_smul, ← hv, U.norm_map]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hmem : ∀ k : ℕ, z ^ k ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro k
    simp [Metric.mem_closedBall, dist_zero_right, norm_pow, hz]
  obtain ⟨a, _, m, hm, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  change Tendsto (fun j => z ^ m j) atTop (𝓝 a) at hlim
  have ha : ‖a‖ = 1 := by
    apply tendsto_nhds_unique hlim.norm
    change Tendsto (fun j => ‖z ^ m j‖) atTop (𝓝 (1 : ℝ))
    simp only [norm_pow, hz, one_pow]
    exact tendsto_const_nhds
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    exact zero_ne_one ha
  have hgap : ∀ j k : ℕ, m j + k ≤ m (j + k) := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (hm (Nat.lt_succ_self (j + k))))
  let n : ℕ → ℕ := fun j => m (j + j) - m j
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with j hj
    dsimp [n]
    have h := hgap j j
    omega
  have hd : Tendsto (fun j : ℕ => j + j) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with j hj
    exact le_trans hj (Nat.le_add_right j j)
  have hp : Tendsto (fun j => z ^ n j) atTop (𝓝 (1 : ℂ)) := by
    have hdiv := (hlim.comp hd).div hlim ha0
    rw [div_self ha0] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun j => ?_)
    change z ^ m (j + j) / z ^ m j = z ^ n j
    apply (div_eq_iff (pow_ne_zero (m j) hz0)).2
    have he : n j + m j = m (j + j) :=
      Nat.sub_add_cancel (hm.monotone (Nat.le_add_right j j))
    rw [← pow_add, he]
  have hpow (k : ℕ) : (U ^ k) v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' U, pow_succ z]
      change U ((U ^ k) v) = (z ^ k * z) • v
      rw [ih, map_smul, hv, mul_smul]
  refine ⟨n, hn, ?_⟩
  have hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) :=
    tendsto_const_nhds
  simpa only [hpow, one_smul] using hp.smul hc

end RigidProducts
