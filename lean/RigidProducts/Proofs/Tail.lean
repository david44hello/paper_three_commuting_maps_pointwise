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

theorem trace_tail_zero (a : ℕ → ℝ) (hn : ∀ i, 0 ≤ a i) (hs : Summable a)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∑' i, if a i ≤ δ k then a i else 0) atTop (𝓝 0) := by
  suffices h : Tendsto (fun k => ∑' i, if a i ≤ δ k then a i else 0) atTop
      (𝓝 (∑' _i : ℕ, (0 : ℝ))) by
    simpa using h
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro i
    apply tendsto_const_nhds.congr'
    by_cases hi : a i = 0
    · filter_upwards with k
      simp [hi]
    · have hpos : 0 < a i := lt_of_le_of_ne (hn i) (Ne.symm hi)
      filter_upwards [hδ.eventually (Iio_mem_nhds hpos)] with k hk
      have hk' : δ k < a i := hk
      simp [not_le.mpr hk']
  · filter_upwards with k
    intro i
    change ‖(if a i ≤ δ k then a i else 0)‖ ≤ a i
    split_ifs
    · exact (Real.norm_of_nonneg (hn i)).le
    · simpa using hn i

open Set Real Cardinal in
private lemma exists_outside_countable_Ioo (s : Set ℝ) (hs : s.Countable)
    {l u : ℝ} (hlu : l < u) :
    ∃ x : ℝ, x ∈ Set.Ioo l u ∧ x ∉ s := by
  by_contra! h
  have hc : (Set.Ioo l u).Countable :=
    hs.mono (fun x hx => h x hx)
  have hz : volume (Set.Ioo l u) = 0 := hc.measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)).ne' hz

theorem common_thresholds {ι : Type} [Countable ι] (a : ι → ℕ → ℝ) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 < δ k) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k i j, a i j ≠ δ k := by
  let b : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hb : StrictAnti b := by
    apply strictAnti_nat_of_succ_lt
    intro k
    dsimp [b]
    apply one_div_lt_one_div_of_lt
    · positivity
    · push_cast
      linarith
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hchoose : ∀ k : ℕ, ∃ x : ℝ,
      x ∈ Set.Ioo (b (k + 1)) (b k) ∧ x ∉ Set.range (Function.uncurry a) := by
    intro k
    exact exists_outside_countable_Ioo _ (Set.countable_range (Function.uncurry a))
      (hb (Nat.lt_succ_self k))
  choose δ hmem hout using hchoose
  have hpos : ∀ k, 0 < δ k := by
    intro k
    have h : 0 < b (k + 1) := by
      dsimp [b]
      positivity
    exact h.trans (hmem k).1
  refine ⟨δ, hpos, strictAnti_nat_of_succ_lt ?_, ?_, ?_⟩
  · intro k
    exact (hmem (k + 1)).2.trans (hmem k).1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb0
      (fun k => (hpos k).le) (fun k => (hmem k).2.le)
  · intro k i j hij
    exact hout k ⟨(i, j), hij⟩

end RigidProducts
