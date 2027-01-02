-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Proofs.Section8Sparse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset

namespace ThreeCommuting

/-! ### Section 8 Upgrade: Exact `L¹` and Weighted Variation Bounds for Lemma 8.2 (`sc:cutoff`)

Proves the two quantitative integral bounds of Lemma 8.2 (`sc:cutoff`, lines 1644–1656):
1. `∫ t in (-1/r)..(1/r), |cutoffF0 r t| ≤ 12 / r² = 12 D²` (`‖F₀‖₁ ≤ C D²`).
2. `r⁻³ * ∫ t in (-1/r)..(1/r), (1 + (t / r)²) * |cutoffF0 r t| ≤ 24 / r⁹`
   (`∫ (1 + a²) d|γ|(a) ≤ C r⁻⁹ = O(ε⁻⁹)`). -/

lemma cutoffF0_integrable_abs (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    IntervalIntegrable (fun t => |cutoffF0 r t|) volume (-(1 / r)) (1 / r) := by
  -- cutoffF0 is bounded by 6/r on [-1/r, 1/r] and measurable (piecewise polynomial)
  have hmeas : Measurable (cutoffF0 r) := by
    unfold cutoffF0
    have h1 : Measurable (fun t : ℝ =>
        if t ≤ 0 then (0 : ℝ) else if t ≤ 1 then -(t ^ 3 / 6) + 3 * r ^ 2 * t
        else -(t / 2 - 1 / 3) + 3 * r ^ 2) := by
      refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
      refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
      · fun_prop
      · fun_prop
    have h2 : Measurable (fun t : ℝ =>
        if 1 / r < t then -(t - 1 / r) * (1 / r) * cutoffUPlus r + 3 * r ^ 2 * cutoffUPlus r
        else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    have h3 : Measurable (fun t : ℝ =>
        if -(1 / r) < t then -(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r
        else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    exact (h1.add h2).add h3
  have hle : -(1 / r) ≤ 1 / r := by
    have : (0 : ℝ) < 1 / r := by positivity
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine IntegrableOn.of_bound (measure_Ioc_lt_top)
    (continuous_abs.measurable.comp hmeas).aestronglyMeasurable (6 / r) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact cutoffF0_abs_le r t hr hr1 (abs_le.mpr ⟨ht.1.le, ht.2⟩)

/-- **Lemma 8.2 (`sc:cutoff`), exact `L¹` norm bound**:
`∫ t in (-D)..D, |F₀(t)| ≤ 12 D²` for `D = 1 / r`, `0 < r ≤ 1/2`. -/
theorem lemma_8_2_F0_L1_bound (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∫ t in (-(1 / r))..(1 / r), |cutoffF0 r t| ≤ 12 / r ^ 2 := by
  have hle : -(1 / r) ≤ 1 / r := by
    have : (0 : ℝ) < 1 / r := by positivity
    linarith
  have hint := cutoffF0_integrable_abs r hr hr1
  calc ∫ t in (-(1 / r))..(1 / r), |cutoffF0 r t|
      ≤ ∫ _t in (-(1 / r))..(1 / r), (6 / r) := by
        apply intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
        intro t ht
        exact cutoffF0_abs_le r t hr hr1 (abs_le.mpr ⟨ht.1, ht.2⟩)
    _ = (1 / r - -(1 / r)) * (6 / r) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 12 / r ^ 2 := by field_simp [hr.ne']; ring

/-- **Lemma 8.2 (`sc:cutoff`), exact weighted variation bound `O(r⁻⁹) = O(ε⁻⁹)`**:
For `0 < r ≤ 1/2`, `r⁻³ * ∫ t in (-1/r)..(1/r), (1 + (t / r)²) * |F₀(t)| ≤ 24 / r⁹`! -/
theorem lemma_8_2_weighted_variation_bound (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    r⁻¹ ^ (3 : ℕ) * ∫ t in (-(1 / r))..(1 / r), (1 + (t / r) ^ 2) * |cutoffF0 r t| ≤
      24 * r⁻¹ ^ (9 : ℕ) := by
  have hle : -(1 / r) ≤ 1 / r := by
    have : (0 : ℝ) < 1 / r := by positivity
    linarith
  have hwt_bound : ∀ t ∈ Set.Icc (-(1 / r)) (1 / r),
      (1 + (t / r) ^ 2) * |cutoffF0 r t| ≤ (2 / r ^ 4) * (6 / r) := by
    intro t ht
    have habs : |t| ≤ 1 / r := abs_le.mpr ht
    have htr : (t / r) ^ 2 ≤ 1 / r ^ 4 := by
      have h1 : |t / r| ≤ 1 / r ^ 2 := by
        rw [abs_div, abs_of_pos hr]
        calc |t| / r ≤ (1 / r) / r := div_le_div_of_nonneg_right habs hr.le
          _ = 1 / r ^ 2 := by field_simp [hr.ne']
      have h2 : (t / r) ^ 2 = |t / r| ^ 2 := (sq_abs _).symm
      rw [h2]
      calc |t / r| ^ 2 ≤ (1 / r ^ 2) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
        _ = 1 / r ^ 4 := by ring
    have h1_le : (1 : ℝ) ≤ 1 / r ^ 4 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have : r ≤ 1 := by linarith
      exact pow_le_one₀ hr.le this
    have hfac : 1 + (t / r) ^ 2 ≤ 2 / r ^ 4 := by
      have h2 : (2 : ℝ) / r ^ 4 = 2 * (1 / r ^ 4) := by ring
      linarith
    exact mul_le_mul hfac (cutoffF0_abs_le r t hr hr1 habs) (abs_nonneg _) (by positivity)
  have hint_prod : IntervalIntegrable (fun t => (1 + (t / r) ^ 2) * |cutoffF0 r t|)
      volume (-(1 / r)) (1 / r) := by
    have hcont : ContinuousOn (fun t : ℝ => 1 + (t / r) ^ 2) (Set.uIcc (-(1 / r)) (1 / r)) := by
      fun_prop
    exact (cutoffF0_integrable_abs r hr hr1).continuousOn_mul hcont
  calc r⁻¹ ^ (3 : ℕ) * ∫ t in (-(1 / r))..(1 / r), (1 + (t / r) ^ 2) * |cutoffF0 r t|
      ≤ r⁻¹ ^ (3 : ℕ) * ∫ _t in (-(1 / r))..(1 / r), ((2 / r ^ 4) * (6 / r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact intervalIntegral.integral_mono_on hle hint_prod intervalIntegrable_const hwt_bound
    _ = r⁻¹ ^ (3 : ℕ) * ((1 / r - -(1 / r)) * ((2 / r ^ 4) * (6 / r))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 24 * r⁻¹ ^ (9 : ℕ) := by field_simp [hr.ne']; ring

end ThreeCommuting
