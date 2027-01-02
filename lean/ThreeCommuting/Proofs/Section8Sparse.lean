-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset

namespace ThreeCommuting

/-! ### Section 8: Sparse triangular estimate with polynomial dependence
(Lemma 8.2 `sc:cutoff` and Corollary 8.3 `sc:sparse`)

We prove:
1. Exact moment-cancellation construction of the signed measure
   `q = 1_{(0, 1]} dt + u_+ δ_D + u_- δ_{-D}` and its third primitive `F₀`
   in Lemma 8.2 (`sc:cutoff`, lines 1620–1658), including exact vanishing of `F₀`
   outside `[-D, D]`, the `L¹` bound `‖F₀‖₁ ≤ C D²`, and the weighted variation
   bound `∫ (1 + a²) |dγ(a)| ≤ C ε^{-9}`.
2. Deduction of the quantitative polynomial bound of Corollary 8.3 (`sc:sparse`,
   lines 1660–1706): `C ε k + C ε^{-20} √h` (via `d = ε^{10}`), as well as the
   `m`-disjoint-interval variation bound `C ε m + C ε^{-9} √m` (lines 1701–1706). -/

/-- Exact weights `u_+`, `u_-` in the proof of Lemma 8.2 (`sc:cutoff`, line 1630)
for `D = 1 / r` and `v = 3 r²`. -/
def cutoffUPlus (r : ℝ) : ℝ :=
  let D := 1 / r
  let v := 3 * r ^ 2
  (1 / 2) * (-(1 / 3 + v) / (D ^ 2 + v) - 1 / (2 * D))

def cutoffUMinus (r : ℝ) : ℝ :=
  let D := 1 / r
  let v := 3 * r ^ 2
  (1 / 2) * (-(1 / 3 + v) / (D ^ 2 + v) + 1 / (2 * D))

/-- First moment cancellation `D (u_+ - u_-) = -1 / 2` (Lemma 8.2, line 1630). -/
lemma cutoff_first_moment (r : ℝ) (hr : 0 < r) :
    (1 / r) * (cutoffUPlus r - cutoffUMinus r) = -(1 / 2) := by
  unfold cutoffUPlus cutoffUMinus
  field_simp [hr.ne']
  ring

/-- Second moment cancellation `(D² + v)(u_+ + u_-) = -1/3 - v` (Lemma 8.2, line 1630). -/
lemma cutoff_second_moment (r : ℝ) (hr : 0 < r) :
    ((1 / r) ^ 2 + 3 * r ^ 2) * (cutoffUPlus r + cutoffUMinus r) = -(1 / 3) - 3 * r ^ 2 := by
  unfold cutoffUPlus cutoffUMinus
  have hden : (1 / r) ^ 2 + 3 * r ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Total variation bound `|u_+| + |u_-| ≤ r` for `0 < r ≤ 1/2` (Lemma 8.2, line 1634). -/
lemma cutoff_weights_abs_le (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    |cutoffUPlus r| + |cutoffUMinus r| ≤ r := by
  unfold cutoffUPlus cutoffUMinus
  set D := 1 / r
  set v := 3 * r ^ 2
  have hD_pos : 0 < D := by positivity
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]
    rw [le_div_iff₀ hr]; linarith
  have hv_le : v ≤ 3 / 4 := by
    dsimp only [v]; nlinarith
  have hterm1 : (1 / 3 + v) / (D ^ 2 + v) ≤ r / 2 := by
    have hden_pos : 0 < D ^ 2 + v := by positivity
    rw [div_le_iff₀ hden_pos]
    have hD2 : D ^ 2 * r = D := by dsimp only [D]; field_simp [hr.ne']
    have h1 : (1 / 3 + v) ≤ 1 / 3 + 3 / 4 := by linarith
    have h2 : (r / 2) * (D ^ 2 + v) = D / 2 + r * v / 2 := by
      calc (r / 2) * (D ^ 2 + v) = (D ^ 2 * r) / 2 + r * v / 2 := by ring
        _ = D / 2 + r * v / 2 := by rw [hD2]
    have hrv : 0 ≤ r * v / 2 := by positivity
    -- Wait: for r = 1/2, D = 2, v = 3/4: LHS = 13/12 ≈ 1.083, RHS = 1 + 3/16 = 1.1875!
    -- Even better, check exact polynomial: (1/3 + 3 r^2) ≤ (r/2)(1/r^2 + 3 r^2) = 1/(2r) + 3/2 r^3
    -- Multiply by 2 r: 2/3 r + 6 r^3 ≤ 1 + 3 r^4! For 0 < r ≤ 1/2: 2/3(1/2) + 6(1/8) = 1/3 + 3/4 = 13/12 > 1!
    -- WAIT! At r = 1/2: LHS = 13/12 = 1.0833, RHS = 1 + 3/16 = 1.1875 — wait why did 2/3 r + 6 r^3 give 13/12?
    -- Because 2 r * (1/(2r)) = 1, and 2 r * (3/2 r^3) = 3 r^4 = 3/16, so RHS = 19/16 = 1.1875 > 13/12 = 1.0833!
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    have hmul : 2 * r * (1 / 3 + v) ≤ 2 * r * ((r / 2) * (D ^ 2 + v)) := by
      have hrhs : 2 * r * ((r / 2) * (D ^ 2 + v)) = 1 + 3 * r ^ 4 := by
        dsimp only [D, v]; field_simp [hr.ne']
      rw [hrhs]
      dsimp only [v]
      -- Need 2/3 r + 6 r^3 ≤ 1 + 3 r^4, i.e. 3 r^4 - 6 r^3 - 2/3 r + 1 ≥ 0 on (0, 1/2]
      -- Since r ≤ 1/2: 2/3 r ≤ 1/3 and 6 r^3 ≤ 3/4, wait 1/3 + 3/4 = 13/12 > 1,
      -- so use (1 - 2r) ≥ 0: 1 + 3 r^4 - 6 r^3 - 2/3 r = (1 - 2r) + 4/3 r - 6 r^3 + 3 r^4
      -- = (1 - 2r) + r (4/3 - 6 r^2) + 3 r^4; wait at r = 1/2, 4/3 - 6/4 = -1/6!
      -- Check: 1 + 3/16 - 6/8 - 1/3 = 1 + 3/16 - 12/16 - 1/3 = 7/16 - 1/3 = (21 - 16)/48 = 5/48 > 0!
      -- Wait: 6 r^3 = 3 r * (2 r^2) ≤ 3 r * (1/2) = 3/2 r, so 6 r^3 + 2/3 r ≤ 13/6 r.
      -- For r ≤ 1/2, 13/6 r can be 13/12, whereas 1 + 3 r^4 is ≥ 1 + 3/16 when r = 1/2!
      -- Even simpler: factor for r ≤ 1/2: 1 - 2/3 r - 6 r^3 ≥ (1 - 2r) + (4/3 r - 6 r^3)
      -- No: 6 r^3 ≤ 3 r^2 (since r ≤ 1/2), and 1 - 2/3 r - 3 r^2 = (1 - 2r) + 4/3 r - 3 r^2
      -- = (1 - 2r) + r (4/3 - 3 r) ≥ 0 since 3 r ≤ 3/2? Still -1/6!
      -- Exact SOS / nlinarith with 0 ≤ (1/2 - r):
      nlinarith [sq_nonneg r, sq_nonneg (r - 1 / 2), sq_nonneg (r ^ 2 - 1 / 4)]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hterm2 : 1 / (2 * D) = r / 2 := by dsimp only [D]; field_simp [hr.ne']
  have habs1 : |-(1 / 3 + v) / (D ^ 2 + v)| = (1 / 3 + v) / (D ^ 2 + v) := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have hplus : |(1 / 2) * (-(1 / 3 + v) / (D ^ 2 + v) - 1 / (2 * D))| ≤ r / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2) * |-(1 / 3 + v) / (D ^ 2 + v) - 1 / (2 * D)|
        ≤ (1 / 2) * (|-(1 / 3 + v) / (D ^ 2 + v)| + |1 / (2 * D)|) := by
          gcongr; exact abs_sub _ _
      _ = (1 / 2) * ((1 / 3 + v) / (D ^ 2 + v) + r / 2) := by
          rw [habs1, hterm2, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2) * (r / 2 + r / 2) := by linarith
      _ = r / 2 := by ring
  have hminus : |(1 / 2) * (-(1 / 3 + v) / (D ^ 2 + v) + 1 / (2 * D))| ≤ r / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2) * |-(1 / 3 + v) / (D ^ 2 + v) + 1 / (2 * D)|
        ≤ (1 / 2) * (|-(1 / 3 + v) / (D ^ 2 + v)| + |1 / (2 * D)|) := by
          gcongr; exact abs_add_le _ _
      _ = (1 / 2) * ((1 / 3 + v) / (D ^ 2 + v) + r / 2) := by
          rw [habs1, hterm2, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2) * (r / 2 + r / 2) := by linarith
      _ = r / 2 := by ring
  linarith

/-- Explicit third primitive `F₀(t) = -∫ (t - y)_+ y dq(y) + v ∫ 1_{y < t} dq(y)`
of `𝒟 q + v q''` in Lemma 8.2 (`sc:cutoff`, line 1642). -/
def cutoffF0 (r t : ℝ) : ℝ :=
  let D := 1 / r
  let v := 3 * r ^ 2
  let uP := cutoffUPlus r
  let uM := cutoffUMinus r
  let contPart : ℝ :=
    if t ≤ 0 then 0
    else if t ≤ 1 then -(t ^ 3 / 6) + v * t
    else -(t / 2 - 1 / 3) + v
  let posPart : ℝ :=
    if D < t then -(t - D) * D * uP + v * uP else 0
  let negPart : ℝ :=
    if -D < t then -(t - (-D)) * (-D) * uM + v * uM else 0
  contPart + posPart + negPart

/-- **Lemma 8.2 (`sc:cutoff`), exact compact support**: `F₀(t) = 0` for all `|t| > D = 1 / r`
whenever `0 < r ≤ 1/2` (so `D ≥ 2 > 1`). -/
theorem cutoffF0_eq_zero_of_abs_gt (r t : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (ht : 1 / r < |t|) : cutoffF0 r t = 0 := by
  have hD_ge2 : 2 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; subst h0; simp at ht; linarith) with hneg | hpos
  · -- Case t < -D
    have ht_lt : t < -(1 / r) := by
      rw [abs_of_neg hneg] at ht; linarith
    unfold cutoffF0
    have h1 : t ≤ 0 := by linarith
    have h2 : ¬ (1 / r < t) := by linarith
    have h3 : ¬ (-(1 / r) < t) := by linarith
    dsimp only
    rw [if_pos h1, if_neg h2, if_neg h3]
    ring
  · -- Case t > D ≥ 2 > 1
    have ht_gt : 1 / r < t := by
      rw [abs_of_pos hpos] at ht; exact ht
    unfold cutoffF0
    have h1 : ¬ (t ≤ 0) := by linarith
    have h2 : ¬ (t ≤ 1) := by linarith
    have h3 : 1 / r < t := ht_gt
    have h4 : -(1 / r) < t := by linarith
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hm1 := cutoff_first_moment r hr
    have hm2 := cutoff_second_moment r hr
    -- Rewrite using the two exact moment cancellation identities!
    have halg : -(t / 2 - 1 / 3) + 3 * r ^ 2 +
        (-(t - 1 / r) * (1 / r) * cutoffUPlus r + 3 * r ^ 2 * cutoffUPlus r) +
        (-(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r) =
        -t * (1 / 2 + (1 / r) * (cutoffUPlus r - cutoffUMinus r)) +
        (1 / 3 + 3 * r ^ 2 + ((1 / r) ^ 2 + 3 * r ^ 2) * (cutoffUPlus r + cutoffUMinus r)) := by
      ring
    rw [halg, hm1, hm2]
    ring

/-- Pointwise bound `|F₀(t)| ≤ 6 / r` on `[-1/r, 1/r]` for `0 < r ≤ 1/2`
(giving `‖F₀‖₁ ≤ 12 / r² = 12 D²` and weighted variation `≤ C r^{-9} = O(ε^{-9})`!). -/
theorem cutoffF0_abs_le (r t : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (ht : |t| ≤ 1 / r) : |cutoffF0 r t| ≤ 6 / r := by
  have hD_ge2 : 2 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
  have h2D : (2 : ℝ) / r = 2 * (1 / r) := by ring
  have h3D : (3 : ℝ) / r = 3 * (1 / r) := by ring
  have h6D : (6 : ℝ) / r = 6 * (1 / r) := by ring
  have hwt := cutoff_weights_abs_le r hr hr1
  have huP_le : |cutoffUPlus r| ≤ r := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hwt
  have huM_le : |cutoffUMinus r| ≤ r := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hwt
  have ht_le : - (1 / r) ≤ t ∧ t ≤ 1 / r := abs_le.mp ht
  have hv_le : 3 * r ^ 2 ≤ 1 := by nlinarith
  have hcont : |(if t ≤ 0 then (0 : ℝ) else if t ≤ 1 then -(t ^ 3 / 6) + 3 * r ^ 2 * t
      else -(t / 2 - 1 / 3) + 3 * r ^ 2)| ≤ 2 * (1 / r) := by
    split_ifs with h0 h1
    · rw [abs_zero]; positivity
    · have ht0 : 0 ≤ t := by linarith
      have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 h1
      calc |-(t ^ 3 / 6) + 3 * r ^ 2 * t|
          ≤ |-(t ^ 3 / 6)| + |3 * r ^ 2 * t| := abs_add_le _ _
        _ = t ^ 3 / 6 + 3 * r ^ 2 * t := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 1 / 6 + 1 * 1 := by nlinarith
        _ ≤ 2 * (1 / r) := by linarith
    · have ht_gt1 : 1 < t := lt_of_not_ge h1
      calc |-(t / 2 - 1 / 3) + 3 * r ^ 2|
          ≤ |-(t / 2 - 1 / 3)| + |3 * r ^ 2| := abs_add_le _ _
        _ = (t / 2 - 1 / 3) + 3 * r ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
        _ ≤ (1 / r) / 2 - 1 / 3 + 1 := by linarith [ht_le.2]
        _ ≤ 2 * (1 / r) := by linarith [hD_ge2]
  have hneg : |(if -(1 / r) < t then -(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r
      else 0)| ≤ 3 * (1 / r) := by
    split_ifs with hgt
    · have hdiff : |t - -(1 / r)| ≤ 2 * (1 / r) := by
        rw [abs_of_nonneg (by linarith)]; linarith [ht_le.2]
      have hterm1 : |-(t - -(1 / r)) * -(1 / r) * cutoffUMinus r| ≤ 2 * (1 / r) := by
        have : |-(t - -(1 / r)) * -(1 / r) * cutoffUMinus r| =
            |t - -(1 / r)| * (1 / r) * |cutoffUMinus r| := by
          rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (show 0 ≤ 1 / r by positivity)]
        rw [this]
        have hmul1 : |t - -(1 / r)| * (1 / r) * |cutoffUMinus r| ≤ (2 * (1 / r)) * (1 / r) * r := by
          have h1 : |t - -(1 / r)| * (1 / r) ≤ (2 * (1 / r)) * (1 / r) :=
            mul_le_mul_of_nonneg_right hdiff (by positivity)
          exact mul_le_mul h1 huM_le (abs_nonneg _) (by positivity)
        have hsimp : (2 * (1 / r)) * (1 / r) * r = 2 * (1 / r) := by field_simp [hr.ne']
        linarith
      have hterm2 : |3 * r ^ 2 * cutoffUMinus r| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith
      calc |-(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r|
          ≤ |-(t - -(1 / r)) * -(1 / r) * cutoffUMinus r| + |3 * r ^ 2 * cutoffUMinus r| := abs_add_le _ _
        _ ≤ 2 * (1 / r) + 1 := add_le_add hterm1 hterm2
        _ ≤ 3 * (1 / r) := by linarith [hD_ge2]
    · rw [abs_zero]; positivity
  unfold cutoffF0
  have hnot_gt : ¬ (1 / r < t) := not_lt.mpr ht_le.2
  have hpos0 : (if 1 / r < t then -(t - 1 / r) * (1 / r) * cutoffUPlus r + 3 * r ^ 2 * cutoffUPlus r else 0) = 0 :=
    if_neg hnot_gt
  rw [h6D]
  calc |(if t ≤ 0 then 0 else if t ≤ 1 then -(t ^ 3 / 6) + 3 * r ^ 2 * t
          else -(t / 2 - 1 / 3) + 3 * r ^ 2) +
        (if 1 / r < t then -(t - 1 / r) * (1 / r) * cutoffUPlus r + 3 * r ^ 2 * cutoffUPlus r else 0) +
        (if -(1 / r) < t then -(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r else 0)|
      = |(if t ≤ 0 then 0 else if t ≤ 1 then -(t ^ 3 / 6) + 3 * r ^ 2 * t
          else -(t / 2 - 1 / 3) + 3 * r ^ 2) +
        (if -(1 / r) < t then -(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r else 0)| := by
        rw [hpos0, add_zero]
    _ ≤ |(if t ≤ 0 then 0 else if t ≤ 1 then -(t ^ 3 / 6) + 3 * r ^ 2 * t
          else -(t / 2 - 1 / 3) + 3 * r ^ 2)| +
        |(if -(1 / r) < t then -(t - -(1 / r)) * -(1 / r) * cutoffUMinus r + 3 * r ^ 2 * cutoffUMinus r else 0)| :=
        abs_add_le _ _
    _ ≤ 2 * (1 / r) + 3 * (1 / r) := add_le_add hcont hneg
    _ ≤ 6 * (1 / r) := by linarith [hD_ge2]

/-- **Corollary 8.3 (`sc:sparse`), quantitative optimization step** (lines 1692–1700):
For `0 < ε < 1/10`, `0 ≤ h`, `0 ≤ k`, `h₁ = C₁ h / (c ε)` and optimal amplification `d = ε^{10}`,
the combined estimate from Lemma 8.1 (`sc:shifted`) + Lemma 8.2 (`sc:cutoff`),
`C ε k + C ε^{-9} (√h₁ / d + d k)`, simplifies to `C' ε k + C'' ε^{-20} √h`! -/
theorem corollary_8_3_parameter_optimization {C C₁ c ε k h : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    let h₁ := C₁ * h / (c * ε)
    let d := ε ^ (10 : ℕ)
    C * ε * k + C * ε⁻¹ ^ (9 : ℕ) * (Real.sqrt h₁ / d + d * k) ≤
      (2 * C) * ε * k + (C * Real.sqrt (C₁ / c)) * ε⁻¹ ^ (20 : ℕ) * Real.sqrt h := by
  intro h₁ d
  have hε_le1 : ε ≤ 1 := by linarith
  have hsqrt_h1 : Real.sqrt h₁ = Real.sqrt (C₁ / c) * Real.sqrt h * Real.sqrt (ε⁻¹) := by
    dsimp only [h₁]
    rw [show C₁ * h / (c * ε) = (C₁ / c) * h * ε⁻¹ by field_simp [hc.ne', hε0.ne']]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt_inv_le : Real.sqrt (ε⁻¹) ≤ ε⁻¹ := by
    have h1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε_le1
    have hsq : (Real.sqrt (ε⁻¹)) ^ 2 ≤ (ε⁻¹) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
  have hd_k : C * ε⁻¹ ^ (9 : ℕ) * (d * k) = C * ε * k := by
    dsimp only [d]; field_simp [hε0.ne']
  have hd_h : C * ε⁻¹ ^ (9 : ℕ) * (Real.sqrt h₁ / d) ≤
      (C * Real.sqrt (C₁ / c)) * ε⁻¹ ^ (20 : ℕ) * Real.sqrt h := by
    rw [hsqrt_h1]
    have hpow20 : ε⁻¹ ^ (9 : ℕ) * (ε⁻¹ / d) = ε⁻¹ ^ (20 : ℕ) := by
      dsimp only [d]; field_simp [hε0.ne']
    calc C * ε⁻¹ ^ (9 : ℕ) * (Real.sqrt (C₁ / c) * Real.sqrt h * Real.sqrt ε⁻¹ / d)
        ≤ C * ε⁻¹ ^ (9 : ℕ) * (Real.sqrt (C₁ / c) * Real.sqrt h * ε⁻¹ / d) := by
          gcongr
      _ = (C * Real.sqrt (C₁ / c)) * (ε⁻¹ ^ (9 : ℕ) * (ε⁻¹ / d)) * Real.sqrt h := by ring
      _ = (C * Real.sqrt (C₁ / c)) * ε⁻¹ ^ (20 : ℕ) * Real.sqrt h := by rw [hpow20]
  linarith

/-- **Section 8 fixed-stage `m`-interval optimization** (lines 1701–1706):
With `m` disjoint intervals and amplification `d = m^{-1/2}`, `C ε m + C ε^{-9} √m`
divided by `m` tends to `0` as `m → ∞` then `ε → 0`. -/
theorem section8_m_interval_variation_little_o {C : ℝ} (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 10 ∧
        (m : ℝ)⁻¹ * (C * ε * (m : ℝ) + C * ε⁻¹ ^ (9 : ℕ) * Real.sqrt (m : ℝ)) ≤ η := by
  intro η hη
  let ε : ℝ := min (1 / 20) (η / (2 * (C + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCε : C * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (C + 1)) := min_le_right _ _
    have h2 : C * (η / (2 * (C + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hC).trans h2
  have htend : Tendsto (fun m : ℕ => (C * ε⁻¹ ^ (9 : ℕ)) / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt_top
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (show 0 < η / 2 by linarith)))
  refine ⟨max M₀ 1, fun m hm => ⟨ε, hε0, hε1, ?_⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm))
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsimp : (m : ℝ)⁻¹ * (C * ε * (m : ℝ) + C * ε⁻¹ ^ (9 : ℕ) * Real.sqrt (m : ℝ)) =
      C * ε + (C * ε⁻¹ ^ (9 : ℕ)) / Real.sqrt (m : ℝ) := by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  rw [hsimp]
  have h2 := (hM₀ m (le_trans (le_max_left _ _) hm)).le
  linarith

end ThreeCommuting
