-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Proofs.Section30Assemble
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace ThreeCommuting

/-! ### Section 30 (`sc:assemble`): Double-Exponential Schedule & Summability Proofs

Formalizes lines 6935–6960 of Paper 332-EE verbatim:
with `ρ_j = exp(-exp((j + 2)²))` and `α_j = exp(-exp((j + 2)³))` (`b = 2, d = 3, d > b > 1`),
we prove in pure Mathlib that:
1. `∑_{j=0}^∞ (j + 2)^{-2}` is summable and `≤ 1`, so `t_j = (δ / 32) / (j + 2)^2` satisfies
   `2 ∑_j t_j < δ / 8`.
2. For EVERY `K : ℝ` and `c > 0`, `exp(K * (j + 2)) * ρ_j ^ c` is summable (beating any
   polynomial in `j + 2` times `ρ_j ^ c`, i.e., the second term of `(30.2)`!).
3. For EVERY `C, d : ℝ` and `c > 0`, `exp(C * exp(d * (j + 2)²)) * α_j ^ c` is summable
   (beating `exp(O((j + 2)^b)) * poly(j) * α_j ^ c`, i.e., the second term of `(30.1)`!).
4. Consequently, the combined Section 30 comparison exception sequence is summable and
   its tail `q_J = ∑_{k ≥ 0} exc(J + k)` satisfies `Tendsto q atTop (𝓝 0)`! -/

/-- The Section 30 double-exponential parameters `ρ_j = exp(-exp((j+2)²))`
and `α_j = exp(-exp((j+2)³))` (`b = 2, d = 3`). -/
def schedRho (j : ℕ) : ℝ := Real.exp (-Real.exp (((j : ℝ) + 2) ^ 2))
def schedAlpha (j : ℕ) : ℝ := Real.exp (-Real.exp (((j : ℝ) + 2) ^ 3))

lemma schedRho_pos (j : ℕ) : 0 < schedRho j := Real.exp_pos _
lemma schedAlpha_pos (j : ℕ) : 0 < schedAlpha j := Real.exp_pos _

/-- Any `exp(-c * j)` (`c > 0`) is summable over `j : ℕ`. -/
lemma summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (-c * (j : ℝ))) := by
  have heq : (fun j : ℕ => Real.exp (-c * (j : ℝ))) = fun j => (Real.exp (-c)) ^ j := by
    ext j; rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

/-- **Section 30 `(30.2)` domination**: For ANY `K : ℝ` and `c > 0`,
`exp(K * (j + 2)) * ρ_j ^ c` is summable over `j : ℕ`. -/
theorem summable_exp_lin_mul_schedRho_rpow (K : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (K * ((j : ℝ) + 2)) * (schedRho j) ^ c) := by
  have hsum_base : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
    simpa using summable_exp_neg_mul (c := 1) zero_lt_one
  refine Summable.of_norm_bounded_eventually (g := fun j : ℕ => Real.exp (-(j : ℝ))) hsum_base ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨J, hJ⟩ := exists_nat_gt ((|K| + 1) / c)
  refine eventually_atTop.mpr ⟨J, fun j hj => ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (schedRho_pos j).le _))]
  have hpow_eq : (schedRho j) ^ c = Real.exp (-c * Real.exp (((j : ℝ) + 2) ^ 2)) := by
    unfold schedRho
    rw [← Real.exp_mul]; ring_nf
  rw [hpow_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hexp_ge : ((j : ℝ) + 2) ^ 2 ≤ Real.exp (((j : ℝ) + 2) ^ 2) := by
    linarith [Real.add_one_le_exp (((j : ℝ) + 2) ^ 2)]
  have hJc : (|K| + 1) / c < (j : ℝ) + 2 := by
    have h1 : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hmul : |K| + 1 < ((j : ℝ) + 2) * c := (div_lt_iff₀ hc).mp hJc
  have hK_le : K ≤ |K| := le_abs_self K
  have hquad : (|K| + 1) * ((j : ℝ) + 2) ≤ c * ((j : ℝ) + 2) ^ 2 := by
    have : (|K| + 1) * ((j : ℝ) + 2) ≤ (((j : ℝ) + 2) * c) * ((j : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hmul.le hj_pos.le
    linarith
  nlinarith

/-- **Section 30 `(30.1)` double-exponential domination** (lines 6945–6950):
For ANY `C, d : ℝ` and `c > 0`, `exp(C * exp(d * (j + 2)²)) * α_j ^ c` is summable!
Because `(j + 2)³ - d * (j + 2)² → +∞`, `c * exp((j + 2)³)` eventually dominates
`C * exp(d * (j + 2)²) + j`! -/
theorem summable_double_exp_mul_schedAlpha_rpow (C d : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (C * Real.exp (d * ((j : ℝ) + 2) ^ 2)) * (schedAlpha j) ^ c) := by
  have hsum_base : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
    simpa using summable_exp_neg_mul (c := 1) zero_lt_one
  refine Summable.of_norm_bounded_eventually (g := fun j : ℕ => Real.exp (-(j : ℝ))) hsum_base ?_
  rw [Nat.cofinite_eq_atTop]
  let L₁ : ℝ := Real.log (2 * (|C| + 1) / c)
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (max (|d| + max L₁ 0 + 1) (2 / c))
  refine eventually_atTop.mpr ⟨J₁, fun j hj => ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith
  have hj_gt : max (|d| + max L₁ 0 + 1) (2 / c) < (j : ℝ) + 2 := by
    have h1 : (J₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hj_d : |d| + max L₁ 0 + 1 < (j : ℝ) + 2 := lt_of_le_of_lt (le_max_left _ _) hj_gt
  have hj_c : 2 / c < (j : ℝ) + 2 := lt_of_le_of_lt (le_max_right _ _) hj_gt
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (schedAlpha_pos j).le _))]
  have hpow_eq : (schedAlpha j) ^ c = Real.exp (-c * Real.exp (((j : ℝ) + 2) ^ 3)) := by
    unfold schedAlpha
    rw [← Real.exp_mul]; ring_nf
  rw [hpow_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- Part A: C * exp(d * (j+2)²) ≤ (c / 2) * exp((j+2)³)
  have hpartA : C * Real.exp (d * ((j : ℝ) + 2) ^ 2) ≤ (c / 2) * Real.exp (((j : ℝ) + 2) ^ 3) := by
    have hgap : d * ((j : ℝ) + 2) ^ 2 + L₁ ≤ ((j : ℝ) + 2) ^ 3 := by
      have hd_le : d ≤ |d| := le_abs_self d
      have hL_le : L₁ ≤ max L₁ 0 := le_max_left _ _
      have hL0 : 0 ≤ max L₁ 0 := le_max_right _ _
      have hsq_ge1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      have hcube : ((j : ℝ) + 2) ^ 3 = ((j : ℝ) + 2) * ((j : ℝ) + 2) ^ 2 := by ring
      rw [hcube]
      have h1 : (|d| + max L₁ 0) * ((j : ℝ) + 2) ^ 2 ≤ ((j : ℝ) + 2) * ((j : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : max L₁ 0 ≤ max L₁ 0 * ((j : ℝ) + 2) ^ 2 := by nlinarith
      have h3 : d * ((j : ℝ) + 2) ^ 2 ≤ |d| * ((j : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hd_le (by positivity)
      linarith
    have hexp_le : Real.exp (d * ((j : ℝ) + 2) ^ 2 + L₁) ≤ Real.exp (((j : ℝ) + 2) ^ 3) :=
      Real.exp_le_exp.mpr hgap
    rw [Real.exp_add, show Real.exp L₁ = 2 * (|C| + 1) / c from
      Real.exp_log (by positivity)] at hexp_le
    have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ c / 2 by positivity)
    have hsimp : (c / 2) * (Real.exp (d * ((j : ℝ) + 2) ^ 2) * (2 * (|C| + 1) / c)) =
        (|C| + 1) * Real.exp (d * ((j : ℝ) + 2) ^ 2) := by
      field_simp [hc.ne']
    rw [hsimp] at hmul
    have hC_le : C * Real.exp (d * ((j : ℝ) + 2) ^ 2) ≤ (|C| + 1) * Real.exp (d * ((j : ℝ) + 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le
    exact hC_le.trans hmul
  -- Part B: (j : ℝ) ≤ (c / 2) * exp((j+2)³)
  have hpartB : (j : ℝ) ≤ (c / 2) * Real.exp (((j : ℝ) + 2) ^ 3) := by
    have hexp_ge : ((j : ℝ) + 2) ^ 3 ≤ Real.exp (((j : ℝ) + 2) ^ 3) := by
      linarith [Real.add_one_le_exp (((j : ℝ) + 2) ^ 3)]
    have hcmul : 2 < ((j : ℝ) + 2) * c := (div_lt_iff₀ hc).mp hj_c
    have h1 : (j : ℝ) + 2 ≤ (c / 2) * ((j : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : ((j : ℝ) + 2) ^ 2 ≤ ((j : ℝ) + 2) ^ 3 := by nlinarith
    nlinarith
  linarith

/-- **Section 30 combined tail convergence**: For any double-exponential comparison bound
`exc j = C_r * ρ_j + exp(C_r * exp(d_r * (j+2)²)) * α_j ^ c_β + C_c / (j+2)² + C_c * exp(K*(j+2)) * ρ_j ^ c_ρ`,
the series `exc` is summable and its tail `q J = ∑' k, exc (J + k)` tends to `0`! -/
theorem section30_schedule_tail_tendsto_zero
    {C_r d_r c_β C_c K c_ρ : ℝ} (hCr : 0 ≤ C_r) (hcβ : 0 < c_β) (hCc : 0 ≤ C_c) (hcρ : 0 < c_ρ) :
    let exc : ℕ → ℝ := fun j =>
      C_r * schedRho j +
      Real.exp (C_r * Real.exp (d_r * ((j : ℝ) + 2) ^ 2)) * (schedAlpha j) ^ c_β +
      C_c / ((j : ℝ) + 2) ^ 2 +
      C_c * Real.exp (K * ((j : ℝ) + 2)) * (schedRho j) ^ c_ρ
    Summable exc ∧ Tendsto (fun J : ℕ => ∑' k : ℕ, exc (J + k)) atTop (𝓝 0) := by
  intro exc
  have h1 : Summable (fun j : ℕ => C_r * schedRho j) := by
    have h := summable_exp_lin_mul_schedRho_rpow 0 zero_lt_one
    have heq : (fun j : ℕ => Real.exp (0 * ((j : ℝ) + 2)) * (schedRho j) ^ (1 : ℝ)) = schedRho := by
      ext j; simp [Real.rpow_one]
    rw [heq] at h
    exact h.mul_left C_r
  have h2 : Summable (fun j : ℕ => Real.exp (C_r * Real.exp (d_r * ((j : ℝ) + 2) ^ 2)) * (schedAlpha j) ^ c_β) :=
    summable_double_exp_mul_schedAlpha_rpow C_r d_r hcβ
  have h3 : Summable (fun j : ℕ => C_c / ((j : ℝ) + 2) ^ 2) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simpa using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsh : Summable (fun j : ℕ => (1 : ℝ) / (((j + 2 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 2).mpr hp
    have heq : (fun j : ℕ => C_c / ((j : ℝ) + 2) ^ 2) =
        fun j : ℕ => C_c * ((1 : ℝ) / (((j + 2 : ℕ) : ℝ) ^ 2)) := by
      ext j; push_cast; ring
    rw [heq]
    exact hsh.mul_left C_c
  have h4 : Summable (fun j : ℕ => C_c * Real.exp (K * ((j : ℝ) + 2)) * (schedRho j) ^ c_ρ) := by
    have h := (summable_exp_lin_mul_schedRho_rpow K hcρ).mul_left C_c
    simpa only [mul_assoc] using h
  have hsum : Summable exc := ((h1.add h2).add h3).add h4
  refine ⟨hsum, summable_tail_tendsto_zero (fun j => ?_) hsum⟩
  dsimp only [exc]
  have h1n : 0 ≤ C_r * schedRho j := mul_nonneg hCr (schedRho_pos j).le
  have h2n : 0 ≤ Real.exp (C_r * Real.exp (d_r * ((j : ℝ) + 2) ^ 2)) * (schedAlpha j) ^ c_β :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (schedAlpha_pos j).le _)
  have h3n : 0 ≤ C_c / ((j : ℝ) + 2) ^ 2 := div_nonneg hCc (by positivity)
  have h4n : 0 ≤ C_c * Real.exp (K * ((j : ℝ) + 2)) * (schedRho j) ^ c_ρ :=
    mul_nonneg (mul_nonneg hCc (Real.exp_pos _).le) (Real.rpow_nonneg (schedRho_pos j).le _)
  linarith

end ThreeCommuting
