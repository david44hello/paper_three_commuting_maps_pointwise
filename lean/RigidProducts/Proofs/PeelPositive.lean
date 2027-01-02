-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Deflate

@[expose] public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T : H →L[ℂ] H}

/-- Removing a top direction preserves positivity and compactness. -/
theorem PositiveCompact.removeTop_pos (hp : PositiveCompact T) {x : H} (hx : TopDirection T x) :
    PositiveCompact (removeTop T x) := by
  have hs : (removeTop T x).toLinearMap.IsSymmetric :=
    hp.symmetric.sub ((InnerProductSpace.isSymmetric_rankOne_self (𝕜 := ℂ) x).smul
      (Complex.conj_ofReal ‖T‖))
  refine ⟨hs, ?_, ?_⟩
  · intro v
    have hz : removeTop T x x = 0 := by
      by_cases h : T = 0
      · simp [removeTop_apply, h]
      rw [removeTop_apply, hx.1, inner_self_eq_norm_sq_to_K, hx.2.2 h]
      simp
    have ho : ⟪x, removeTop T x v⟫_ℂ = 0 := by
      rw [← hs.apply_clm, hz, inner_zero_left]
    have he : T (v - ⟪x, v⟫_ℂ • x) = removeTop T x v := by
      rw [map_sub, map_smul, hx.1, smul_comm, removeTop_apply]
    have h := hp.positive (v - ⟪x, v⟫_ℂ • x)
    rwa [he, inner_sub_left, inner_smul_left, ho, mul_zero, sub_zero] at h
  · have hc := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ x)
    exact hp.compact.sub (hc.smul (‖T‖ : ℂ))

/-- For a positive contraction S, I - 2S is also a contraction. Applying the
parallelogram identity gives a bound for the change at each step of I - S. -/
private theorem step_bound (S : H →L[ℂ] H) (hs : S.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ RCLike.re ⟪x, S x⟫_ℂ) (hn : ‖S‖ ≤ 1) (x : H) :
    ‖x - S x‖ ^ 2 + ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let B : H →L[ℂ] H := 1 - (S + S)
  have hb : B.toLinearMap.IsSymmetric := LinearMap.IsSymmetric.one.sub (hs.add hs)
  have hb' : ‖B‖ ≤ 1 := by
    rw [B.norm_eq_iSup_rayleighQuotient hb]
    refine ciSup_le fun y => ?_
    by_cases hy : y = 0
    · simp [hy]
    have hq : 0 ≤ S.rayleighQuotient y := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hs.apply_clm]
      exact div_nonneg (hp y) (sq_nonneg _)
    have hq' := (le_abs_self _).trans ((S.rayleighQuotient_le_norm y).trans hn)
    have he : B.rayleighQuotient y = 1 - (S.rayleighQuotient y + S.rayleighQuotient y) := by
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        show B y = y - (S y + S y) from rfl, inner_sub_left, inner_add_left, map_sub,
        map_add, inner_self_eq_norm_sq, sub_div, add_div]
      rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))]
    rw [he, abs_le]
    constructor <;> linarith
  have hle : ‖B x‖ ≤ ‖x‖ := by simpa using B.le_of_opNorm_le hb' x
  have hpar := parallelogram_law_with_norm ℂ (x - S x) (S x)
  rw [sub_add_cancel, sub_sub, show x - (S x + S x) = B x from rfl] at hpar
  linarith only [hpar, pow_le_pow_left₀ (norm_nonneg _) hle 2]

variable [CompleteSpace H]

/-- The squared norms decrease by at least the squared step lengths.
This gives convergence to zero on the range and then on its closure. -/
private theorem power_projection (S : H →L[ℂ] H) (hs : S.toLinearMap.IsSymmetric)
    (hstep : ∀ x, ‖x - S x‖ ^ 2 + ‖S x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : H) :
    Tendsto (fun n : ℕ => ((1 - S) ^ n) x) atTop (𝓝 (S.ker.starProjection x)) := by
  let A : H →L[ℂ] H := 1 - S
  have hdrop (y : H) (n : ℕ) :
      ‖(A ^ (n + 1)) y‖ ^ 2 + ‖(A ^ n) (S y)‖ ^ 2 ≤ ‖(A ^ n) y‖ ^ 2 := by
    have he : (A ^ n) (S y) = (A ^ n) y - (A ^ (n + 1)) y := by
      rw [pow_succ]
      change _ = _ - (A ^ n) (y - S y)
      rw [map_sub, sub_sub_cancel]
    rw [he, pow_succ' A n, mul_apply_eq_comp, show A ((A ^ n) y) = (A ^ n) y - S ((A ^ n) y)
      from rfl, sub_sub_cancel]
    exact hstep _
  have hdec (y : H) : Antitone (fun n : ℕ => ‖(A ^ n) y‖ ^ 2) :=
    antitone_nat_of_succ_le fun n =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hdrop y n)
  have hr (y : H) : Tendsto (fun n : ℕ => (A ^ n) (S y)) atTop (𝓝 0) := by
    have ht := tendsto_atTop_ciInf (hdec y) ⟨0, Set.forall_mem_range.mpr fun _ => sq_nonneg _⟩
    have hd : Tendsto (fun n : ℕ => ‖(A ^ n) y‖ ^ 2 - ‖(A ^ (n + 1)) y‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using ht.sub (ht.comp (tendsto_add_atTop_nat 1))
    have hz : Tendsto (fun n : ℕ => ‖(A ^ n) (S y)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => le_sub_iff_add_le'.mpr (hdrop y n)) hd
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hz.sqrt
  have heq : Equicontinuous (fun n : ℕ => ⇑(A ^ n)) := by
    apply ((NormedSpace.equicontinuous_tfae (fun n : ℕ => A ^ n)).out 2 4).mpr
    refine ⟨1, fun n y => ?_⟩
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa using hdec y (Nat.zero_le n)
  have hc : IsClosed {y : H | Tendsto (fun n : ℕ => (A ^ n) y) atTop (𝓝 0)} :=
    heq.isClosed_setOfPred_tendsto continuous_const
  have hm : x - S.ker.starProjection x ∈ closure (S.range : Set H) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
      hs.orthogonal_range]
    exact S.ker.sub_starProjection_mem_orthogonal x
  have hz : Tendsto (fun n : ℕ => (A ^ n) (x - S.ker.starProjection x)) atTop (𝓝 0) :=
    closure_minimal (Set.forall_mem_range.mpr hr) hc hm
  have hf (n : ℕ) : (A ^ n) (S.ker.starProjection x) = S.ker.starProjection x := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change S.ker.starProjection x - S (S.ker.starProjection x) = _
      rw [show S (S.ker.starProjection x) = 0 from S.ker.starProjection_apply_mem x, sub_zero]
  simpa only [map_sub, hf, sub_add_cancel, zero_add] using
    hz.add (tendsto_const_nhds (x := S.ker.starProjection x))

/-- The normalized complementary powers converge strongly to the orthogonal
projection onto the kernel. The normalization also works for the zero operator. -/
theorem kernel_power (hp : PositiveCompact T) :
    ∃ P : H →L[ℂ] H,
      (∀ x, Tendsto (fun n : ℕ => (((1 : H →L[ℂ] H) - ((‖T‖⁻¹ : ℝ) • T)) ^ n) x)
        atTop (𝓝 (P x))) ∧
      (∀ x, T (P x) = 0) ∧ (∀ x, T x = 0 → P x = x) := by
  let S := (‖T‖⁻¹ : ℝ) • T
  have hS (x : H) : S x = (RCLike.ofReal ‖T‖⁻¹ : ℂ) • T x :=
    RCLike.real_smul_eq_coe_smul _ _
  have hs : S.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ
    rw [hS, hS, inner_smul_real_left, inner_smul_real_right, hp.symmetric.apply_clm]
  have hpos (x : H) : 0 ≤ RCLike.re ⟪x, S x⟫_ℂ := by
    rw [hS, inner_smul_real_right, RCLike.smul_re]
    exact mul_nonneg (by positivity) (hp.positive x)
  have hn : ‖S‖ ≤ 1 := by
    rw [show S = (‖T‖⁻¹ : ℝ) • T from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖T‖⁻¹)]
    exact inv_mul_le_one
  refine ⟨S.ker.starProjection, power_projection S hs (step_bound S hs hpos hn), ?_, ?_⟩
  · intro x
    have hz : (‖T‖⁻¹ : ℝ) • T (S.ker.starProjection x) = 0 :=
      S.ker.starProjection_apply_mem x
    by_cases hT : T = 0
    · simp [hT]
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hT))
  · intro x hx
    apply S.ker.starProjection_eq_self_iff.mpr
    change (‖T‖⁻¹ : ℝ) • T x = 0
    rw [hx, smul_zero]

end RigidProducts.GeneralSpectral
