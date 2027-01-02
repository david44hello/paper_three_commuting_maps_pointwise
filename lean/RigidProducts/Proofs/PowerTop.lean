-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RigidProducts.Defs.Core
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

@[expose] public section

noncomputable section

open Filter Topology Module.End
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H}

/-- Positivity makes the Rayleigh quotient nonnegative. If the norm were in
the resolvent, these quotients would be uniformly bounded away from the norm. -/
private theorem powerTop_eigenvalue (hp : PositiveCompact T) (hne : T ≠ 0) :
    HasEigenvalue T.toLinearMap (‖T‖ : ℂ) := by
  rcases subsingleton_or_nontrivial H with hs | hs
  · exact (hne (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)).elim
  have hn : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  apply (hp.compact.hasEigenvalue_or_mem_resolventSet hn).resolve_right
  intro hr
  obtain ⟨ε, hε, hbound⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet hr
  apply (sub_lt_self ‖T‖ hε).not_ge
  refine (T.norm_eq_iSup_rayleighQuotient hp.symmetric).le.trans (ciSup_le fun x => ?_)
  have hpos : 0 ≤ T.rayleighQuotient x := by
    apply div_nonneg _ (sq_nonneg _)
    change 0 ≤ (⟪T.toLinearMap x, x⟫_ℂ).re
    rw [hp.symmetric x x]
    exact hp.positive x
  rw [abs_of_nonneg hpos]
  exact hbound x

/-- The restriction to the orthogonal complement cannot attain the same
norm, since a maximizing eigenvector there would also be in the top eigenspace. -/
private theorem powerTop_decay (hp : PositiveCompact T) (hne : T ≠ 0)
    (x : H) (hx : x ∈ (eigenspace T.toLinearMap (‖T‖ : ℂ))ᗮ) :
    Tendsto (fun n : ℕ => (((‖T‖⁻¹ : ℝ) • T) ^ n) x) atTop (𝓝 0) := by
  let K := eigenspace T.toLinearMap (‖T‖ : ℂ)
  have hi : ∀ y ∈ Kᗮ, T y ∈ Kᗮ :=
    hp.symmetric.invariant_orthogonalComplement_eigenspace _
  let S : Kᗮ →L[ℂ] Kᗮ := T.restrict hi
  have hS : PositiveCompact S :=
    ⟨hp.symmetric.restrict_invariant hi, fun y => hp.positive y, hp.compact.restrict' hi⟩
  have hlt : ‖S‖ < ‖T‖ := by
    have hle : ‖S‖ ≤ ‖T‖ :=
      S.opNorm_le_bound (norm_nonneg _) fun y => T.le_opNorm y
    refine lt_of_le_of_ne hle fun heq => ?_
    have hSne : S ≠ 0 := by
      intro h
      have hz : ‖S‖ = 0 := S.opNorm_zero_iff.mpr h
      exact (norm_pos_iff.mpr hne).ne (hz.symm.trans heq)
    obtain ⟨y, hy⟩ := (powerTop_eigenvalue hS hSne).exists_hasEigenvector
    have hym : (y : H) ∈ K := by
      apply mem_eigenspace_iff.mpr
      rw [← heq]
      exact congrArg Subtype.val hy.apply_eq_smul
    exact hy.2 (Subtype.ext (inner_self_eq_zero.mp (y.property y hym)))
  let B := (‖T‖⁻¹ : ℝ) • S
  have hB : ‖B‖ < 1 := by
    refine lt_of_le_of_lt ?_ ((inv_mul_lt_one₀ (norm_pos_iff.mpr hne)).mpr hlt)
    refine B.opNorm_le_bound (by positivity) fun z => ?_
    change ‖(‖T‖⁻¹ : ℝ) • (S z : H)‖ ≤ ‖T‖⁻¹ * ‖S‖ * ‖z‖
    rw [← Complex.coe_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.le_opNorm z) (by positivity)
  let y : Kᗮ := ⟨x, hx⟩
  have hpowlim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := B) hB
  have hlim : Tendsto (fun n : ℕ => (B ^ n) y) atTop (𝓝 0) :=
    ((continuous_eval_const y).tendsto (0 : Kᗮ →L[ℂ] Kᗮ)).comp hpowlim
  have hpow (n : ℕ) : ((B ^ n) y : H) = (((‖T‖⁻¹ : ℝ) • T) ^ n) x := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact congrArg (fun v : H => (‖T‖⁻¹ : ℝ) • T v) ih
  exact ((continuous_subtypeVal.tendsto (0 : Kᗮ)).comp hlim).congr hpow

/-- The normalized powers of a positive compact operator converge strongly to
the orthogonal projection onto its top eigenspace when the operator is nonzero. -/
theorem power_top (hp : PositiveCompact T) :
    ∃ P : H →L[ℂ] H,
      (∀ x, Tendsto (fun n : ℕ => (((‖T‖⁻¹ : ℝ) • T) ^ n) x) atTop (𝓝 (P x))) ∧
      (∀ x, T (P x) = (‖T‖ : ℂ) • P x) ∧ (P = 0 ↔ T = 0) := by
  by_cases hne : T = 0
  · subst T
    refine ⟨0, fun x => ?_, by simp, by simp⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [zero_pow hn.ne']
  let K := eigenspace T.toLinearMap (‖T‖ : ℂ)
  let P := K.starProjection
  have heig (x : H) : T (P x) = (‖T‖ : ℂ) • P x :=
    mem_eigenspace_iff.mp (K.starProjection_apply_mem x)
  refine ⟨P, fun x => ?_, heig, ?_⟩
  · let A := (‖T‖⁻¹ : ℝ) • T
    have hfix : A (P x) = P x := by
      change (‖T‖⁻¹ : ℝ) • T (P x) = P x
      rw [heig, Complex.coe_smul, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
    have hpow (n : ℕ) : (A ^ n) (P x) = P x := by
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ']
        change A ((A ^ n) (P x)) = P x
        rw [ih, hfix]
    have hlim : Tendsto (fun n : ℕ => (A ^ n) (x - P x)) atTop (𝓝 0) :=
      powerTop_decay hp hne _ (Submodule.sub_starProjection_mem_orthogonal x)
    simp only [map_sub, hpow] at hlim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hlim.norm)
  · refine ⟨fun hP => ?_, fun h => (hne h).elim⟩
    obtain ⟨y, hy⟩ := (powerTop_eigenvalue hp hne).exists_hasEigenvector
    have hfix : P y = y := Submodule.starProjection_eq_self_iff.mpr hy.1
    rw [hP] at hfix
    exact (hy.2 hfix.symm).elim

end RigidProducts.GeneralSpectral
