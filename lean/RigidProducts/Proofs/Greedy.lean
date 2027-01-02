-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Deflate

@[expose] public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {R : ℕ → H →L[ℂ] H} {e : ℕ → H}

private theorem residual_symmetric (hp : PositiveCompact T) (h0 : R 0 = T)
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n)) (n : ℕ) :
    (R n).toLinearMap.IsSymmetric := by
  induction n with
  | zero => rw [h0]; exact hp.symmetric
  | succ n ih =>
    intro x y
    change ⟪R (n+1) x, y⟫_ℂ = ⟪x, R (n+1) y⟫_ℂ
    rw [hstep, removeTop_apply, removeTop_apply, inner_sub_left, inner_sub_right,
      ih.apply_clm, inner_smul_left, inner_smul_left, Complex.conj_ofReal, inner_conj_symm,
      inner_smul_right, inner_smul_right, mul_comm ⟪x, e n⟫_ℂ]

private theorem top_killed {v : H} (hd : TopDirection T v) : removeTop T v v = 0 := by
  by_cases ht : T = 0
  · rw [hd.2.1 ht, map_zero]
  rw [removeTop_apply, hd.1, inner_self_eq_one_of_norm_eq_one (hd.2.2 ht), one_smul, sub_self]

private theorem top_perp_kernel {v x : H} (hs : T.toLinearMap.IsSymmetric)
    (hd : TopDirection T v) (hx : T x = 0) : ⟪x, v⟫_ℂ = 0 := by
  by_cases ht : T = 0
  · rw [hd.2.1 ht, inner_zero_right]
  have h := hs.apply_clm x v
  rw [hx, inner_zero_left, hd.1, inner_smul_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht))

/-- Once removed, a direction remains in the kernel of all later residuals. -/
private theorem residual_kills (hs : ∀ n, (R n).toLinearMap.IsSymmetric)
    (hdir : ∀ n, TopDirection (R n) (e n))
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n))
    {i j : ℕ} (hij : i < j) : R j (e i) = 0 := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ hij).elim
  | succ j ih =>
    rw [hstep]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
    · exact top_killed (hdir _)
    have hk := ih h
    rw [removeTop_apply, hk, inner_eq_zero_symm.mp (top_perp_kernel (hs j) (hdir j) hk),
      zero_smul, smul_zero, sub_zero]

private theorem residual_agrees (h0 : R 0 = T)
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n))
    (x : H) (j : ℕ) (hx : ∀ i < j, ⟪e i, x⟫_ℂ = 0) : R j x = T x := by
  induction j with
  | zero => rw [h0]
  | succ j ih =>
    rw [hstep, removeTop_apply, hx j (Nat.lt_succ_self j), zero_smul, smul_zero, sub_zero]
    exact ih fun i hi => hx i (Nat.lt_succ_of_lt hi)

/-- The image removed in a step is orthogonal to the entire new range. -/
private theorem residual_antitone (hs : ∀ n, (R n).toLinearMap.IsSymmetric)
    (hdir : ∀ n, TopDirection (R n) (e n))
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n)) :
    Antitone (fun n => ‖R n‖) := by
  apply antitone_nat_of_succ_le
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (R n))
  intro x
  refine le_trans ?_ ((R n).le_opNorm x)
  have hz : R (n+1) (e n) = 0 := by rw [hstep]; exact top_killed (hdir n)
  let u := (‖R n‖ : ℂ) • (⟪e n, x⟫_ℂ • e n)
  have ho : ⟪u, R (n+1) x⟫_ℂ = 0 := by
    unfold u
    rw [inner_smul_left, inner_smul_left, ← (hs (n+1)).apply_clm, hz, inner_zero_left,
      mul_zero, mul_zero]
  have heq : u + R (n+1) x = R n x := by
    rw [hstep, removeTop_apply]
    exact add_sub_cancel _ _
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  simp only [heq, ← sq] at hsq
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The first j removals give a rank at most j approximant. -/
private theorem removed_rank (h0 : R 0 = T)
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n)) (j : ℕ) :
    (T - R j).toLinearMap.rank ≤ j := by
  induction j with
  | zero =>
    rw [h0, sub_self]
    exact LinearMap.rank_zero.le.trans (by simp)
  | succ j ih =>
    let A := (‖R j‖ : ℂ) • (innerSL ℂ (e j)).smulRight (e j)
    have ha : A.toLinearMap.rank ≤ 1 := by
      have hr : LinearMap.range A.toLinearMap ≤ Submodule.span ℂ {e j} := by
        rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton (e j))))
      exact (Submodule.rank_mono hr).trans (by simpa using rank_span_le (R := ℂ) {e j})
    have heq : T - R (j+1) = T - R j + A := by
      rw [hstep, removeTop, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [heq, Nat.cast_succ]
    exact (LinearMap.rank_add_le (T - R j).toLinearMap A.toLinearMap).trans
      (add_le_add ih ha)

private theorem finite_norm_sq {j : ℕ} {v : Fin j → H} (ho : Orthonormal ℂ v)
    (a : Fin j → ℂ) : ‖∑ i, a i • v i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ho.inner_sum a a Finset.univ, map_sum]
  simp only [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- On this finite orthonormal family every eigenvalue is at least d, so T
expands the norm of every linear combination by a factor of at least d. -/
private theorem lower_on_sum {j : ℕ} {v : Fin j → H} (ho : Orthonormal ℂ v)
    {d : ℝ} {w : Fin j → ℝ} (hd : 0 ≤ d) (hw : ∀ i, d ≤ w i)
    (he : ∀ i, T (v i) = (w i : ℂ) • v i) (a : Fin j → ℂ) :
    d * ‖∑ i, a i • v i‖ ≤ ‖T (∑ i, a i • v i)‖ := by
  apply (sq_le_sq₀ (mul_nonneg hd (norm_nonneg _)) (norm_nonneg _)).mp
  simp only [map_sum, map_smul, he, smul_smul]
  rw [mul_pow, finite_norm_sq ho a, finite_norm_sq ho (fun i => a i * (w i : ℂ)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd.trans (hw i)), mul_pow,
    mul_comm (‖a i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (hw i) 2) (sq_nonneg _)

/-- Any rank at most j operator kills a nontrivial linear combination of
the first j+1 vectors. Testing on that combination gives the lower bound. -/
private theorem lower_rank_dist {j : ℕ} {v : Fin (j+1) → H} (ho : Orthonormal ℂ v)
    {d : ℝ} {w : Fin (j+1) → ℝ} (hd : 0 ≤ d) (hw : ∀ i, d ≤ w i)
    (he : ∀ i, T (v i) = (w i : ℂ) • v i)
    (A : H →L[ℂ] H) (ha : A.toLinearMap.rank ≤ j) : d ≤ dist T A := by
  have hdep : ¬ LinearIndependent ℂ (fun i => A (v i)) := by
    intro hi
    have hi' : LinearIndependent ℂ (fun i => A.toLinearMap.rangeRestrict (v i)) :=
      LinearIndependent.of_comp (LinearMap.range A.toLinearMap).subtype hi
    have h := hi'.cardinal_le_rank.trans ha
    rw [Cardinal.mk_fin, Nat.cast_le] at h
    exact Nat.not_succ_le_self j h
  obtain ⟨a, hsum, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let x := ∑ i, a i • v i
  have hx : x ≠ 0 := fun h => hk (Fintype.linearIndependent_iff.mp ho.linearIndependent a h k)
  have hax : A x = 0 := by simpa only [x, map_sum, map_smul] using hsum
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    d * ‖x‖ ≤ ‖T x‖ := lower_on_sum ho hd hw he a
    _ = ‖(T - A) x‖ := by
      change ‖T x‖ = ‖T x - A x‖
      rw [hax, sub_zero]
    _ ≤ ‖T - A‖ * ‖x‖ := (T - A).le_opNorm x

private theorem residual_number (h0 : R 0 = T)
    (hdir : ∀ n, TopDirection (R n) (e n))
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n))
    (hanti : Antitone (fun i => ‖R i‖))
    (horth : ∀ {i j : ℕ}, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (heig : ∀ i, T (e i) = (‖R i‖ : ℂ) • e i)
    (j : ℕ) : number T j = ‖R j‖ := by
  let S := {A : H →L[ℂ] H | A.toLinearMap.rank ≤ j}
  have hm : T - R j ∈ S := removed_rank h0 hstep j
  change Metric.infDist T S = _
  apply le_antisymm
  · calc
      Metric.infDist T S ≤ dist T (T - R j) := Metric.infDist_le_dist_of_mem hm
      _ = ‖R j‖ := by rw [dist_eq_norm, sub_sub_cancel]
  apply (Metric.le_infDist ⟨_, hm⟩).mpr
  intro A ha
  by_cases hj : R j = 0
  · rw [hj, norm_zero]; exact dist_nonneg
  have hle (i : Fin (j+1)) : ‖R j‖ ≤ ‖R i‖ := hanti (Nat.le_of_lt_succ i.isLt)
  have ho : Orthonormal ℂ (fun i : Fin (j+1) => e i) := by
    refine ⟨fun i => (hdir i).2.2 ?_, fun i k h => horth (fun h' => h (Fin.ext h'))⟩
    exact norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (hle i))
  exact lower_rank_dist ho (w := fun i => ‖R i‖) (norm_nonneg _) hle (fun i => heig i) A ha

/-- Compactness gives a Cauchy subsequence of the images. The distance between
two different images bounds the earlier residual norm, even for padded slots. -/
private theorem residual_tendsto (hc : IsCompactOperator T)
    (hdir : ∀ n, TopDirection (R n) (e n))
    (hanti : Antitone (fun i => ‖R i‖))
    (horth : ∀ {i j : ℕ}, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (heig : ∀ i, T (e i) = (‖R i‖ : ℂ) • e i) :
    Tendsto (fun i => ‖R i‖) atTop (𝓝 0) := by
  have hsep (i j : ℕ) (hij : i ≠ j) : ‖R i‖ ≤ dist (T (e i)) (T (e j)) := by
    by_cases hi : R i = 0
    · rw [hi, norm_zero]; exact dist_nonneg
    have hn := (hdir i).2.2 hi
    have h := norm_inner_le_norm (𝕜 := ℂ) (e i) (T (e i) - T (e j))
    rw [inner_sub_right, heig i, heig j, inner_smul_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hn, horth hij, mul_one, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hn, one_mul] at h
    rw [dist_eq_norm, heig i, heig j]
    exact h
  have hc' : IsCompactOperator T.toLinearMap := hc
  obtain ⟨K, hK, hTK⟩ := hc'.image_closedBall_subset_compact 1
  have hmem (n : ℕ) : T (e n) ∈ K := by
    refine hTK ⟨e n, ?_, rfl⟩
    by_cases hn : R n = 0
    · simp [(hdir n).2.1 hn]
    · simp [(hdir n).2.2 hn]
  obtain ⟨_, _, f, hf, hlim⟩ := hK.tendsto_subseq hmem
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  refine ⟨f N, fun n hn => ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact ((hanti hn).trans (hsep _ _ (hf (Nat.lt_succ_self N)).ne)).trans_lt
    (hN N le_rfl (N+1) (Nat.le_succ N))

/-- Successive removal of top directions produces the approximation numbers and
an orthonormal family of eigenvectors whose orthogonal complement is in the kernel. -/
theorem greedy_spectral [CompleteSpace H] (T : H →L[ℂ] H) (hp : PositiveCompact T)
    (R : ℕ → H →L[ℂ] H) (e : ℕ → H) (h0 : R 0 = T)
    (hdir : ∀ n, TopDirection (R n) (e n))
    (hstep : ∀ n, R (n+1) = removeTop (R n) (e n)) :
    (∀ j, number T j = ‖R j‖) ∧
    (∀ j, T (e j) = (number T j : ℂ) • e j) ∧
    (∀ j, number T j ≠ 0 → e j ≠ 0) ∧
    Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i) ∧
    (∀ x, (∀ j, ⟪e j, x⟫_ℂ = 0) → T x = 0) := by
  have hs := residual_symmetric hp h0 hstep
  have ho {i j : ℕ} (h : i < j) : ⟪e i, e j⟫_ℂ = 0 :=
    top_perp_kernel (hs j) (hdir j) (residual_kills hs hdir hstep h)
  have horth {i j : ℕ} (h : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne h with h' | h'
    · exact ho h'
    · exact inner_eq_zero_symm.mp (ho h')
  have heig (j : ℕ) : T (e j) = (‖R j‖ : ℂ) • e j := by
    rw [← residual_agrees h0 hstep (e j) j (fun _ h => ho h)]
    exact (hdir j).1
  have hanti := residual_antitone hs hdir hstep
  have hnum := residual_number h0 hdir hstep hanti horth heig
  refine ⟨hnum, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hnum, heig]
  · intro j hj
    rw [hnum] at hj
    exact norm_ne_zero_iff.mp (by rw [(hdir j).2.2 (norm_ne_zero_iff.mp hj)]; exact one_ne_zero)
  · exact ⟨fun i => (hdir i).2.2 (fun h => i.property ((hdir i).2.1 h)),
      fun _ _ hij => horth (fun h => hij (Subtype.ext h))⟩
  · intro x hx
    have hlim := residual_tendsto hp.compact hdir hanti horth heig
    have hle (j : ℕ) : ‖T x‖ ≤ ‖R j‖ * ‖x‖ := by
      rw [← residual_agrees h0 hstep x j (fun i _ => hx i)]
      exact (R j).le_opNorm x
    have h := ge_of_tendsto' (hlim.mul_const ‖x‖) hle
    rw [zero_mul] at h
    exact norm_le_zero_iff.mp h

end RigidProducts.GeneralSpectral
