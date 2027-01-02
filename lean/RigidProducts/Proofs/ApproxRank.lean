-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Singular

@[expose] public section
noncomputable section

open scoped InnerProductSpace
open InnerProductSpace

namespace RigidProducts

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Extend the multiplied inequality, which remains continuous at the origin. -/
theorem norm_on_dense (T : H →L[ℂ] H) (u : ℕ → H) (hu : DenseRange u) :
    ‖T‖ = ⨆ n : ℕ, ‖T (u n)‖ / ‖u n‖ := by
  let f (n : ℕ) := ‖T (u n)‖ / ‖u n‖
  have hb : BddAbove (Set.range f) :=
    ⟨‖T‖, Set.forall_mem_range.mpr fun n => T.ratio_le_opNorm (u n)⟩
  change ‖T‖ = iSup f
  refine le_antisymm ?_ (ciSup_le fun n => T.ratio_le_opNorm (u n))
  refine T.opNorm_le_bound (le_ciSup_of_le hb 0 (div_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  intro x
  refine hu.induction_on (p := fun y => ‖T y‖ ≤ iSup f * ‖y‖) x
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro n
  by_cases h : u n = 0
  · simp [h]
  · exact (div_le_iff₀ (norm_pos_iff.mpr h)).mp (le_ciSup hb n)

private def rankSum {j : ℕ} (v w : Fin j → H) : H →L[ℂ] H :=
  ∑ i, rankOne ℂ (w i) (v i)

private theorem rankSum_apply {j : ℕ} (v w : Fin j → H) (x : H) :
    rankSum v w x = ∑ i, ⟪v i, x⟫_ℂ • w i := by
  simp [rankSum]

private theorem rankSum_le {j : ℕ} (v w : Fin j → H) :
    (rankSum v w).toLinearMap.rank ≤ j := by
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have h : LinearMap.range (rankSum v w).toLinearMap ≤ Submodule.span ℂ (Set.range w) := by
    rintro _ ⟨x, rfl⟩
    change rankSum v w x ∈ _
    rw [rankSum_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine (Submodule.rank_mono h).trans ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (finrank_range_le_card (R := ℂ) w).trans_eq (Fintype.card_fin _)

private theorem continuous_rankSum (j : ℕ) :
    Continuous (fun p : (Fin j → H) × (Fin j → H) => rankSum p.1 p.2) := by
  unfold rankSum
  apply continuous_finsetSum
  intro i _
  simp only [rankOne_def']
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.comp
    ((continuous_apply i).comp continuous_snd)).clm_comp
      ((innerSL ℂ (E := H)).continuous.comp ((continuous_apply i).comp continuous_fst))

/-- Prepend zero summands to reach the prescribed length. -/
private theorem rankSum_pad {m j : ℕ} (v w : Fin m → H) (h : m ≤ j) :
    ∃ a b : Fin j → H, rankSum v w = rankSum a b := by
  induction h with
  | refl => exact ⟨v, w, rfl⟩
  | step _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨Fin.cons 0 a, Fin.cons 0 b, hab.trans ?_⟩
    simp [rankSum, Fin.sum_univ_succ]

variable [CompleteSpace H]

/-- Expand the projection onto the range, then compose with the operator. -/
private theorem exists_rankSum {j : ℕ} (R : H →L[ℂ] H) (hR : R.toLinearMap.rank ≤ j) :
    ∃ v w : Fin j → H, R = rankSum v w := by
  let S := LinearMap.range R.toLinearMap
  let : FiniteDimensional ℂ S := Module.finite_of_rank_le_nat hR
  let e := stdOrthonormalBasis ℂ S
  let w : Fin (Module.finrank ℂ S) → H := fun i => e i
  have he : R = rankSum (R.adjoint ∘ w) w := by
    calc
      R = S.starProjection.comp R := by
        ext x
        exact (S.starProjection_eq_self_iff.mpr (show R x ∈ S from ⟨x, rfl⟩)).symm
      _ = rankSum (R.adjoint ∘ w) w := by
        rw [e.starProjection_eq_sum_rankOne, ContinuousLinearMap.finsetSum_comp]
        simp only [rankOne_comp, rankSum, Function.comp_apply, w]
  obtain ⟨a, b, hab⟩ := rankSum_pad (R.adjoint ∘ w) w (Module.finrank_le_of_rank_le hR)
  exact ⟨a, b, he.trans hab⟩

/-- Compute the approximation number using two finite tuples of samples for
the approximant and a single further sample for the operator norm. -/
theorem number_dense (T : H →L[ℂ] H) (j : ℕ) (u : ℕ → H) (hu : DenseRange u) :
    approximationNumber j T = ⨅ a : Fin j → ℕ, ⨅ b : Fin j → ℕ, ⨆ n : ℕ,
      ‖T (u n) - ∑ i, ⟪u (a i), u n⟫_ℂ • u (b i)‖ / ‖u n‖ := by
  let U : (Fin j → ℕ) → Fin j → H := fun a i => u (a i)
  have hU : DenseRange U :=
    DenseRange.piMap (X := fun _ : Fin j => ℕ) (Y := fun _ => H) (f := fun _ => u) fun _ => hu
  let d (a b : Fin j → ℕ) := dist T (rankSum (U a) (U b))
  have hd (a b : Fin j → ℕ) : approximationNumber j T ≤ d a b :=
    Metric.infDist_le_dist_of_mem (rankSum_le (U a) (U b))
  calc
    approximationNumber j T = ⨅ a, ⨅ b, d a b := by
      refine le_antisymm (le_ciInf fun a => le_ciInf (hd a)) ?_
      have hne : {R : H →L[ℂ] H | R.toLinearMap.rank ≤ j}.Nonempty :=
        ⟨rankSum (U 0) (U 0), rankSum_le _ _⟩
      apply (Metric.le_infDist hne).mpr
      intro R hR
      obtain ⟨v, w, rfl⟩ := exists_rankSum R hR
      refine hU.induction_on₂
        (p := fun x y => (⨅ a, ⨅ b, d a b) ≤ dist T (rankSum x y))
        (isClosed_le continuous_const (continuous_const.dist (continuous_rankSum j))) ?_ v w
      intro a b
      exact ciInf_le_of_le
        ⟨approximationNumber j T, Set.forall_mem_range.mpr fun i => le_ciInf (hd i)⟩ a
        (ciInf_le ⟨approximationNumber j T, Set.forall_mem_range.mpr (hd a)⟩ b)
    _ = _ := by
      refine iInf_congr fun a => iInf_congr fun b => ?_
      unfold d
      rw [dist_eq_norm, norm_on_dense _ u hu]
      simp [rankSum_apply, U]

end RigidProducts
