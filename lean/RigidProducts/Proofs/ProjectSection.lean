-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.HullLeast

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {B : System} {X : Extension B}

/-- Test the residual against a section restricted by each base indicator. -/
private theorem residual_orthogonal (C : Coordinate X) {M : Submodule ℂ X.X.H} {d : ℕ}
    (h : C.D.sec.Full M d) [M.HasOrthogonalProjection] (u : X.X.H) {v : X.X.H} (hv : v ∈ M) :
    ∀ᵐ b ∂B.μ, ⟪C.D.sec.part b (u - M.starProjection u), C.D.sec.part b v⟫_ℂ = 0 := by
  let r := u - M.starProjection u
  apply (inner_integral C r v).1.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A hA _
  obtain ⟨w, hw⟩ := exists_restriction C hA r
  obtain ⟨z, hz⟩ := exists_restriction C hA v
  have hzm : z ∈ M := by
    obtain ⟨U, -, hU⟩ := h
    apply (hU z).mpr
    filter_upwards [hz, (hU v).mp hv] with b hb hvb
    by_cases ha : b ∈ A
    · rwa [hb.1 ha]
    · rw [hb.2 ha]
      exact (U b).zero_mem
  rw [hw.inner hz hA]
  calc
    ⟪w, z⟫_ℂ = ⟪r, z⟫_ℂ := by
      rw [(inner_integral C w z).2, (inner_integral C r z).2]
      apply integral_congr_ae
      filter_upwards [hw, hz] with b hwb hzb
      by_cases ha : b ∈ A
      · rw [hwb.1 ha]
      · rw [hzb.2 ha, inner_zero_right, inner_zero_right]
    _ = 0 := Submodule.starProjection_inner_eq_zero u z hzm

/-- The closed fibre spans of a countable dense subset of M carry its orthogonal
projection. The countable tests can all be made off a single null set for each input. -/
private theorem section_projection_field (C : Coordinate X) {M : Submodule ℂ X.X.H} {d : ℕ}
    (h : C.D.sec.Full M d) [M.HasOrthogonalProjection] :
    ∃ S : ∀ b, Submodule ℂ (Fibre C.D.sec b), ∃ (_ : ∀ b, (S b).HasOrthogonalProjection),
      (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
      ∀ u : X.X.H, ∀ᵐ b ∂B.μ,
        C.D.sec.part b (M.starProjection u) = (S b).starProjection (C.D.sec.part b u) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨A, hc, hAM, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (M : Set X.X.H)
  let S (b : B.Ω) := (Submodule.span ℂ (C.D.sec.part b '' A)).topologicalClosure
  have hclosed (b : B.Ω) : IsClosed (S b : Set (Fibre C.D.sec b)) :=
    Submodule.isClosed_topologicalClosure _
  have (b : B.Ω) : CompleteSpace (S b) := (hclosed b).completeSpace_coe
  refine ⟨S, fun b => inferInstance, ?_, ?_⟩
  · obtain ⟨U, hdim, hU⟩ := h
    have hall : ∀ᵐ b ∂B.μ, ∀ v ∈ A, C.D.sec.part b v ∈ U b :=
      (ae_ball_iff hc).mpr fun v hv => (hU v).mp (hAM hv)
    filter_upwards [hdim, hall] with b hb ha
    have : FiniteDimensional ℂ (U b) := hb.1
    have hle : S b ≤ U b := by
      apply Submodule.topologicalClosure_minimal _ _ (U b).isClosed_of_finiteDimensional
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact ha v hv
    exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hb.2⟩
  · have hmem : M ≤ C.D.sec.fullSections S := by
      have hA : A ⊆ (C.D.sec.fullSections S : Set X.X.H) := by
        intro v hv
        exact View.mem_fullSections.mpr (Eventually.of_forall fun b =>
          Submodule.le_topologicalClosure _ (Submodule.subset_span
            (Set.mem_image_of_mem (C.D.sec.part b) hv)))
      exact hdense.trans (closure_minimal hA
        (C.D.sec.isClosed_fullSections S (Eventually.of_forall hclosed)))
    intro u
    let r := u - M.starProjection u
    have hall : ∀ᵐ b ∂B.μ, ∀ v ∈ A, ⟪C.D.sec.part b r, C.D.sec.part b v⟫_ℂ = 0 :=
      (ae_ball_iff hc).mpr fun _ hv => residual_orthogonal C h u (hAM hv)
    filter_upwards [View.mem_fullSections.mp (hmem (M.starProjection_apply_mem u)),
      hall, C.D.sec.part_add r (M.starProjection u)] with b hp ha hr
    have hker : S b ≤ (innerSL ℂ (C.D.sec.part b r)).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      exact ha v hv
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp
    intro y hy
    rw [show r + M.starProjection u = u from sub_add_cancel _ _] at hr
    rw [hr, add_sub_cancel_right]
    exact hker hy

section FibreProjection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem projection_positive_compact (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    [FiniteDimensional ℂ S] : PositiveCompact S.starProjection := by
  refine ⟨S.starProjection_isSymmetric, ?_, ?_⟩
  · intro x
    rw [← S.inner_starProjection_left_eq_right]
    exact S.re_inner_starProjection_nonneg x
  · have hid : IsCompactOperator (id : S → S) :=
      isCompactOperator_id_iff_finiteDimensional.mpr (inferInstance : FiniteDimensional ℂ S)
    exact (hid.comp_clm S.orthogonalProjectionOnto).clm_comp S.subtypeL

/-- A projection is its own rank-bounded approximant. Thus only the first d
true slots of a spectral frame can have nonzero image. -/
private theorem projection_number_zero (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    [FiniteDimensional ℂ S] {j : ℕ} (hj : Module.finrank ℂ S ≤ j) :
    number S.starProjection j = 0 := by
  apply Metric.infDist_zero_of_mem
  change Module.rank ℂ S.starProjection.range ≤ (j : Cardinal)
  rw [S.range_starProjection, ← Module.finrank_eq_rank]
  exact_mod_cast hj

/-- First expand the operator on the frame. Applying the expansion to the
projected input puts the projected frame on both sides of each coefficient. -/
private theorem fibre_projection_expansion (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    [FiniteDimensional ℂ S] {d : ℕ} (hr : Module.finrank ℂ S ≤ d) (e : Slot → H)
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (ht : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (he : ∀ i, S.starProjection (e i) = (padded (number S.starProjection) i : ℂ) • e i)
    (x : H) :
    S.starProjection x = ∑ i : Fin d,
      ⟪S.starProjection (e (i.val, true)), x⟫_ℂ • S.starProjection (e (i.val, true)) := by
  let a (i : Fin d) : Slot := (i.val, true)
  let R (i : Fin d) := (innerSL ℂ (e (a i))).smulRight (S.starProjection (e (a i)))
  have happ (y : H) : (∑ i, R i) y = ∑ i, ⟪e (a i), y⟫_ℂ • S.starProjection (e (a i)) :=
    map_sum (ContinuousLinearMap.apply ℂ H y) R Finset.univ
  have hoff (i : Fin d) (k : Slot) (hik : a i ≠ k) : ⟪e (a i), e k⟫_ℂ = 0 := by
    by_cases hi : e (a i) = 0
    · rw [hi, inner_zero_left]
    by_cases hk : e k = 0
    · rw [hk, inner_zero_right]
    exact ho.inner_eq_zero (show (⟨a i, hi⟩ : {l // e l ≠ 0}) ≠ ⟨k, hk⟩ from
      fun h => hik (congrArg Subtype.val h))
  have hop : S.starProjection = ∑ i, R i := by
    apply ContinuousLinearMap.ext_on ht
    rintro _ ⟨k, rfl⟩
    rw [happ]
    by_cases hk : ∃ i, a i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · by_cases hi : e (a i) = 0
        · simp [hi]
        have hn : ‖e (a i)‖ = 1 := ho.1 ⟨a i, hi⟩
        rw [inner_self_eq_one_of_norm_eq_one hn, one_smul]
      · intro j _ hji
        rw [hoff j (a i) (fun h => hji (Fin.ext (congrArg Prod.fst h))), zero_smul]
    · rw [Finset.sum_eq_zero (fun i _ => by
        rw [hoff i k (fun h => hk ⟨i, h⟩), zero_smul]), he k]
      rcases k with ⟨j, _ | _⟩
      · simp [padded]
      · have hj : d ≤ j := le_of_not_gt (fun h => hk ⟨⟨j, h⟩, rfl⟩)
        simp [padded, projection_number_zero S (hr.trans hj)]
  have hx := DFunLike.congr_fun hop (S.starProjection x)
  rw [Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x), happ] at hx
  simpa only [a, S.inner_starProjection_left_eq_right] using hx

end FibreProjection

/-- A full module of fibre rank at most d admits d uniformly bounded sections
giving the pointwise expansion of the global orthogonal projection. -/
theorem projection_expansion (C : Coordinate X) (hs : SingleFieldSpectralTheorem C.D.sec)
    {M : Submodule ℂ X.X.H} {d : ℕ} (h : C.D.sec.Full M d) [M.HasOrthogonalProjection] :
    ∃ e : Fin d → X.X.H, (∀ i, Uniform C.D.sec (e i) 1) ∧
      ∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (M.starProjection u) =
        ∑ i, ⟪C.D.sec.part b (e i), C.D.sec.part b u⟫_ℂ • C.D.sec.part b (e i) := by
  obtain ⟨S, hproj, hdim, hpart⟩ := section_projection_field C h
  have hp : ∀ᵐ b ∂B.μ, PositiveCompact (S b).starProjection := by
    filter_upwards [hdim] with b hb
    have : FiniteDimensional ℂ (S b) := hb.1
    exact projection_positive_compact (S b)
  obtain ⟨E, hE⟩ := hs (fun b => (S b).starProjection)
    (fun u => ⟨M.starProjection u, hpart u⟩) hp
  choose v hv using fun i : Fin d => E.measurable (i.val, true)
  let e (i : Fin d) := M.starProjection (v i)
  have he (i : Fin d) : ∀ᵐ b ∂B.μ,
      C.D.sec.part b (e i) = (S b).starProjection (E.vec b (i.val, true)) := by
    filter_upwards [hpart (v i), hv i] with b hb hi
    exact hb.trans (congrArg (S b).starProjection hi)
  refine ⟨e, ?_, ?_⟩
  · intro i
    filter_upwards [he i, E.norm_le_one (i.val, true)] with b hb hn
    rw [hb]
    exact ((S b).norm_starProjection_apply_le _).trans hn
  · intro u
    filter_upwards [hpart u, ae_all_iff.mpr he, hdim, E.orthonormal, E.total, hE]
      with b hu hb hr ho ht hd
    have : FiniteDimensional ℂ (S b) := hr.1
    simp only [hu, hb]
    exact fibre_projection_expansion (S b) hr.2 (E.vec b) ho ht hd.1 _

end RigidProducts.GeneralSpectral
