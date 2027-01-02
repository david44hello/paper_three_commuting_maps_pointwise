-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

section Fibrewise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : Slot → H} {d : Slot → ℝ} {δ : ℝ} {T P : H →L[ℂ] H}

private theorem frame_inner_zero
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    {i j : Slot} (hij : i ≠ j) : ⟪e i, e j⟫_ℂ = 0 := by
  by_cases hi : e i = 0
  · rw [hi, inner_zero_left]
  by_cases hj : e j = 0
  · rw [hj, inner_zero_right]
  exact ho.inner_eq_zero (show (⟨i, hi⟩ : {i // e i ≠ 0}) ≠ ⟨j, hj⟩ from
    fun h => hij (congrArg Subtype.val h))

/-- The images of distinct retained vectors are separated by more than δ.
A finite cover of the image of the unit ball therefore bounds their number. -/
private theorem finite_cut_slots (hc : IsCompactOperator T)
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (hd : ∀ i, T (e i) = (d i : ℂ) • e i)
    (hδ : 0 < δ) (hn : ∀ i, δ < d i → e i ≠ 0) :
    Finite {i // δ < d i} := by
  let J := {i // δ < d i}
  have hnorm (i : J) : ‖e i‖ = 1 := ho.1 ⟨i, hn i i.property⟩
  have hsep (i j : J) (hij : i ≠ j) : δ < dist (T (e i)) (T (e j)) := by
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have h := norm_inner_le_norm (𝕜 := ℂ) (e i) (T (e i) - T (e j))
    rw [inner_sub_right, hd i, hd j, inner_smul_right, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (hnorm i), frame_inner_zero ho hne,
      mul_one, mul_zero, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg (hδ.trans i.property).le, hnorm i, one_mul] at h
    rw [dist_eq_norm, hd i, hd j]
    exact i.property.trans_le h
  have hc' : IsCompactOperator T.toLinearMap := hc
  obtain ⟨K, hK, hTK⟩ := hc'.image_closedBall_subset_compact 1
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (δ / 2) (half_pos hδ)
  have hnear (i : J) : ∃ y : s, dist (T (e i)) y < δ / 2 := by
    have hi : T (e i) ∈ K := hTK ⟨e i, by simp [hnorm i], rfl⟩
    obtain ⟨y, hy, hiy⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨y, hy⟩, hiy⟩
  choose c hclose using hnear
  let : Finite s := hs.to_subtype
  refine Finite.of_injective c ?_
  intro i j heq
  by_contra hij
  have hi := hclose i
  rw [heq] at hi
  have hlt := (dist_triangle_right (T (e i)) (T (e j)) (c j)).trans_lt
    (add_lt_add hi (hclose j))
  rw [add_halves] at hlt
  exact (hsep i j hij).asymm hlt

/-- On each frame vector the finite sum either keeps that vector or vanishes. -/
private theorem cut_sum_frame [Fintype {i // δ < d i}]
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (hn : ∀ i, δ < d i → e i ≠ 0) (j : Slot) :
    (∑ i : {i // δ < d i}, ⟪e i, e j⟫_ℂ • e i) = (mark δ (d j) : ℂ) • e j := by
  by_cases hj : δ < d j
  · rw [Finset.sum_eq_single_of_mem (⟨j, hj⟩ : {i // δ < d i}) (Finset.mem_univ _)]
    · have hnorm : ‖e j‖ = 1 := ho.1 ⟨j, hn j hj⟩
      simp [mark, hj, hnorm]
    · intro i _ hij
      have hne : i.val ≠ j := fun h => hij (Subtype.ext h)
      rw [frame_inner_zero ho hne, zero_smul]
  · rw [mark, ite_eq_right hj, Complex.ofReal_zero, zero_smul]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ j := fun h => hj (h ▸ i.property)
    rw [frame_inner_zero ho hne, zero_smul]

/-- An eigenvector can have a nonzero coefficient only at slots with the
same eigenvalue. This handles repeated eigenvalues and the kernel together. -/
private theorem cut_on_eigenvector
    (ht : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hs : T.toLinearMap.IsSymmetric) (hP : P.toLinearMap.IsSymmetric)
    (hd : ∀ i, T (e i) = (d i : ℂ) • e i)
    (hp : ∀ i, P (e i) = (mark δ (d i) : ℂ) • e i)
    (t : ℝ) (v : H) (hv : T v = (t : ℂ) • v) :
    P v = (mark δ t : ℂ) • v := by
  suffices h : innerSL ℂ (P v) = innerSL ℂ ((mark δ t : ℂ) • v) from
    ext_inner_right ℂ (fun w => DFunLike.congr_fun h w)
  apply ContinuousLinearMap.ext_on ht
  rintro _ ⟨i, rfl⟩
  rw [innerSL_apply_apply, innerSL_apply_apply, hP.apply_clm, hp i,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  by_cases hzero : ⟪v, e i⟫_ℂ = 0
  · rw [hzero, mul_zero, mul_zero]
  have h := hs.apply_clm v (e i)
  rw [hv, hd i, inner_smul_left, Complex.conj_ofReal, inner_smul_right] at h
  have heq : t = d i := Complex.ofReal_injective (mul_right_cancel₀ hzero h)
  rw [heq]

end Fibrewise

variable {B : System} {X : Extension B}

/-- A homogeneous positive field admits a bounded spectral cut above every
positive threshold, given kernels for finite sums of rank-one operators. -/
theorem chooseCut (C : Coordinate X) (hs : SingleFieldSpectralTheorem C.D.sec)
    (k : C.K) (hp : PositiveField C k) (hom : C.Homogeneous k) (δ : ℝ) (hδ : 0 < δ)
    (r : ∀ (m : ℕ) (e : Fin m → X.X.H), (∀ i, Uniform C.D.sec (e i) 1) →
      ∃ P : C.K, BoundedField C.D.hs P ∧ ∀ u : X.X.H, ∀ᵐ b ∂B.μ,
        C.D.sec.part b (C.D.op P u) =
          ∑ i, ⟪C.D.sec.part b (e i), C.D.sec.part b u⟫_ℂ • C.D.sec.part b (e i)) :
    ∃ P : C.K, BoundedField C.D.hs P ∧ ∀ᵐ b ∂B.μ, ∀ (t : ℝ) (v : Fibre C.D.sec b),
      field C k b v = (t : ℂ) • v → field C P b v = (mark δ t : ℂ) • v := by
  obtain ⟨E, hdiag, hne⟩ := hs.diagonalize hp hom
  let d := padded (C.spectrum k)
  have hnonzero : ∀ᵐ b ∂B.μ, ∀ i, δ < d i → E.vec b i ≠ 0 := by
    filter_upwards [hne] with b hb
    rintro ⟨j, flag⟩ hj
    cases flag with
    | false => exact (not_lt.mpr hδ.le hj).elim
    | true => exact hb j (hδ.trans hj).ne'
  -- Homogeneity makes the selected slots independent of the base point.
  let J := {i // δ < d i}
  have hfin : Finite J := by
    obtain ⟨b, hpos, ho, hd, hn⟩ :=
      (hp.2.and (E.orthonormal.and (Eventually.and hdiag hnonzero))).exists
    exact finite_cut_slots hpos.compact ho hd hδ hn
  let : Fintype J := Fintype.ofFinite J
  let m := Fintype.card J
  let a : Fin m ≃ J := (Fintype.equivFin J).symm
  choose u hu using E.measurable
  let e : Fin m → X.X.H := fun i => u (a i)
  have he (i : Fin m) : Uniform C.D.sec (e i) 1 := by
    filter_upwards [hu (a i), E.norm_le_one (a i)] with b hb hbound
    exact hb.symm ▸ hbound
  obtain ⟨P, hP, hsum⟩ := r m e he
  have hcut : Diagonal C P E (fun i => mark δ (d i)) := by
    unfold Diagonal
    apply ae_all_iff.mpr
    intro j
    filter_upwards [E.orthonormal, hnonzero, ae_all_iff.mpr hu, hsum (u j),
      C.ops.singular.realise.choose_spec.2.2 P hP (u j)] with b ho hn hsec hr hact
    rw [← hsec j, ← hact, hr]
    simp only [e, hsec]
    exact (a.sum_comp (fun i : J => ⟪E.vec b i, E.vec b j⟫_ℂ • E.vec b i)).trans
      (cut_sum_frame ho hn j)
  refine ⟨P, hP, ?_⟩
  filter_upwards [E.total, hp.2, hdiag, hcut, hcut.selfAdjoint] with b ht hb hd hc hsa
  exact cut_on_eigenvector ht hb.symmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) hd hc

end RigidProducts.GeneralSpectral
