-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.WeakField

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.WeakField
open GeneralSpectral

variable {B : System} {X : Extension B} {u : ∀ b, Space X b}

/-- The integrated pairing with a bounded weakly measurable field is represented
by a vector in the global Hilbert space. -/
private theorem Reads.pairing (h : Reads X u) (hu : ∀ᵐ b ∂B.μ, ‖u b‖ ≤ 1) :
    ∃ f : X.X.H, ∀ v : X.X.H,
      Integrable (fun b => ⟪u b, X.view.part b v⟫_ℂ) B.μ ∧
      ⟪f, v⟫_ℂ = ∫ b, ⟪u b, X.view.part b v⟫_ℂ ∂B.μ := by
  let q (v : X.X.H) (b : B.Ω) := ⟪u b, X.view.part b v⟫_ℂ
  have bound (v) : ∀ᵐ b ∂B.μ, ‖q v b‖ ≤ ‖X.view.size v b‖ := by
    filter_upwards [hu, X.view.part_size v] with b hb hv
    rw [← hv]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have hi (v) : Integrable (q v) B.μ := by
    have hm : AEMeasurable (q v) B.μ :=
      (Complex.continuous_conj.measurable.comp_aemeasurable (h v)).congr
        (Eventually.of_forall fun _ => inner_conj_symm _ _)
    exact ((Lp.memLp (X.view.size v)).integrable (by norm_num)).norm.mono'
      hm.aestronglyMeasurable (bound v)
  let L : X.X.H →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ b, q v b ∂B.μ
      map_add' := by
        intro v w
        rw [← integral_add (hi v) (hi w)]
        apply integral_congr_ae
        filter_upwards [X.view.part_add v w] with b hb
        simp only [q, hb, inner_add_right]
      map_smul' := by
        intro z v
        change (∫ b, q (z • v) b ∂B.μ) = z * ∫ b, q v b ∂B.μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [X.view.part_smul z v] with b hb
        simp only [q, hb, inner_smul_right] }
  have hL (v) : ‖L v‖ ≤ 1 * ‖v‖ := by
    have hv := Lp.memLp (X.view.size v)
    refine (norm_integral_le_of_norm_le (hv.integrable (by norm_num)).norm (bound v)).trans ?_
    rw [one_mul, ← X.view.norm_size v, Lp.norm_def,
      integral_norm_eq_lintegral_eNorm hv.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable]
    exact ENNReal.toReal_mono hv.eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  let T := L.mkContinuous 1 hL
  exact ⟨(InnerProductSpace.toDual ℂ X.X.H).symm T, fun v =>
    ⟨hi v, InnerProductSpace.toDual_symm_apply (y := T) (x := v)⟩⟩

private theorem restrict_pairing {S : Set B.Ω} (hS : MeasurableSet S) {v w : X.X.H}
    (hw : Restricts X.view S v w) (a : ∀ b, Space X b) :
    (∫ b in S, ⟪a b, X.view.part b v⟫_ℂ ∂B.μ) =
      ∫ b, ⟪a b, X.view.part b w⟫_ℂ ∂B.μ := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [hw] with b hb
  by_cases hs : b ∈ S
  · rw [Set.indicator_of_mem hs, hb.1 hs]
  · rw [Set.indicator_of_notMem hs, hb.2 hs, inner_zero_right]

/-- A weakly measurable field bounded by one comes from a global section. -/
theorem Reads.represent (h : Reads X u) (hu : ∀ᵐ b ∂B.μ, ‖u b‖ ≤ 1) :
    ∃ f : X.X.H, ∀ᵐ b ∂B.μ, X.view.part b f = u b := by
  obtain ⟨f, hf⟩ := h.pairing hu
  refine ⟨f, ?_⟩
  have hv := view_inner_integral X.view (X := X) rfl f
  have test (v : X.X.H) : ∀ᵐ b ∂B.μ,
      ⟪X.view.part b f, X.view.part b v⟫_ℂ = ⟪u b, X.view.part b v⟫_ℂ := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (hv v).1.integrableOn) (fun _ _ _ => (hf v).1.integrableOn)
    intro S hS _
    obtain ⟨w, hw⟩ := exists_view_restriction X.view (X := X) rfl hS v
    rw [restrict_pairing hS hw (fun b => X.view.part b f), restrict_pairing hS hw u,
      ← (hv w).2, (hf w).2]
  obtain ⟨v, hd⟩ := X.view.dense_parts (X := X) rfl
  filter_upwards [hd, ae_all_iff.mpr (fun n => test (v n))] with b hb he
  apply ext_inner_right ℂ
  intro x
  exact hb.induction_on (p := fun y => ⟪X.view.part b f, y⟫_ℂ = ⟪u b, y⟫_ℂ) x
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) he

end RigidProducts.WeakField
