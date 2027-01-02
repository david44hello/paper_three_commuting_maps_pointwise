-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.BaseModule

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace RigidProducts

namespace BaseSingular

section Product

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

private theorem norm_sq {g : α → ℂ} (hg : Measurable g) (μ : Measure α) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofNat, lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]

private theorem integral_bound {g f : α → ℂ} (hg : Measurable g) (hf : Measurable f) :
    ‖∫ t, g t * f t ∂μ‖ₑ ≤ eLpNorm g 2 μ * eLpNorm f 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (hg.aestronglyMeasurable (μ := μ)) hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hg.smul hf).aestronglyMeasurable] at h
  exact (eNorm_integral_le_lintegral_eNorm _).trans h

variable [SFinite μ] (K L : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ)

private def row (x : α) : ℂ := ∫ t, K (x, t) * f t ∂μ

private theorem measurable_row : Measurable (row K f) := by
  have hm : Measurable (fun z : α × α => K z * f z.2) :=
    (Lp.stronglyMeasurable K).measurable.fun_mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Square the rowwise Cauchy–Schwarz estimate and integrate in the first variable. -/
private theorem row_bound : eLpNorm (row K f) 2 μ ≤ ‖K‖ₑ * ‖f‖ₑ := by
  have hK := (Lp.stronglyMeasurable K).measurable
  have hm := hK.eNorm.pow_const (2 : ℝ)
  rw [Lp.eNorm_def, Lp.eNorm_def,
    ← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 from zero_lt_two),
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq (measurable_row K f),
    norm_sq hK, lintegral_prod _ hm.aemeasurable,
    ← lintegral_mul_const _ (hm.lintegral_prod_right' (ν := μ))]
  apply lintegral_mono
  intro x
  have hx : Measurable (fun t => K (x, t)) := hK.comp measurable_prodMk_left
  have h := ENNReal.rpow_le_rpow
    (integral_bound (μ := μ) hx (Lp.stronglyMeasurable f).measurable)
    (show (0 : ℝ) ≤ 2 from zero_le_two)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq hx] at h
  exact h

private theorem row_mem : MemLp (row K f) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (row_bound K f).trans_lt (by finiteness)

/-- Row integrability for each test vector, so addition can pass under the integral. -/
private theorem row_integrable :
    ∀ᵐ x ∂μ, Integrable (fun t => K (x, t) * f t) μ := by
  filter_upwards [(Lp.memLp K).norm.integrable_sq.prod_right_ae] with x hx
  have hm : Measurable (fun t => K (x, t)) :=
    (Lp.stronglyMeasurable K).measurable.comp measurable_prodMk_left
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hx
  exact h.integrable_mul (Lp.memLp f)

private def linear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (row_mem K u).toLp _
  map_add' u v := by
    apply Lp.ext
    have h := (row_mem K u).coeFn_toLp.add (row_mem K v).coeFn_toLp
    refine (row_mem K (u + v)).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (h.symm.trans (Lp.coeFn_add _ _).symm))
    filter_upwards [row_integrable K u, row_integrable K v] with x hu hv
    rw [Pi.add_apply, row, row, row, ← integral_add hu hv]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with t ht
    rw [ht, Pi.add_apply, mul_add]
  map_smul' a u := by
    apply Lp.ext
    have h := (row_mem K u).coeFn_toLp.fun_comp (a • ·)
    refine (row_mem K (a • u)).coeFn_toLp.trans
      (EventuallyEq.trans ?_ (h.symm.trans (Lp.coeFn_smul a _).symm))
    filter_upwards with x
    change row K (a • u) x = a • row K u x
    rw [row, row, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a u] with t ht
    rw [ht, Pi.smul_apply, mul_smul_comm]

private theorem linear_bound : ‖linear K f‖ ≤ ‖K‖ * ‖f‖ := by
  change ‖(row_mem K f).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness) (row_bound K f)

private def op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (linear K).mkContinuous ‖K‖ (linear_bound K)

private theorem op_ae : op K f =ᵐ[μ] row K f :=
  (row_mem K f).coeFn_toLp

private theorem op_norm : ‖op K‖ ≤ ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (linear_bound K)

private theorem op_sub : op (K - L) = op K - op L := by
  apply ContinuousLinearMap.ext
  intro u
  change op (K - L) u = op K u - op L u
  apply Lp.ext
  filter_upwards [op_ae (K - L) u, Lp.coeFn_sub (op K u) (op L u), op_ae K u, op_ae L u,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_sub K L), row_integrable K u, row_integrable L u]
    with x hsub hout hk hl hin ik il
  rw [hsub, hout, Pi.sub_apply, hk, hl, row, row, row, ← integral_sub ik il]
  apply integral_congr_ae
  filter_upwards [hin] with t ht
  rw [ht, Pi.sub_apply, sub_mul]

end Product

variable {B : System} {X : Extension B} (s : Pair X X)

/-- The recovery map pushes the product of the conditional laws back to the square. -/
private theorem inverse_law :
    ∀ᵐ b ∂B.μ, MeasurePreserving s.generates.choose ((X.law b).prod (X.law b))
      (s.total.law b) := by
  filter_upwards [s.joint, s.total.ae_law s.generates.choose_spec.2] with b hj hr
  refine ⟨s.generates.choose_spec.1, ?_⟩
  rw [← hj, Measure.map_map s.generates.choose_spec.1
    (s.left.law.measurable.prodMk s.right.law.measurable)]
  exact (Measure.map_congr (show s.generates.choose ∘
    (fun z => (s.left.π z, s.right.π z)) =ᵐ[s.total.law b] id from hr)).trans Measure.map_id

private def field (b : B.Ω) (k : s.total.X.H) : Lp ℂ 2 (X.law b) →L[ℂ] Lp ℂ 2 (X.law b) :=
  open Classical in
  if h : MeasurePreserving s.generates.choose ((X.law b).prod (X.law b)) (s.total.law b) then
    op (Lp.compMeasurePreservingₗᵢ ℂ s.generates.choose h (s.total.fibrePart b k))
  else 0

private theorem field_sub (k l : s.total.X.H) :
    ∀ᵐ b ∂B.μ, ‖field s b k - field s b l‖ ≤ ‖s.total.view.part b (k - l)‖ := by
  filter_upwards [inverse_law s, s.total.fibrePart_sub k l] with b hb hsub
  change _ ≤ ‖s.total.fibrePart b (k - l)‖
  rw [field, field, dite_eq_left hb, dite_eq_left hb, ← op_sub, ← map_sub, ← hsub]
  exact (op_norm _).trans_eq (LinearIsometry.norm_map _ _)

private theorem field_zero : ∀ᵐ b ∂B.μ, field s b 0 = 0 := by
  filter_upwards [inverse_law s, s.total.fibrePart_sub (0 : s.total.X.H) 0] with b hb hz
  rw [sub_self, sub_self] at hz
  rw [field, dite_eq_left hb, hz, map_zero]
  exact norm_le_zero_iff.mp ((op_norm _).trans_eq norm_zero)

private theorem field_apply (k : s.total.X.H) (f : X.X.H) :
    ∀ᵐ b ∂B.μ, ∀ᵐ x ∂X.law b, field s b k (X.fibrePart b f) x =
      ∫ t, k (s.generates.choose (x, t)) * f t ∂X.law b := by
  filter_upwards [inverse_law s, s.total.fibrePart_ae k, X.fibrePart_ae f] with b hb hk hf
  rw [field, dite_eq_left hb]
  let K := Lp.compMeasurePreserving s.generates.choose hb (s.total.fibrePart b k)
  have hK : K =ᵐ[(X.law b).prod (X.law b)] k ∘ s.generates.choose :=
    (Lp.coeFn_compMeasurePreserving _ hb).trans (hb.quasiMeasurePreserving.ae_eq_comp hk)
  refine (op_ae K (X.fibrePart b f)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hK] with x hx
  apply integral_congr_ae
  filter_upwards [hx, hf] with t ht hft
  exact congrArg₂ (· * ·) ht hft

end BaseSingular

open BaseSingular

variable {B : System} {X : Extension B}

/-- The operators of a relative square act fibrewise. On each pair of kernels
the operator norm difference is bounded by the conditional L² distance. -/
theorem Pair.fibre_operators (s : Pair X X)
    (hop : ∀ k, BoundedField s.total.view k → ∀ f : X.X.H, ∀ᵐ x ∂X.X.μ,
      Flattening.operator s.left s.right k f x =
        ∫ t, k (s.generates.choose (x, t)) * f t ∂X.law (X.base.π x)) :
    ∃ F : ∀ b, s.total.X.H → Lp ℂ 2 (X.law b) →L[ℂ] Lp ℂ 2 (X.law b),
      (∀ k l, ∀ᵐ b ∂B.μ, ‖F b k - F b l‖ ≤ ‖s.total.view.part b (k - l)‖) ∧
      (∀ᵐ b ∂B.μ, F b 0 = 0) ∧
      ∀ k, BoundedField s.total.view k → ∀ f : X.X.H, ∀ᵐ b ∂B.μ,
        X.view.part b (Flattening.operator s.left s.right k f) = F b k (X.view.part b f) := by
  refine ⟨field s, field_sub s, field_zero s, ?_⟩
  intro k hk f
  filter_upwards [field_apply s k f, X.ae_law (hop k hk f), X.ae_base_fibre,
    X.fibrePart_ae (Flattening.operator s.left s.right k f)] with b hF hglobal hbase hpart
  apply Lp.ext
  refine hpart.trans ?_
  filter_upwards [hF, hglobal, hbase] with x hx hg hb
  rw [hg, hb]
  exact hx.symm

end RigidProducts
