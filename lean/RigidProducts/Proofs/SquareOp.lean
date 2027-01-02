-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.TensorDetect
public import RigidProducts.Proofs.KernelTransport
public import RigidProducts.Proofs.Swap
public import RigidProducts.Proofs.GeneralProjection
public import RigidProducts.Proofs.ProveSubtract

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

namespace SquareOp

/-- Disintegration restricted to any measurable set of the base. -/
private theorem disintegrate (Y : Extension B) {g : Y.X.Ω → ℂ} (hg : Integrable g Y.X.μ)
    {U : Set B.Ω} (hU : MeasurableSet U) :
    IntegrableOn (fun b => ∫ z, g z ∂Y.law b) U B.μ ∧
    (∫ b in U, ∫ z, g z ∂Y.law b ∂B.μ) = ∫ z in Y.base.π ⁻¹' U, g z ∂Y.X.μ := by
  let κ : Kernel B.Ω Y.X.Ω := ⟨Y.law, Y.measurable_law⟩
  let ρ := Kernel.const Unit (B.μ.restrict U)
  have hdis : (κ ∘ₖ ρ) () = Y.X.μ.restrict (Y.base.π ⁻¹' U) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    ext A hA
    rw [Measure.bind_apply hA κ.aemeasurable, Measure.restrict_apply hA]
    exact (Y.disintegration A U hA hU).symm
  have hi : Integrable g ((κ ∘ₖ ρ) ()) := by
    rw [hdis]
    exact hg.integrableOn
  refine ⟨hi.integral_comp, ?_⟩
  rw [← hdis]
  exact (Kernel.integral_comp hi).symm

variable (D : Kernels s) (hop : D.op = Flattening.operator s.left s.right)

include hop in
/-- The matrix coefficients of the square operator in the original coordinates. -/
theorem pairing (k : s.total.X.H) (hk : BoundedField D.hs k) (h f : X.X.H) :
    Integrable (fun z => conj (h (s.left.π z)) * k z * f (s.right.π z)) s.total.X.μ ∧
    ⟪h, D.op k f⟫_ℂ =
      ∫ z, conj (h (s.left.π z)) * k z * f (s.right.π z) ∂s.total.X.μ := by
  obtain ⟨c, hb⟩ := Flattening.exists_integralBound_of_indepFun s.left s.right
    D.hs_law s.indepFun hk
  have he : (fun z => conj (s.left.pull h z) * k z * s.right.pull f z) =ᵐ[s.total.X.μ]
      fun z => conj (h (s.left.π z)) * k z * f (s.right.π z) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving h s.left.law,
      Lp.coeFn_compMeasurePreserving f s.right.law] with z hl hr
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg conj hl) rfl) hr
  rw [hop]
  exact ⟨(hb.integrable h f).congr he, (hb.inner_operator h f).trans (integral_congr_ae he)⟩

include hop in
/-- Left-coordinate indicator tests identify the output with the integral on each row. -/
theorem op_apply (k : s.total.X.H) (hk : BoundedField D.hs k) (f : X.X.H) :
    ∀ᵐ x ∂X.X.μ, D.op k f x = ∫ z, k z * f (s.right.π z) ∂D.rows.ν x := by
  have hi : Integrable (fun z => k z * f (s.right.π z)) s.total.X.μ :=
    (Lp.memLp k).integrable_mul ((Lp.memLp f).comp_measurePreserving s.right.law)
  have hd {U : Set X.X.Ω} (hU : MeasurableSet U) :=
    disintegrate (D.rowExtension D.row_prob D.row_meas) hi hU
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := ⇑(D.op k f)) (g := fun x => ∫ z, k z * f (s.right.π z) ∂D.rows.ν x)
    (fun _ _ _ => ((Lp.memLp (D.op k f)).integrable (by norm_num)).integrableOn)
    (fun _ hU _ => (hd hU).1) ?_
  intro U hU _
  let h := indicatorConstLp 2 hU (measure_ne_top X.X.μ U) (1 : ℂ)
  have he : h =ᵐ[X.X.μ] U.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  refine Eq.trans ?_ (hd hU).2.symm
  change (∫ x in U, D.op k f x ∂X.X.μ) =
    ∫ z in s.left.π ⁻¹' U, k z * f (s.right.π z) ∂s.total.X.μ
  rw [← L2.inner_indicatorConstLp_one hU (measure_ne_top X.X.μ U) (D.op k f),
    (pairing D hop k hk h f).2, ← integral_indicator (s.left.law.measurable hU)]
  apply integral_congr_ae
  filter_upwards [s.left.law.quasiMeasurePreserving.ae he] with z hz
  by_cases hzU : s.left.π z ∈ U <;> simp [hz, hzU]

include hop in
/-- The right marginal is the only extra row hypothesis for the kernel formula. -/
theorem formula
    (hm : ∀ᵐ x ∂X.X.μ, (D.rows.ν x).map s.right.π = X.law (X.base.π x)) :
    KernelFormula D where
  op_apply := op_apply D hop
  right_map := hm
  ae_rows := D.ae_rows D.row_prob D.row_meas

/-- The two coordinate orders have the same law, so recovery also works in reverse order. -/
theorem flip_coordinates (s : Pair X X) :
    ∀ᵐ z ∂s.total.X.μ, s.left.π (s.flip z) = s.right.π z ∧
      s.right.π (s.flip z) = s.left.π z := by
  let p (z : s.total.X.Ω) := (s.left.π z, s.right.π z)
  let r := s.generates.choose
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  have hrev : ∀ᵐ y ∂s.total.X.μ.map p, p (r y) = y := by
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hp.comp hr) measurable_id)).mpr
    filter_upwards [hrec] with z hz
    exact congrArg p hz
  have hsw : s.total.X.μ.map (Prod.swap ∘ p) = s.total.X.μ.map p := by
    rw [← s.total.bind_law,
      Measure.map_bind s.total.measurable_law.aemeasurable (measurable_swap.comp hp).aemeasurable,
      Measure.map_bind s.total.measurable_law.aemeasurable hp.aemeasurable]
    apply Measure.bind_congr_right
    filter_upwards [s.joint] with b hb
    change (s.total.law b).map p = _ at hb
    rw [← Measure.map_map measurable_swap hp, hb, Measure.prod_swap]
  rw [← hsw] at hrev
  filter_upwards [ae_of_ae_map (measurable_swap.comp hp).aemeasurable hrev] with z hz
  exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private theorem integral_flip {g : s.total.X.Ω → ℂ} (hg : Integrable g s.total.X.μ) :
    (∫ z, g z ∂s.total.X.μ) = ∫ z, g (s.flip z) ∂s.total.X.μ := by
  have hm : AEStronglyMeasurable g (s.total.X.μ.map s.flip) := by
    rw [s.flip_preserves.map_eq]
    exact hg.aestronglyMeasurable
  have he := integral_map s.flip_preserves.measurable.aemeasurable hm
  rwa [s.flip_preserves.map_eq] at he

include hop in
/-- Conjugating the matrix coefficient and exchanging the coordinates gives the adjoint. -/
theorem adj_op (ha : AdjointFormula D) :
    ∀ k, BoundedField D.hs k → D.op (D.adj k) = (D.op k).adjoint := by
  intro k hk
  have hka := BoundedAdjoints.of_conj_swap (D := D) ha k hk
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun h => ?_
  have hpair := pairing D hop k hk f h
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (D.op k h) f,
    (pairing D hop (D.adj k) hka h f).2, hpair.2, integral_flip (s := s) hpair.1,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ha k, flip_coordinates s] with z hz hflip
  change D.adj k z = conj (k (s.flip z)) at hz
  rw [hz, hflip.1, hflip.2, map_mul, map_mul, starRingEnd_self_apply]
  ring

include hop in
/-- Additivity follows directly from the integral bounds for the two summands. -/
theorem op_add (k l : s.total.X.H) (hk : BoundedField D.hs k) (hl : BoundedField D.hs l) :
    D.op (k + l) = D.op k + D.op l := by
  obtain ⟨_, hb⟩ := Flattening.exists_integralBound_of_indepFun s.left s.right
    D.hs_law s.indepFun hk
  obtain ⟨_, hc⟩ := Flattening.exists_integralBound_of_indepFun s.left s.right
    D.hs_law s.indepFun hl
  rw [hop]
  exact hb.operator_add hc

include hop in
/-- Scalar multiplication of a bounded kernel scales all matrix coefficients. -/
theorem op_smul (a : ℂ) (k : s.total.X.H) (hk : BoundedField D.hs k) :
    D.op (a • k) = a • D.op k := by
  obtain ⟨_, hb⟩ := Flattening.exists_integralBound_of_indepFun s.left s.right
    D.hs_law s.indepFun hk
  rw [hop]
  symm
  apply Flattening.eq_operator_of_integral
  intro h f
  change ⟪h, a • Flattening.operator s.left s.right k f⟫_ℂ = _
  rw [inner_smul_right, hb.inner_operator, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a k] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul]
  ac_rfl

include hop in
/-- A uniform bound on the fibre norms bounds the global operator norm. -/
theorem op_norm_le (k : s.total.X.H) (c : ℝ) (hk : Uniform D.hs k c) : ‖D.op k‖ ≤ c := by
  obtain ⟨b, hb⟩ := Filter.Eventually.exists hk
  rw [hop]
  exact (Flattening.integralBound_of_indepFun s.left s.right D.hs_law s.indepFun
    (c := ⟨c, (norm_nonneg _).trans hb⟩) hk).operator_norm_le

include hop in
/-- Rectangle detection applied to the difference gives faithfulness on bounded kernels. -/
theorem faith : ∀ k l, BoundedField D.hs k → BoundedField D.hs l → D.op k = D.op l → k = l := by
  intro k l hk hl he
  have hsub : BoundedField D.hs (k - l) := by
    obtain ⟨c, hc⟩ := hk
    obtain ⟨d, hd⟩ := hl
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd, D.hs.part_add (k - l) l] with b h₁ h₂ ha
    rw [sub_add_cancel] at ha
    rw [eq_sub_iff_add_eq.mpr ha.symm]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  apply sub_eq_zero.mp
  apply GeneralSpectral.flatten_detect s.left s.right s.generates D.hs_law s.indepFun _ hsub
  have hadd := op_add D hop (k - l) l hsub hl
  rw [sub_add_cancel, he] at hadd
  rw [← hop]
  exact add_right_cancel (hadd.symm.trans (zero_add _).symm)

end SquareOp
end RigidProducts
