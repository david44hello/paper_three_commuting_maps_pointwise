-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralRows
public import RigidProducts.Proofs.GeneralProjection
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.LinearOp

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace RigidProducts
namespace GeneralSpectral
variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- A measurable function of conditional L² norm at most one is a bounded section. -/
theorem lift_unit {Y : Extension B} (W : View B Y.X) (hW : W.ν = Y.law)
    (f : Y.X.Ω → ℂ) (hm : Measurable f)
    (h : ∀ᵐ b ∂B.μ, eLpNorm f 2 (Y.law b) ≤ 1) :
    ∃ k : Y.X.H, Uniform W k 1 ∧ k =ᵐ[Y.X.μ] f := by
  have hf : MemLp f 2 Y.X.μ := by
    apply (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable).mpr
    rw [← Y.lintegral_law (hm.eNorm.pow_const _)]
    refine lt_of_le_of_lt (b := ∫⁻ _b, (1 : ℝ≥0∞) ∂B.μ) (lintegral_mono_ae ?_) (by simp)
    filter_upwards [h] with b hb
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos two_ne_zero ENNReal.ofNat_ne_top),
      ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top]
    exact (ENNReal.rpow_le_rpow hb ENNReal.toReal_nonneg).trans_eq (ENNReal.one_rpow _)
    exact hm.aestronglyMeasurable
  refine ⟨hf.toLp f, ?_, hf.coeFn_toLp⟩
  have he := Y.ae_law hf.coeFn_toLp
  rw [← hW] at he h
  filter_upwards [h, he, W.represent (hf.toLp f)] with b hb he' hr
  rw [← eLpNorm_congr_ae (hr.trans he'), ← Lp.eNorm_def, ← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hb)

/-- Conditional independence puts the rank-one formula in the relative square. -/
theorem rankOne_mem (D : Kernels s) {e : X.X.H} (he : Uniform D.sec e 1) :
    ∃ k : s.total.X.H, Uniform D.hs k 1 ∧
      ∀ᵐ z ∂s.total.X.μ, k z = e (s.left.π z) * star (e (s.right.π z)) := by
  have hm := (Lp.stronglyMeasurable e).measurable
  have hs : Measurable (star (⇑e)) := Complex.continuous_conj.measurable.comp hm
  apply lift_unit D.hs D.hs_law _ ((hm.comp s.left.law.measurable).mul
    (hs.comp s.right.law.measurable))
  have hnorm : ∀ᵐ b ∂B.μ, eLpNorm e 2 (X.law b) ≤ 1 := by
    rw [← D.sec_law]
    filter_upwards [he, D.sec.represent e] with b hb hr
    rw [← eLpNorm_congr_ae hr, ← Lp.eNorm_def, ← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal hb
  filter_upwards [hnorm, s.joint, s.indepFun] with b hb hj hi
  have hp : MeasurePreserving (fun z => (s.left.π z, s.right.π z)) (s.total.law b)
      ((X.law b).prod (X.law b)) :=
    ⟨s.left.law.measurable.prodMk s.right.law.measurable, hj⟩
  have hl : MeasurePreserving s.left.π (s.total.law b) (X.law b) :=
    measurePreserving_fst.comp hp
  have hr : MeasurePreserving s.right.π (s.total.law b) (X.law b) :=
    measurePreserving_snd.comp hp
  have h := Flattening.independent_product_norm (hm.comp hl.measurable) (hs.comp hr.measurable)
    (hi.comp hm hs)
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hl,
      eLpNorm_comp_measurePreserving hs.aestronglyMeasurable hr, eLpNorm_star] at h
  exact h.trans_le ((mul_le_mul' hb hb).trans_eq (one_mul _))


/-- Applying the kernel of a section gives its conditional rank-one operator. -/
theorem rankOne_action (F : KernelFormula D) (e : X.X.H) (P : s.total.X.H)
    (hp : BoundedField D.hs P)
    (he : ∀ᵐ z ∂s.total.X.μ, P z = e (s.left.π z) * star (e (s.right.π z))) (u : X.X.H) :
    ∀ᵐ b ∂B.μ, D.sec.part b (D.op P u) =
      ⟪D.sec.part b e, D.sec.part b u⟫_ℂ • D.sec.part b e := by
  let g (b : B.Ω) := ∫ x, ⟪e x, u x⟫_ℂ ∂X.law b
  have hsm := (Lp.stronglyMeasurable e).inner (𝕜 := ℂ) (Lp.stronglyMeasurable u)
  have hop : ∀ᵐ x ∂X.X.μ, D.op P u x = g (X.base.π x) * e x := by
    filter_upwards [F.op_apply P hp u, F.right_map, F.ae_rows he, GeneralRows.left_ae F]
      with x hx hm hr hl
    unfold g
    rw [hx, ← hm, integral_map_of_stronglyMeasurable s.right.law.measurable hsm,
      ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hr, hl] with z hz hleft
    rw [hz, hleft, RCLike.inner_apply']
    change e x * star (e (s.right.π z)) * u (s.right.π z) =
      star (e (s.right.π z)) * u (s.right.π z) * e x
    ring
  have ha := X.ae_law hop
  have hb := X.ae_base_fibre
  rw [← D.sec_law] at ha hb
  filter_upwards [ha, hb, D.sec.represent (D.op P u), D.sec.represent e, D.sec.represent u]
    with b ha' hb' hP he' hu
  have hg : ⟪D.sec.part b e, D.sec.part b u⟫_ℂ = g b := by
    unfold g
    rw [L2.inner_def, ← D.sec_law]
    apply integral_congr_ae
    filter_upwards [he', hu] with x h₁ h₂
    rw [h₁, h₂]
  rw [hg]
  apply Lp.ext
  filter_upwards [ha', hb', hP, he', Lp.coeFn_smul (g b) (D.sec.part b e)]
    with x ho hx hy he'' hsmul
  rw [hy, ho, hx, hsmul, Pi.smul_apply, he'', smul_eq_mul]

/-- Pairing with a rank-one kernel reads a single diagonal matrix entry. -/
theorem rankOne_test (F : KernelFormula D) (e : X.X.H) (P : s.total.X.H)
    (he : ∀ᵐ z ∂s.total.X.μ, P z = e (s.left.π z) * star (e (s.right.π z)))
    (k : s.total.X.H) (hk : BoundedField D.hs k) : ⟪P, k⟫_ℂ = ⟪e, D.op k e⟫_ℂ := by
  let κ : Kernel X.X.Ω s.total.X.Ω := ⟨D.rows.ν, D.row_meas⟩
  let : IsMarkovKernel κ := ⟨D.row_prob⟩
  have hx : (κ ∘ₖ Kernel.const Unit X.X.μ) () = s.total.X.μ := by
    change X.X.μ.bind D.rows.ν = s.total.X.μ
    ext A hA
    rw [Measure.bind_apply hA D.row_meas.aemeasurable]
    simpa using (D.row_law A Set.univ hA MeasurableSet.univ).symm
  have hi : Integrable (fun z => ⟪P z, k z⟫_ℂ) ((κ ∘ₖ Kernel.const Unit X.X.μ) ()) := by
    rw [hx]
    exact L2.integrable_inner P k
  have hh := Kernel.integral_comp hi
  rw [hx] at hh
  rw [L2.inner_def, hh, L2.inner_def]
  change (∫ x, ∫ z, ⟪P z, k z⟫_ℂ ∂D.rows.ν x ∂X.X.μ) = _
  apply integral_congr_ae
  filter_upwards [F.op_apply k hk e, F.ae_rows he, GeneralRows.left_ae F] with x hop hr hl
  rw [hop, RCLike.inner_apply', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hr, hl] with z hz hleft
  rw [hz, hleft, RCLike.inner_apply']
  change star (e x * star (e (s.right.π z))) * k z = star (e x) * (k z * e (s.right.π z))
  rw [star_mul, star_star]
  ring

theorem rankOne_kernel (C : Coordinate X) (e : X.X.H) (he : Uniform C.D.sec e 1) :
    ∃ P : C.K, BoundedField C.D.hs P ∧
      (∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) =
        ⟪C.D.sec.part b e, C.D.sec.part b u⟫_ℂ • C.D.sec.part b e) ∧
      ∀ k : C.K, BoundedField C.D.hs k → ⟪P,k⟫_ℂ = ⟪e,C.D.op k e⟫_ℂ := by
  obtain ⟨P, hp, h⟩ := rankOne_mem C.D he
  exact ⟨P, ⟨_, hp⟩, rankOne_action C.ops.formula e P ⟨_, hp⟩ h,
    rankOne_test C.ops.formula e P h⟩


/-- Sum the conditional rank-one formulas on a common conull set. -/
theorem finite_kernel (C : Coordinate X) (m : ℕ) (e : Fin m → X.X.H)
    (he : ∀ i, Uniform C.D.sec (e i) 1) :
    ∃ P : C.K, BoundedField C.D.hs P ∧ ∀ u : X.X.H, ∀ᵐ b ∂B.μ,
      C.D.sec.part b (C.D.op P u) = ∑ i,
        ⟪C.D.sec.part b (e i), C.D.sec.part b u⟫_ℂ • C.D.sec.part b (e i) := by
  suffices h : ∀ t : Finset (Fin m), ∃ P : C.K, BoundedField C.D.hs P ∧
      ∀ u : X.X.H, ∀ᵐ b ∂B.μ,
        C.D.sec.part b (C.D.op P u) = ∑ i ∈ t,
          ⟪C.D.sec.part b (e i), C.D.sec.part b u⟫_ℂ • C.D.sec.part b (e i) from
    h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have hzero : BoundedField C.D.hs 0 := by
      refine ⟨0, ?_⟩
      filter_upwards [C.D.hs.part_smul 0 0] with b hb
      simp only [zero_smul] at hb
      simp [hb]
    have hop := C.ops.formula.smul 0 _ hzero
    simp only [zero_smul] at hop
    refine ⟨0, hzero, fun u => ?_⟩
    filter_upwards [C.D.sec.part_smul 0 u] with b hb
    simp only [zero_smul] at hb
    rw [hop, Finset.sum_empty]
    change C.D.sec.part b ((0 : ℂ) • C.D.op 0 u) = 0
    rwa [zero_smul]
  | @insert i t hi ih =>
    obtain ⟨P, hp, hP, -⟩ := rankOne_kernel C (e i) (he i)
    obtain ⟨Q, hq, hQ⟩ := ih
    refine ⟨P + Q, ?_, fun u => ?_⟩
    · obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      refine ⟨c + d, ?_⟩
      filter_upwards [C.D.hs.part_add P Q, hc, hd] with b hadd h₁ h₂
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    · rw [C.ops.formula.add _ _ hp hq]
      change ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u + C.D.op Q u) = _
      filter_upwards [C.D.sec.part_add (C.D.op P u) (C.D.op Q u), hP u, hQ u] with b ha h₁ h₂
      rw [ha, Finset.sum_insert hi, h₁, h₂]

end GeneralSpectral
end RigidProducts
