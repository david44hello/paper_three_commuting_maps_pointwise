-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RigidProducts

variable {B : System}

namespace Extension

variable (X : Extension B)

theorem measurable_law : Measurable X.law :=
  Measure.measurable_of_measurable_coe _ X.measurable

theorem bind_law : B.μ.bind X.law = X.X.μ := by
  ext A hA
  rw [Measure.bind_apply hA X.measurable_law.aemeasurable]
  simpa using (X.disintegration A Set.univ hA MeasurableSet.univ).symm

theorem ae_law {p : X.X.Ω → Prop} (hp : ∀ᵐ x ∂X.X.μ, p x) :
    ∀ᵐ b ∂B.μ, ∀ᵐ x ∂X.law b, p x := by
  apply Measure.ae_ae_of_ae_bind X.measurable_law.aemeasurable
  rwa [X.bind_law]

/-- The two transported kernels agree on rectangles by the factor identity. -/
theorem law_preserving :
    ∀ᵐ b ∂B.μ, MeasurePreserving X.X.T (X.law b) (X.law (B.T b)) := by
  let κ : Kernel B.Ω X.X.Ω := ⟨X.law, X.measurable_law⟩
  let : IsMarkovKernel κ := ⟨X.prob⟩
  have h : κ.map X.X.T =ᵐ[B.μ] κ.comap B.T B.T.measurable := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro D A hD hA
    rw [Measure.compProd_apply_prod hD hA, Measure.compProd_apply_prod hD hA]
    simp_rw [Kernel.map_apply' _ X.X.T.measurable _ hA, Kernel.comap_apply]
    change (∫⁻ b in D, X.law b (X.X.T ⁻¹' A) ∂B.μ) =
      ∫⁻ b in D, X.law (B.T b) A ∂B.μ
    rw [B.preserves.setLIntegral_comp_emb B.T.measurableEmbedding
      (fun b => X.law b A) D,
      ← X.disintegration _ _ (X.X.T.measurable hA) hD,
      ← X.disintegration _ _ hA (B.T.measurableSet_image.mpr hD),
      ← X.X.preserves.measure_preimage_equiv (A ∩ X.base.π ⁻¹' (B.T '' D))]
    apply measure_congr
    filter_upwards [X.base.intertwines] with x hx
    change X.base.π (X.X.T x) = B.T (X.base.π x) at hx
    simp only [Set.mem_preimage, Set.mem_inter_iff, hx, B.T.injective.mem_set_image]
  filter_upwards [h] with b hb
  rw [Kernel.map_apply _ X.X.T.measurable, Kernel.comap_apply] at hb
  exact ⟨X.X.T.measurable, hb⟩

section Sections

variable {E : Type*} [NormedAddCommGroup E]

/-- Disintegration of nonnegative integrals for the chosen representatives. -/
theorem lintegral_law {g : X.X.Ω → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ b, ∫⁻ x, g x ∂X.law b ∂B.μ) = ∫⁻ x, g x ∂X.X.μ := by
  rw [← Measure.lintegral_bind X.measurable_law.aemeasurable hg.aemeasurable, X.bind_law]

theorem ae_memLp_law (f : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, MemLp f 2 (X.law b) := by
  have hg := (Lp.stronglyMeasurable f).eNorm.pow_const (2 : ℝ≥0∞).toReal
  have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top (Lp.eLpNorm_lt_top f)
  rw [← X.lintegral_law hg] at hfin
  filter_upwards [ae_lt_top ((Measure.measurable_lintegral hg).comp X.measurable_law) hfin.ne]
    with b hb
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (Lp.stronglyMeasurable f).aestronglyMeasurable).mpr hb

/-- Restriction to a fibre. For each vector the fallback occurs only on a null set. -/
def fibrePart (b : B.Ω) (f : Lp E 2 X.X.μ) : Lp E 2 (X.law b) :=
  open Classical in
  if h : MemLp f 2 (X.law b) then h.toLp f else 0

theorem fibrePart_ae (f : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, X.fibrePart b f =ᵐ[X.law b] f := by
  filter_upwards [X.ae_memLp_law f] with b hb
  rw [fibrePart, dite_eq_left hb]
  exact hb.coeFn_toLp

theorem fibrePart_add (f g : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, X.fibrePart b (f + g) = X.fibrePart b f + X.fibrePart b g := by
  filter_upwards [X.fibrePart_ae (f + g), X.fibrePart_ae f, X.fibrePart_ae g,
    X.ae_law (Lp.coeFn_add f g)] with b hfg hf hg hadd
  exact Lp.ext (((hfg.trans hadd).trans (hf.add hg).symm).trans (Lp.coeFn_add _ _).symm)

theorem fibrePart_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (z : 𝕜) (f : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, X.fibrePart b (z • f) = z • X.fibrePart b f := by
  filter_upwards [X.fibrePart_ae (z • f), X.fibrePart_ae f, X.ae_law (Lp.coeFn_smul z f)]
    with b hzf hf hsmul
  apply Lp.ext
  exact ((hzf.trans hsmul).trans (hf.fun_comp (z • ·)).symm).trans (Lp.coeFn_smul z _).symm

theorem measurable_fibreNorm (f : Lp E 2 X.X.μ) :
    Measurable (fun b => (eLpNorm f 2 (X.law b)).toReal) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.stronglyMeasurable f).aestronglyMeasurable]
  have hg := (Lp.stronglyMeasurable f).eNorm.pow_const (2 : ℝ≥0∞).toReal
  exact (((Measure.measurable_lintegral hg).comp X.measurable_law).pow_const _).ennreal_toReal

/-- The square of the conditional norm integrates to the global squared norm. -/
theorem eLpNorm_fibreNorm (f : Lp E 2 X.X.μ) :
    eLpNorm (fun b => (eLpNorm f 2 (X.law b)).toReal) 2 B.μ = eLpNorm f 2 X.X.μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (X.measurable_fibreNorm f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ← X.lintegral_law ((Lp.stronglyMeasurable f).eNorm.pow_const _)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [X.ae_memLp_law f] with b hb
  rw [Real.eNorm_toReal hb.eLpNorm_ne_top,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hb.aestronglyMeasurable,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos two_ne_zero ENNReal.ofNat_ne_top)]

theorem memLp_fibreNorm (f : Lp E 2 X.X.μ) :
    MemLp (fun b => (eLpNorm f 2 (X.law b)).toReal) 2 B.μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, X.eLpNorm_fibreNorm]
  exact Lp.eLpNorm_lt_top f

/-- The conditional norm as an element of real L² on the base. -/
def realSize (f : Lp E 2 X.X.μ) : Lp ℝ 2 B.μ :=
  (X.memLp_fibreNorm f).toLp _

theorem realSize_ae (f : Lp E 2 X.X.μ) :
    X.realSize f =ᵐ[B.μ] fun b => (eLpNorm f 2 (X.law b)).toReal :=
  (X.memLp_fibreNorm f).coeFn_toLp

theorem norm_realSize (f : Lp E 2 X.X.μ) : ‖X.realSize f‖ = ‖f‖ := by
  rw [realSize, Lp.norm_toLp, X.eLpNorm_fibreNorm, Lp.norm_def]

theorem realSize_eq_norm_fibrePart (f : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, X.realSize f b = ‖X.fibrePart b f‖ := by
  filter_upwards [X.realSize_ae f, X.fibrePart_ae f] with b hb hf
  rw [hb, Lp.norm_def, eLpNorm_congr_ae hf]

theorem fibrePart_sub (f g : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, X.fibrePart b (f - g) = X.fibrePart b f - X.fibrePart b g := by
  filter_upwards [X.fibrePart_add (f - g) g] with b hb
  rw [sub_add_cancel] at hb
  exact eq_sub_iff_add_eq.mpr hb.symm

/-- Apply the reverse triangle inequality on each fibre before taking the base norm. -/
theorem dist_realSize (f g : Lp E 2 X.X.μ) :
    dist (X.realSize f) (X.realSize g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← X.norm_realSize (f - g)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (X.realSize f) (X.realSize g),
    X.realSize_eq_norm_fibrePart f, X.realSize_eq_norm_fibrePart g,
    X.realSize_eq_norm_fibrePart (f - g), X.fibrePart_sub f g] with b h hf hg hfg hsub
  rw [h, Pi.sub_apply, hf, hg, hfg, hsub, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
  exact abs_norm_sub_norm_le _ _

/-- The global pullback agrees almost everywhere with the pullbacks on fibres. -/
theorem fibrePart_compMeasurePreserving (f : Lp E 2 X.X.μ) :
    ∀ᵐ b ∂B.μ, ∃ h : MeasurePreserving X.X.T (X.law b) (X.law (B.T b)),
      X.fibrePart b (Lp.compMeasurePreserving X.X.T X.X.preserves f) =
        Lp.compMeasurePreserving X.X.T h (X.fibrePart (B.T b) f) := by
  filter_upwards [X.law_preserving, X.fibrePart_ae (Lp.compMeasurePreserving X.X.T X.X.preserves f),
    X.ae_law (Lp.coeFn_compMeasurePreserving f X.X.preserves),
    B.preserves.quasiMeasurePreserving.ae (X.fibrePart_ae f)] with b hb hg hT hf
  refine ⟨hb, Lp.ext ?_⟩
  exact (hg.trans hT).trans ((Lp.coeFn_compMeasurePreserving _ hb).trans
    (hb.quasiMeasurePreserving.ae_eq_comp hf)).symm

theorem equiv_realSize (f : Lp E 2 X.X.μ) :
    X.realSize (Lp.compMeasurePreserving X.X.T X.X.preserves f) =
      Lp.compMeasurePreserving B.T B.preserves (X.realSize f) := by
  apply Lp.ext
  filter_upwards [X.fibrePart_compMeasurePreserving f,
    X.realSize_eq_norm_fibrePart (Lp.compMeasurePreserving X.X.T X.X.preserves f),
    Lp.coeFn_compMeasurePreserving (X.realSize f) B.preserves,
    B.preserves.quasiMeasurePreserving.ae (X.realSize_eq_norm_fibrePart f)]
    with b hb hg hT hf
  obtain ⟨h, he⟩ := hb
  rw [hg, he, Lp.norm_compMeasurePreserving, hT, Function.comp_apply, hf]

end Sections

/-- Use the real conditional norm in the complex Hilbert space of the base. -/
def view : View B X.X where
  ν := X.law
  size f := Complex.ofRealCLM.compLp (X.realSize f)
  norm_size f := by
    rw [ContinuousLinearMap.norm_compLp_of_isometry (L := Complex.ofRealCLM)
      Complex.isometry_ofReal, X.norm_realSize]
  dist_size f g := by
    have hi : Isometry (Complex.ofRealCLM.compLpL 2 B.μ) :=
      ContinuousLinearMap.isometry_compLpL Complex.isometry_ofReal
    exact (hi.dist_eq (X.realSize f) (X.realSize g)).le.trans (X.dist_realSize f g)
  equiv_size f := by
    change Complex.ofRealCLM.compLp
        (X.realSize (Lp.compMeasurePreserving X.X.T X.X.preserves f)) =
      Lp.compMeasurePreserving B.T B.preserves (Complex.ofRealCLM.compLp (X.realSize f))
    rw [X.equiv_realSize]
    apply Lp.ext
    exact ((Complex.ofRealCLM.coeFn_compLp' _).trans
      ((Lp.coeFn_compMeasurePreserving _ B.preserves).fun_comp Complex.ofRealCLM)).trans
        ((Lp.coeFn_compMeasurePreserving _ B.preserves).trans
          (B.preserves.quasiMeasurePreserving.ae_eq_comp
            (Complex.ofRealCLM.coeFn_compLp' _))).symm
  part b f := X.fibrePart b f
  represent f := X.fibrePart_ae f
  part_size f := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (X.realSize f),
      X.realSize_eq_norm_fibrePart f] with b hb hf
    rw [hb, Complex.ofRealCLM_apply, Complex.norm_real, hf, Real.norm_of_nonneg (norm_nonneg _)]
  part_add f g := X.fibrePart_add f g
  part_smul z f := X.fibrePart_smul z f

@[simp] theorem view_ν : X.view.ν = X.law := rfl

theorem view_size_ae (f : X.X.H) :
    ∀ᵐ b ∂B.μ, X.view.size f b = (‖X.view.part b f‖ : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (X.realSize f),
    X.realSize_eq_norm_fibrePart f] with b hb hf
  exact hb.trans (congrArg Complex.ofReal hf)

end Extension

/-- Every disintegration in an extension provides a view with exactly its given laws. -/
theorem exists_view (X : Extension B) : ∃ V : View B X.X, V.ν = X.law :=
  ⟨X.view, rfl⟩

end RigidProducts
