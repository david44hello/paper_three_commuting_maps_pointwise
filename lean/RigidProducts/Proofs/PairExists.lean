-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Registry
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts

variable {B : System}

private def pairKernel (X : Extension B) : Kernel B.Ω X.X.Ω :=
  ⟨X.law, Measure.measurable_of_measurable_coe _ X.measurable⟩

private instance (X : Extension B) : IsMarkovKernel (pairKernel X) := ⟨X.prob⟩

private theorem pair_bind_law (X : Extension B) : B.μ.bind X.law = X.X.μ := by
  ext A hA
  have hm : Measurable X.law := (pairKernel X).measurable
  rw [Measure.bind_apply hA hm.aemeasurable]
  simpa using (X.disintegration A Set.univ hA MeasurableSet.univ).symm

/-- A measure-preserving map covering an invertible map of the base transports the
conditional laws. Apply this both to the dynamics and to the base projection. -/
private theorem pair_transport (X Y : Extension B) (S : B.Ω ≃ᵐ B.Ω)
    (hS : MeasurePreserving S B.μ B.μ) (f : X.X.Ω → Y.X.Ω)
    (hf : MeasurePreserving f X.X.μ Y.X.μ)
    (hπ : Y.base.π ∘ f =ᵐ[X.X.μ] S ∘ X.base.π) :
    ∀ᵐ b ∂B.μ, MeasurePreserving f (X.law b) (Y.law (S b)) := by
  have h : (pairKernel X).map f =ᵐ[B.μ] (pairKernel Y).comap S S.measurable := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro D A hD hA
    rw [Measure.compProd_apply_prod hD hA, Measure.compProd_apply_prod hD hA]
    simp_rw [Kernel.map_apply' _ hf.measurable _ hA, Kernel.comap_apply]
    change (∫⁻ b in D, X.law b (f ⁻¹' A) ∂B.μ) = ∫⁻ b in D, Y.law (S b) A ∂B.μ
    have hSD := S.measurableSet_image.mpr hD
    rw [hS.setLIntegral_comp_emb S.measurableEmbedding (fun b => Y.law b A) D,
      ← X.disintegration _ _ (hf.measurable hA) hD, ← Y.disintegration _ _ hA hSD,
      ← hf.measure_preimage (hA.inter (Y.base.law.measurable hSD)).nullMeasurableSet]
    apply measure_congr
    filter_upwards [hπ] with x hx
    change Y.base.π (f x) = S (X.base.π x) at hx
    simp only [Set.mem_preimage, Set.mem_inter_iff, hx, S.injective.mem_set_image]
  filter_upwards [h] with b hb
  rw [Kernel.map_apply _ hf.measurable, Kernel.comap_apply] at hb
  exact ⟨hf.measurable, hb⟩

private theorem pair_base_fibre (X : Extension B) :
    ∀ᵐ b ∂B.μ, ∀ᵐ x ∂X.law b, X.base.π x = b := by
  filter_upwards [pair_transport X B.idExtension (MeasurableEquiv.refl B.Ω)
    (MeasurePreserving.id B.μ) X.base.π X.base.law .rfl] with b hb
  apply ae_of_ae_map (μ := X.law b) X.base.law.measurable.aemeasurable (p := fun y => y = b)
  have he : (X.law b).map X.base.π = Measure.dirac b := hb.map_eq
  rw [he]
  simp

/-- The relatively independent product of two extensions over a common base. -/
theorem Extension.exists_pair {B : System} (X Y : Extension B) : Nonempty (Pair X Y) := by
  let law (b : B.Ω) := (X.law b).prod (Y.law b)
  have hm : Measurable law := by
    have he : law = ⇑((pairKernel X).prod (pairKernel Y)) :=
      funext fun b => (Kernel.prod_apply (pairKernel X) (pairKernel Y) b).symm
    rw [he]
    exact Kernel.measurable _
  let T := X.X.T.prodCongr Y.X.T
  have hT : MeasurePreserving T (B.μ.bind law) (B.μ.bind law) := by
    refine ⟨T.measurable, ?_⟩
    rw [Measure.map_bind hm.aemeasurable T.measurable.aemeasurable]
    calc
      _ = B.μ.bind (fun b => law (B.T b)) := by
        apply Measure.bind_congr_right
        filter_upwards [pair_transport X X B.T B.preserves X.X.T X.X.preserves X.base.intertwines,
          pair_transport Y Y B.T B.preserves Y.X.T Y.X.preserves Y.base.intertwines] with b hx hy
        exact (hx.prod hy).map_eq
      _ = (B.μ.map B.T).bind law :=
        (Measure.bind_map B.T.measurable.aemeasurable hm.aemeasurable).symm
      _ = B.μ.bind law := by rw [B.preserves.map_eq]
  let Z : System := {
    Ω := X.X.Ω × Y.X.Ω
    μ := B.μ.bind law
    prob := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
      simp [law]⟩
    T := T
    preserves := hT }
  have hfst : MeasurePreserving Prod.fst (B.μ.bind law) X.X.μ := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_bind hm.aemeasurable measurable_fst.aemeasurable, ← pair_bind_law X]
    exact Measure.bind_congr_right (Eventually.of_forall fun _ => measurePreserving_fst.map_eq)
  have hsnd : MeasurePreserving Prod.snd (B.μ.bind law) Y.X.μ := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_bind hm.aemeasurable measurable_snd.aemeasurable, ← pair_bind_law Y]
    exact Measure.bind_congr_right (Eventually.of_forall fun _ => measurePreserving_snd.map_eq)
  let left : Factor Z X.X := ⟨Prod.fst, hfst, .rfl⟩
  let right : Factor Z Y.X := ⟨Prod.snd, hsnd, .rfl⟩
  let base : Factor Z B := {
    π := X.base.π ∘ Prod.fst
    law := X.base.law.comp hfst
    intertwines := hfst.quasiMeasurePreserving.ae_eq_comp X.base.intertwines }
  have hfibre : ∀ᵐ b ∂B.μ, ∀ᵐ z ∂law b, base.π z = b ∧ Y.base.π z.2 = b := by
    filter_upwards [pair_base_fibre X, pair_base_fibre Y] with b hx hy
    exact (measurePreserving_fst.quasiMeasurePreserving.ae hx).and
      (measurePreserving_snd.quasiMeasurePreserving.ae hy)
  let total : Extension B := {
    X := Z
    base := base
    law := law
    prob := fun b => by dsimp [law]; infer_instance
    measurable := fun _ hA => (Measure.measurable_coe hA).comp hm
    disintegration := by
      intro A D hA hD
      change B.μ.bind law (A ∩ base.π ⁻¹' D) = _
      rw [Measure.bind_apply (hA.inter (base.law.measurable hD)) hm.aemeasurable,
        ← lintegral_indicator hD]
      apply lintegral_congr_ae
      filter_upwards [hfibre] with b hb
      by_cases hd : b ∈ D
      · rw [Set.indicator_of_mem hd]
        apply measure_congr
        filter_upwards [hb] with z hz
        simp [hz.1, hd]
      · rw [Set.indicator_of_notMem hd, ← measure_empty (μ := law b)]
        apply measure_congr
        filter_upwards [hb] with z hz
        simp [hz.1, hd] }
  refine ⟨⟨total, left, right, .rfl, ?_, ?_, ?_⟩⟩
  · change ∀ᵐ z ∂B.μ.bind law, Y.base.π z.2 = X.base.π z.1
    apply Measure.ae_comp_of_ae_ae (κ := ⟨law, hm⟩)
      (measurableSet_eq_fun (Y.base.law.measurable.comp measurable_snd)
        (X.base.law.measurable.comp measurable_fst))
    filter_upwards [hfibre] with b hb
    exact hb.mono fun _ hz => hz.2.trans hz.1.symm
  · exact Eventually.of_forall fun _ => Measure.map_id
  · exact ⟨id, measurable_id, Eventually.of_forall fun _ => rfl⟩

end RigidProducts
