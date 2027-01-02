-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.BaseModule
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts

variable {B : System} {ι : Type}

/-- On finite cylinders the conditional product law is a finite product of
measurable functions of the base point. -/
private theorem measurable_product_law (X : ι → Extension B) :
    Measurable (fun b => Measure.infinitePi (fun i => (X i).law b)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro _ ⟨s, D, hD, rfl⟩
  have hm (i : ι) : MeasurableSet (D i) := hD i (Set.mem_univ _)
  simp_rw [Measure.infinitePi_pi _ (fun i _ => hm i)]
  exact s.measurable_prod fun i _ => (X i).measurable _ (hm i)

/-- A nonempty finite or countable family has a relatively independent product
on the tuple space, with coordinatewise dynamics and the base read from any coordinate. -/
theorem Product.exists_product [Countable ι] [Nonempty ι] (X : ι → Extension B) :
    Nonempty (Product X) := by
  let law (b : B.Ω) := Measure.infinitePi (fun i => (X i).law b)
  have hm : Measurable law := measurable_product_law X
  let T := MeasurableEquiv.piCongrRight fun i => (X i).X.T
  have hT : MeasurePreserving T (B.μ.bind law) (B.μ.bind law) := by
    refine ⟨T.measurable, ?_⟩
    rw [Measure.map_bind hm.aemeasurable T.measurable.aemeasurable]
    calc
      _ = B.μ.bind (fun b => law (B.T b)) := by
        apply Measure.bind_congr_right
        filter_upwards [ae_all_iff.mpr fun i => (X i).law_preserving] with b hb
        exact (Measure.infinitePi_map_pi (fun i => (X i).law b)
          (f := fun i => (X i).X.T) (fun i => (hb i).measurable)).trans
          (congrArg Measure.infinitePi (funext fun i => (hb i).map_eq))
      _ = (B.μ.map B.T).bind law :=
        (Measure.bind_map B.T.measurable.aemeasurable hm.aemeasurable).symm
      _ = B.μ.bind law := by rw [B.preserves.map_eq]
  let Z : System := {
    Ω := ∀ i, (X i).X.Ω
    μ := B.μ.bind law
    prob := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
      simp [law]⟩
    T := T
    preserves := hT }
  have heval (i : ι) : MeasurePreserving (Function.eval i) (B.μ.bind law) (X i).X.μ := by
    refine ⟨measurable_pi_apply i, ?_⟩
    rw [Measure.map_bind hm.aemeasurable (measurable_pi_apply i).aemeasurable, ← (X i).bind_law]
    exact Measure.bind_congr_right (Eventually.of_forall fun b =>
      (measurePreserving_eval_infinitePi (fun j => (X j).law b) i).map_eq)
  let coord (i : ι) : Factor Z (X i).X := ⟨Function.eval i, heval i, .rfl⟩
  let i₀ : ι := Classical.arbitrary ι
  let base : Factor Z B := {
    π := (X i₀).base.π ∘ (coord i₀).π
    law := (X i₀).base.law.comp (heval i₀)
    intertwines := (heval i₀).quasiMeasurePreserving.ae_eq_comp (X i₀).base.intertwines }
  have hfibre (i : ι) : ∀ᵐ b ∂B.μ, ∀ᵐ z ∂law b, (X i).base.π (z i) = b := by
    filter_upwards [(X i).ae_base_fibre] with b hb
    exact (measurePreserving_eval_infinitePi (fun j => (X j).law b) i).quasiMeasurePreserving.ae hb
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
      filter_upwards [hfibre i₀] with b hb
      change ∀ᵐ z ∂law b, base.π z = b at hb
      by_cases hd : b ∈ D
      · rw [Set.indicator_of_mem hd]
        apply measure_congr
        filter_upwards [hb] with z hz
        simp [hz, hd]
      · rw [Set.indicator_of_notMem hd, ← measure_empty (μ := law b)]
        apply measure_congr
        filter_upwards [hb] with z hz
        simp [hz, hd] }
  refine ⟨⟨total, coord, ?_, ?_, ?_⟩⟩
  · intro i
    change ∀ᵐ z ∂B.μ.bind law, (X i).base.π (z i) = base.π z
    apply Measure.ae_comp_of_ae_ae (κ := ⟨law, hm⟩)
      (measurableSet_eq_fun ((X i).base.law.measurable.comp (measurable_pi_apply i))
        base.law.measurable)
    filter_upwards [hfibre i, hfibre i₀] with b hi h₀
    filter_upwards [hi, h₀] with z h h'
    exact h.trans h'.symm
  · exact Eventually.of_forall fun _ => Measure.map_id
  · exact ⟨id, measurable_id, Eventually.of_forall fun _ => rfl⟩

end RigidProducts
