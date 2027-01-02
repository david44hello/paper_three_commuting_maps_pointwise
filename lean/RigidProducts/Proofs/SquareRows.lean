-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.BaseModule
public import RigidProducts.Proofs.SectionViews

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts.Pair

variable {B : System} {X : Extension B} (s : Pair X X)

/-- Sample the right coordinate in the fibre of x and reconstruct the square point. -/
def rowLaw (x : X.X.Ω) : Measure s.total.X.Ω :=
  (X.law (X.base.π x)).map (fun y => s.generates.choose (x, y))

instance rowLaw_prob (x : X.X.Ω) : IsProbabilityMeasure (s.rowLaw x) := by
  unfold rowLaw
  infer_instance

private def rightKernel (X : Extension B) : Kernel X.X.Ω X.X.Ω :=
  ⟨X.law ∘ X.base.π, X.measurable_law.comp X.base.law.measurable⟩

private instance (X : Extension B) : IsMarkovKernel (rightKernel X) :=
  ⟨fun x => X.prob (X.base.π x)⟩

private theorem measurable_reconstruct (x : X.X.Ω) :
    Measurable (fun y => s.generates.choose (x, y)) :=
  s.generates.choose_spec.1.comp measurable_prodMk_left

theorem measurable_rowLaw : Measurable s.rowLaw := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [rowLaw, Measure.map_apply (s.measurable_reconstruct _) hA]
  exact Kernel.measurable_kernel_prodMk_left (κ := rightKernel X) (s.generates.choose_spec.1 hA)

/-- The joint law can first sample x globally, then sample y over the base of x. -/
private theorem map_squareCoords :
    s.total.X.μ.map (fun z => (s.left.π z, s.right.π z)) = X.X.μ ⊗ₘ rightKernel X := by
  have hp := s.left.law.measurable.prodMk s.right.law.measurable
  ext A hA
  rw [Measure.map_apply hp hA, ← s.total.bind_law,
    Measure.bind_apply (hp hA) s.total.measurable_law.aemeasurable,
    Measure.compProd_apply hA,
    ← X.lintegral_law (Kernel.measurable_kernel_prodMk_left (κ := rightKernel X) hA)]
  apply lintegral_congr_ae
  filter_upwards [s.joint, X.ae_base_fibre] with b hj hb
  rw [← Measure.map_apply hp hA, hj, Measure.prod_apply hA]
  apply lintegral_congr_ae
  filter_upwards [hb] with x hx
  change X.law b (Prod.mk x ⁻¹' A) = X.law (X.base.π x) (Prod.mk x ⁻¹' A)
  rw [hx]

/-- Disintegration of an arbitrary realization of the square over its left coordinate. -/
theorem rowLaw_disintegration (A : Set s.total.X.Ω) (D : Set X.X.Ω)
    (hA : MeasurableSet A) (hD : MeasurableSet D) :
    s.total.X.μ (A ∩ s.left.π ⁻¹' D) = ∫⁻ x in D, s.rowLaw x A ∂X.X.μ := by
  let p := fun z => (s.left.π z, s.right.π z)
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  let r := s.generates.choose
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hS : MeasurableSet (r ⁻¹' A ∩ Prod.fst ⁻¹' D) := (hr hA).inter (measurable_fst hD)
  calc
    _ = (s.total.X.μ.map p) (r ⁻¹' A ∩ Prod.fst ⁻¹' D) := by
      rw [Measure.map_apply hp hS]
      apply measure_congr
      filter_upwards [hrec] with z hz
      change (z ∈ A ∧ s.left.π z ∈ D) ↔ (r (s.left.π z, s.right.π z) ∈ A ∧ s.left.π z ∈ D)
      rw [show r (s.left.π z, s.right.π z) = z from hz]
    _ = _ := by
      rw [s.map_squareCoords, Measure.compProd_apply hS, ← lintegral_indicator hD]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx, rowLaw, Measure.map_apply (s.measurable_reconstruct x) hA]
        change X.law (X.base.π x) _ = _
        congr 1
        ext y
        exact and_iff_left hx
      · rw [Set.indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' (r ⁻¹' A ∩ Prod.fst ⁻¹' D) = ∅ := by
          ext y
          simp [hx]
        rw [he, measure_empty]

/-- Almost every row has the prescribed right marginal. -/
theorem rowLaw_right_map :
    ∀ᵐ x ∂X.X.μ, (s.rowLaw x).map s.right.π = X.law (X.base.π x) := by
  let p := fun z => (s.left.π z, s.right.π z)
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  let r := s.generates.choose
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hrev : ∀ᵐ w ∂s.total.X.μ.map p, p (r w) = w := by
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hp.comp hr) measurable_id)).mpr
    filter_upwards [hrec] with z hz
    exact congrArg p hz
  rw [s.map_squareCoords] at hrev
  filter_upwards [Measure.ae_ae_of_ae_compProd hrev] with x hx
  have he : s.right.π ∘ (fun y => r (x, y)) =ᵐ[X.law (X.base.π x)] id := by
    filter_upwards [hx] with y hy
    exact congrArg Prod.snd hy
  rw [rowLaw, Measure.map_map s.right.law.measurable (s.measurable_reconstruct x),
    Measure.map_congr he, Measure.map_id]

/-- The square as an extension of its left coordinate. -/
def rowExt : Extension X.X where
  X := s.total.X
  base := s.left
  law := s.rowLaw
  measurable _ hA := (Measure.measurable_coe hA).comp s.measurable_rowLaw
  disintegration := s.rowLaw_disintegration

end RigidProducts.Pair
