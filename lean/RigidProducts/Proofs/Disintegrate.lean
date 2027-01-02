-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RigidProducts.Defs.Registry

@[expose] public section

open MeasureTheory

namespace RigidProducts

/-- Disintegrate the joint law of the factor map and the identity over its first marginal. -/
theorem Factor.exists_disintegration {X B : System} (p : Factor X B) :
    ∃ K : B.Ω → Measure X.Ω, (∀ b, IsProbabilityMeasure (K b)) ∧
      (∀ A, MeasurableSet A → Measurable (fun b => K b A)) ∧
      ∀ A D, MeasurableSet A → MeasurableSet D →
        X.μ (A ∩ p.π ⁻¹' D) = ∫⁻ b in D, K b A ∂B.μ := by
  have : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.μ
  let ρ := X.μ.map (fun x => (p.π x, x))
  have hfst : ρ.fst = B.μ :=
    (Measure.fst_map_prodMk (μ := X.μ) p.law.measurable measurable_id).trans p.law.map_eq
  refine ⟨ρ.condKernel, fun b => inferInstance, fun _ hA => ρ.condKernel.measurable_coe hA, ?_⟩
  intro A D hA hD
  have hrect := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := ρ) hD hA
  rw [hfst] at hrect
  rw [hrect]
  unfold ρ
  have hmap : Measurable (fun x => (p.π x, x)) := p.law.measurable.prodMk measurable_id
  rw [Measure.map_apply hmap (hD.prod hA)]
  exact congrArg X.μ (Set.inter_comm A (p.π ⁻¹' D))

end RigidProducts
