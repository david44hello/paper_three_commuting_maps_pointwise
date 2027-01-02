-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Transport

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- A constant kernel acts by pulling back the conditional integral of the scaled input. -/
theorem KernelFormula.scalar (F : KernelFormula D) :
    ∀ k, k ∈ s.total.X.consts →
      Image (D.op k) ≤ LinearMap.range X.base.pull.toLinearMap := by
  intro k hk
  have hb := D.const_bounded k hk
  obtain ⟨c, hc⟩ := hk
  have hkc : ∀ᵐ y ∂s.total.X.μ, k y = c := by
    change Lp.const 2 s.total.X.μ c = k at hc
    rw [← hc]
    exact Lp.coeFn_const 2 s.total.X.μ c
  rintro _ ⟨f, rfl⟩
  let g : B.Ω → ℂ := fun b => ∫ y, c * f y ∂X.law b
  have hcf : StronglyMeasurable (fun y => c * f y) := (Lp.stronglyMeasurable f).const_mul c
  have hg : StronglyMeasurable g := by
    let κ : ProbabilityTheory.Kernel B.Ω X.X.Ω :=
      ⟨X.law, Measure.measurable_of_measurable_coe _ X.measurable⟩
    exact hcf.integral_kernel (κ := κ)
  have hop : D.op k f =ᵐ[X.X.μ] g ∘ X.base.π := by
    filter_upwards [F.op_apply k hb f, F.right_map, F.ae_rows hkc]
      with x hx hmap hrow
    change D.op k f x = ∫ y, c * f y ∂X.law (X.base.π x)
    rw [hx, ← hmap, integral_map_of_stronglyMeasurable s.right.law.measurable hcf]
    exact integral_congr_ae (hrow.mono fun y hy => congrArg (· * f (s.right.π y)) hy)
  -- The operator output supplies square integrability of the base function.
  have h₂ : MemLp g 2 B.μ := by
    rw [← X.base.law.map_eq]
    exact (memLp_map_measure_iff hg.aestronglyMeasurable X.base.law.aemeasurable).mpr
      ((memLp_congr_ae hop).mp (Lp.memLp (D.op k f)))
  refine ⟨h₂.toLp g, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (h₂.toLp g) X.base.law).trans
    ((X.base.law.quasiMeasurePreserving.ae_eq_comp h₂.coeFn_toLp).trans hop.symm)

end RigidProducts
