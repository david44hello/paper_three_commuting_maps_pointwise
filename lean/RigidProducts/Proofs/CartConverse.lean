-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.ActualErgodic
public import RigidProducts.Proofs.Cartesian

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {X : System}

/-- Ergodicity of the Cartesian square forces every eigenfunction to be constant. -/
theorem weak_of_cartesian (h : Ergodic X.cartesian.T X.cartesian.μ) : Weak X := by
  rintro f ⟨z, hz⟩
  by_cases hf : f = 0
  · exact hf.symm ▸ X.consts.zero_mem
  have hz0 : z ≠ 0 := by
    intro he
    apply hf
    apply X.U.injective
    rw [hz, he, zero_smul, map_zero]
  have heig : ∀ᵐ x ∂X.μ, f (X.T x) = z * f x := by
    have hu : X.U f =ᵐ[X.μ] f ∘ X.T := Lp.coeFn_compMeasurePreserving f X.preserves
    rw [hz] at hu
    exact hu.symm.trans (Lp.coeFn_smul z f)
  -- The ratio is invariant even on the zero set of the denominator.
  let g : X.Ω × X.Ω → ℂ := fun p => f p.2 / f p.1
  have hg : Measurable g :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).div
      ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)
  have hinv : g ∘ X.cartesian.T =ᵐ[X.μ.prod X.μ] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae heig,
      Measure.quasiMeasurePreserving_snd.ae heig] with p hx hy
    change f (X.T p.2) / f (X.T p.1) = f p.2 / f p.1
    rw [hy, hx, mul_div_mul_left _ _ hz0]
  obtain ⟨c, hc⟩ := h.ae_eq_const_of_ae_eq_comp_ae hg.aestronglyMeasurable hinv
  -- Choose a Fubini slice on which division can be undone.
  have hs : ∃ x, f x ≠ 0 ∧ ∀ᵐ y ∂X.μ, f y / f x = c := by
    by_contra hn
    apply hf
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 X.μ).symm
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := X.μ) (ν := X.μ) hc] with x hx
    exact Classical.byContradiction fun hx0 => hn ⟨x, hx0, hx⟩
  obtain ⟨x, hx, hxy⟩ := hs
  refine ⟨c * f x, Lp.ext ((Lp.coeFn_const 2 X.μ (c * f x)).trans ?_)⟩
  filter_upwards [hxy] with y hy
  exact ((div_eq_iff hx).mp hy).symm

end RigidProducts
