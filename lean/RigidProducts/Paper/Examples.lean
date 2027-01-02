-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Skew
public import RigidProducts.Proofs.Joining

@[expose] public section
open MeasureTheory Filter Function
open scoped Topology ENNReal

namespace RigidProducts.Skew

/-- Section 5. Each skew transformation is Bernoulli as a probability system.
For a drift difference of an irrational number of turns on ℝ/ℤ, their relatively
independent product over the common path coordinate is ergodic and has a
nonconstant returning eigenfunction. -/
theorem counterexample {a : ℝ} (ha : Irrational a) :
    (∀ c, ∃ e : Extension ≃ᵐ Base, MeasurePreserving e extensionLaw baseLaw ∧
      Semiconj e (skew c) shift) ∧
    (∀ f g : Extension → ℝ≥0∞, Measurable f → Measurable g →
      (∫⁻ x, f x.1 * g (second x) ∂relativeLaw) =
        ∫⁻ b, (∫⁻ u, f (b, u) ∂haar) * (∫⁻ v, g (b, v) ∂haar) ∂baseLaw) ∧
    (∃ e : Relative ≃ᵐ Extension, MeasurePreserving e relativeLaw extensionLaw ∧
      Semiconj e (relative a) (shiftRotation a)) ∧
    Ergodic (relative a) relativeLaw ∧
    ∃ (T : Module.End ℂ (Lp ℂ 2 relativeLaw)) (v : Lp ℂ 2 relativeLaw),
      (∀ w, T w =ᵐ[relativeLaw] w ∘ relative a) ∧
      T.HasEigenvector (character a) v ∧
      (∀ z : ℂ, ¬ (⇑v =ᵐ[relativeLaw] fun _ => z)) ∧
      ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto (fun k => (T ^ r k) v) atTop (𝓝 v) := by
  obtain ⟨_, he, hconj, herg, hev, hnc, hr⟩ := first_example ha
  exact ⟨skew_bernoulli, fun _ _ hf hg => relative_integral hf hg, ⟨productEquiv, he, hconj⟩,
    herg, koopman a, eigenvector,
    fun w => Lp.coeFn_compMeasurePreserving w (measurePreserving_relative a), hev, hnc, hr⟩

end RigidProducts.Skew
