-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

/-- The ranges at a basis of the parameter space generate all the ranges. -/
theorem fits_ranges {B X : System} (V : View B X) {J : Type}
    [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J]
    (A : J →ₗ[ℂ] (X.H →L[ℂ] X.H)) (d : ℕ)
    (h : ∀ k, V.Fits (LinearMap.range (A k).toLinearMap) d)
    (hsum : ∀ {m : ℕ} (S : Fin m → Submodule ℂ X.H),
      (∀ i, V.Fits (S i) d) → V.Fits (⨆ i, S i) (m * d)) :
    V.Fits (⨆ k : J, LinearMap.range (A k).toLinearMap) (Module.finrank ℂ J * d) := by
  let b := Module.finBasis ℂ J
  let S := fun i => LinearMap.range (A (b i)).toLinearMap
  have heq : (⨆ k : J, LinearMap.range (A k).toLinearMap) = ⨆ i, S i := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      rintro _ ⟨f, rfl⟩
      change A k f ∈ ⨆ i, S i
      have hk : k ∈ Submodule.span ℂ (Set.range b) := by
        rw [b.span_eq]
        exact Submodule.mem_top
      induction hk using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact (le_iSup S i) (show A (b i) f ∈ S i from ⟨f, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul z x _ hx =>
        rw [map_smul]
        exact Submodule.smul_mem _ z hx
    · exact iSup_le fun i => le_iSup (fun k => LinearMap.range (A k).toLinearMap) (b i)
  rw [heq]
  exact hsum S fun i => h (b i)

/-- Perturbing a right identity for K by less than one preserves the range. -/
theorem range_mul_of_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K P Q : E →L[ℂ] E) (h : K * Q = K) (hc : ‖Q - P‖ < 1) :
    LinearMap.range (K * P).toLinearMap = LinearMap.range K.toLinearMap := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hc
  have heq : K * u.val = K * P := by
    rw [hu, mul_sub, mul_one, mul_sub, h, sub_sub_cancel]
  rw [← heq]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨u.val x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨u.inv x, ?_⟩
    change ((K * u.val) * u.inv) x = K x
    rw [mul_assoc, u.val_inv, mul_one]

end RigidProducts
