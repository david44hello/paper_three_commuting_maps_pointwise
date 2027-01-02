-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace RigidProducts

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : Coordinate X}

/-- Rescale bounded sections, extend the diagonal identity by density, then polarize. -/
private theorem eq_of_uniform_diagonal (V : View B X.X) (hV : V.ν = X.law)
    (S T : X.X.H →L[ℂ] X.X.H)
    (h : ∀ e, Uniform V e 1 → ⟪e, S e⟫_ℂ = ⟪e, T e⟫_ℂ) : S = T := by
  have hscale (v : X.X.H) (hv : Uniform V v 1) (z : ℂ) :
      ⟪z • v, S (z • v)⟫_ℂ = ⟪z • v, T (z • v)⟫_ℂ := by
    simp only [map_smul, inner_smul_left, inner_smul_right, h v hv]
  have hall (e : X.X.H) : ⟪e, S e⟫_ℂ = ⟪e, T e⟫_ℂ := by
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner (𝕜 := ℂ) S.continuous)
      (continuous_id.inner T.continuous)) (GeneralRows.dense_bounded V hV e)
    intro u hu
    obtain ⟨c, hc⟩ := hu
    let r := max c 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hunit : Uniform V ((r : ℂ)⁻¹ • u) 1 := by
      filter_upwards [V.part_smul (r : ℂ)⁻¹ u, hc] with b hsm hb
      rw [hsm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hr, mul_one]
      exact hb.trans (le_max_left _ _)
    change ⟪u, S u⟫_ℂ = ⟪u, T u⟫_ℂ
    rw [← smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') u]
    exact hscale _ hunit _
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map S.toLinearMap T.toLinearMap).mp
  intro e
  change ⟪S e, e⟫_ℂ = ⟪T e, e⟫_ℂ
  simpa only [inner_conj_symm] using congrArg conj (hall e)

/-- Rank-one tests identify the cross kernel operator with the product of flattenings. -/
theorem Lift.cross_test (L : Lift p C) (f g : p.total.X.H) (k : C.K)
    (hk : BoundedField C.D.hs k)
    (h : ∀ P, BoundedField C.D.hs P → ⟪P, k⟫_ℂ = ⟪L.act P g, f⟫_ℂ)
    (ht : ∀ (e : X.X.H), Uniform C.D.sec e 1 → ∀ P : C.K, BoundedField C.D.hs P →
      (∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) =
        ⟪C.D.sec.part b e, C.D.sec.part b u⟫_ℂ • C.D.sec.part b e) →
      ⟪L.act P g, f⟫_ℂ = ⟪(Flattening.operator p.left p.right f).adjoint e,
        (Flattening.operator p.left p.right g).adjoint e⟫_ℂ) :
    C.D.op k = (Flattening.operator p.left p.right f).comp
      (Flattening.operator p.left p.right g).adjoint := by
  refine eq_of_uniform_diagonal C.D.sec C.D.sec_law _ _ ?_
  intro e he
  obtain ⟨P, hP, hact, htest⟩ := GeneralSpectral.rankOne_kernel C e he
  rw [← htest k hk, h P hP, ht e he P hP hact, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply]

end RigidProducts
