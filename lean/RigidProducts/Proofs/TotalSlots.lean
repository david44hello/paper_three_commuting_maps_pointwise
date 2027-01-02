-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X} {a : Axis C V}

/-- If the diagonal vanishes at x, positivity on T x - t x for all real t
forces T x to vanish as well. -/
private theorem apply_eq_zero_of_diagonal {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : PositiveCompact T) {x : H}
    (hx : RCLike.re ⟪x, T x⟫_ℂ = 0) : T x = 0 := by
  by_contra hn
  have hpos (t : ℝ) : 0 ≤ RCLike.re ⟪T x, T (T x)⟫_ℂ - 2 * t * ‖T x‖ ^ 2 := by
    have hp : 0 ≤ RCLike.re ⟪T x - (RCLike.ofReal t : ℂ) • x, T (T x - (RCLike.ofReal t : ℂ) • x)⟫_ℂ :=
      hT.positive _
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_real_left,
      inner_smul_real_right, ← hT.symmetric.apply_clm x (T x), RCLike.smul_re,
      inner_self_eq_norm_sq, hx, mul_zero, sub_zero] at hp
    linarith only [hp]
  let t := (RCLike.re ⟪T x, T (T x)⟫_ℂ + 1) / (2 * ‖T x‖ ^ 2)
  have ht : t * (2 * ‖T x‖ ^ 2) = RCLike.re ⟪T x, T (T x)⟫_ℂ + 1 :=
    div_mul_cancel₀ _ (by have := norm_pos_iff.mpr hn; positivity)
  linarith only [hpos t, ht]

/-- A positive field is zero as a global operator if all its integrated
diagonal entries in a measurable frame vanish. -/
theorem zero_of_slot_tests (E : MeasurableFrame C.D.sec) (k : C.K) (hk : PositiveField C k)
    (h : ∀ i, (∫ b, Schmidt.entry C k b (E.vec b i) ∂B.μ) = 0) : C.D.op k = 0 := by
  have act := C.ops.singular.realise.choose_spec.2.2 k hk.1
  have diag (i : Slot) : ∀ᵐ b ∂B.μ, RCLike.re (Schmidt.entry C k b (E.vec b i)) = 0 := by
    obtain ⟨u, hu⟩ := E.measurable i
    have hi : Integrable (fun b => Schmidt.entry C k b (E.vec b i)) B.μ := by
      refine (inner_integral C u (C.D.op k u)).1.congr ?_
      filter_upwards [hu, act u] with b he ha
      rw [ha, he]
      rfl
    have hp : 0 ≤ᵐ[B.μ] fun b => RCLike.re (Schmidt.entry C k b (E.vec b i)) := by
      filter_upwards [hk.2] with b hb
      exact hb.positive _
    apply (integral_eq_zero_iff_of_nonneg_ae hp hi.re).mp
    rw [integral_re hi, h i, map_zero]
  have fields : ∀ᵐ b ∂B.μ, field C k b = 0 := by
    filter_upwards [hk.2, E.total, ae_all_iff.mpr diag] with b hp hd hz
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨i, rfl⟩
    exact apply_eq_zero_of_diagonal hp (hz i)
  apply ContinuousLinearMap.ext
  intro u
  change C.D.op k u = 0
  rw [← inner_self_eq_zero (𝕜 := ℂ), (inner_integral C _ _).2]
  apply integral_eq_zero_of_ae
  filter_upwards [act u, fields] with b ha hz
  exact (inner_self_eq_zero (𝕜 := ℂ)).mpr (ha.trans (DFunLike.congr_fun hz _))

/-- Vanishing of a bounded operator composed with its adjoint detects zero. -/
theorem zero_of_comp_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : H →L[ℂ] X.X.H) (h : F.comp F.adjoint = 0) : F = 0 := by
  apply ContinuousLinearMap.adjoint.injective
  rw [map_zero, ← ContinuousLinearMap.adjoint_comp_self_eq_zero_iff,
    ContinuousLinearMap.adjoint_adjoint]
  exact h

end RigidProducts.GeneralSpectral
