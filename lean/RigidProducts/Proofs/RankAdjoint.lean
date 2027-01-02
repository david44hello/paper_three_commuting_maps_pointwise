-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate
namespace RigidProducts

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : Coordinate X}

namespace Lift

/-- The conditional inner product, using global representatives. -/
private def coeff (X : Extension B) (e h : X.X.H) (b : B.Ω) : ℂ :=
  ∫ x, ⟪e x, h x⟫_ℂ ∂X.law b

private theorem coeff_measurable (X : Extension B) (e h : X.X.H) :
    StronglyMeasurable (coeff X e h) := by
  let κ : Kernel B.Ω X.X.Ω := ⟨X.law, X.measurable_law⟩
  exact ((Lp.stronglyMeasurable e).inner (𝕜 := ℂ) (Lp.stronglyMeasurable h)).integral_kernel
    (κ := κ)

private theorem coeff_part (C : Coordinate X) (e h : X.X.H) :
    ∀ᵐ b ∂B.μ, coeff X e h b = ⟪C.D.sec.part b e, C.D.sec.part b h⟫_ℂ := by
  filter_upwards [C.D.sec.represent e, C.D.sec.represent h] with b he hh
  rw [coeff, L2.inner_def, ← C.D.sec_law]
  apply integral_congr_ae
  filter_upwards [he, hh] with x hx hy
  rw [hx, hy]

private theorem inner_eq_integral_coeff (X : Extension B) (e h : X.X.H) :
    ⟪e, h⟫_ℂ = ∫ b, coeff X e h b ∂B.μ := by
  let κ : Kernel B.Ω X.X.Ω := ⟨X.law, X.measurable_law⟩
  have hx : (κ ∘ₖ Kernel.const Unit B.μ) () = X.X.μ := X.bind_law
  have hi : Integrable (fun x => ⟪e x, h x⟫_ℂ) ((κ ∘ₖ Kernel.const Unit B.μ) ()) := by
    rw [hx]
    exact L2.integrable_inner e h
  have hd := Kernel.integral_comp hi
  rw [hx] at hd
  exact hd

/-- Conditional independence factors the inner product of two pure tensors. -/
private theorem coeff_tensor (p : Pair X Y) (e h : X.X.H) (v u : Y.X.H)
    (w z : p.total.X.H)
    (hw : ∀ᵐ t ∂p.total.X.μ, w t = e (p.left.π t) * v (p.right.π t))
    (hz : ∀ᵐ t ∂p.total.X.μ, z t = h (p.left.π t) * u (p.right.π t)) :
    ∀ᵐ b ∂B.μ, coeff p.total w z b = coeff X e h b * coeff Y v u b := by
  have hm : StronglyMeasurable (fun q : X.X.Ω × Y.X.Ω =>
      ⟪e q.1, h q.1⟫_ℂ * ⟪v q.2, u q.2⟫_ℂ) :=
    (((Lp.stronglyMeasurable e).inner (𝕜 := ℂ) (Lp.stronglyMeasurable h)).comp_measurable
      measurable_fst).mul
      (((Lp.stronglyMeasurable v).inner (𝕜 := ℂ) (Lp.stronglyMeasurable u)).comp_measurable
        measurable_snd)
  filter_upwards [p.joint, p.total.ae_law hw, p.total.ae_law hz] with b hj hw' hz'
  unfold coeff
  rw [← integral_prod_mul, ← hj, integral_map_of_stronglyMeasurable
    (p.left.law.measurable.prodMk p.right.law.measurable) hm]
  apply integral_congr_ae
  filter_upwards [hw', hz'] with t ht ht'
  simp only [ht, ht', RCLike.inner_apply', map_mul]
  ring

/-- On a tensor with bounded left section, the adjoint multiplies the right
section by the conditional inner product on the left. -/
private theorem adjoint_tensor (e : X.X.H) (he : Uniform C.D.sec e 1)
    (T : Y.X.H →L[ℂ] p.total.X.H)
    (hT : ∀ v : Y.X.H, ∀ᵐ z ∂p.total.X.μ, T v z = e (p.left.π z) * v (p.right.π z))
    (h : X.X.H) (hh : BoundedField C.D.sec h) (u : Y.X.H) (z : p.total.X.H)
    (hz : ∀ᵐ t ∂p.total.X.μ, z t = h (p.left.π t) * u (p.right.π t)) :
    ∀ᵐ y ∂Y.X.μ, T.adjoint z y = coeff X e h (Y.base.π y) * u y := by
  obtain ⟨M, hM⟩ := hh
  have hbound : ∀ᵐ b ∂B.μ, ‖coeff X e h b‖ ≤ M := by
    filter_upwards [coeff_part C e h, he, hM] with b hc hb hm
    rw [hc]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hm)
  let g (y : Y.X.Ω) := coeff X e h (Y.base.π y) * u y
  have hg : MemLp g 2 Y.X.μ := by
    refine (Lp.memLp u).of_le_mul (c := M)
      (((coeff_measurable X e h).comp_measurable Y.base.law.measurable).mul
        (Lp.stronglyMeasurable u)).aestronglyMeasurable ?_
    filter_upwards [Y.base.law.quasiMeasurePreserving.ae hbound] with y hy
    unfold g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hadj : T.adjoint z = hg.toLp g := by
    apply ext_inner_left ℂ
    intro v
    rw [T.adjoint_inner_right, inner_eq_integral_coeff p.total, inner_eq_integral_coeff Y]
    apply integral_congr_ae
    filter_upwards [coeff_tensor p e h v u (T v) z (hT v) hz,
      Y.ae_law hg.coeFn_toLp, Y.ae_base_fibre] with b ht hg' hb
    rw [ht]
    unfold coeff
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hg', hb] with y hy hbase
    rw [hy]
    simp only [g, hbase, coeff, RCLike.inner_apply']
    exact mul_left_comm _ _ _
  rw [hadj]
  exact hg.coeFn_toLp

/-- Read the fibrewise formula for the left operator on the total space of X. -/
private theorem op_rank_ae (C : Coordinate X) (e h : X.X.H) (P : C.K)
    (hr : ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P h) =
      ⟪C.D.sec.part b e, C.D.sec.part b h⟫_ℂ • C.D.sec.part b e) :
    ∀ᵐ x ∂X.X.μ, C.D.op P h x = coeff X e h (X.base.π x) * e x := by
  have hm : MeasurableSet {x | ¬ C.D.op P h x = coeff X e h (X.base.π x) * e x} :=
    (measurableSet_eq_fun (Lp.stronglyMeasurable (C.D.op P h)).measurable
      (((coeff_measurable X e h).measurable.comp X.base.law.measurable).mul
        (Lp.stronglyMeasurable e).measurable)).compl
  rw [ae_iff]
  rw (occs := .pos [1]) [← X.bind_law]
  rw [Measure.bind_apply hm X.measurable_law.aemeasurable]
  apply (lintegral_eq_zero_iff (X.measurable _ hm)).mpr
  have hb := X.ae_base_fibre
  rw [← C.D.sec_law] at hb ⊢
  filter_upwards [hb, hr, coeff_part C e h, C.D.sec.represent (C.D.op P h),
    C.D.sec.represent e] with b hb' hr' hc hop he
  rw [← hc] at hr'
  rw [hr'] at hop
  apply ae_iff.mp
  filter_upwards [hb', hop, he, Lp.coeFn_smul (coeff X e h b) (C.D.sec.part b e)]
    with x hx ho he' hs
  rw [← ho, hs, Pi.smul_apply, smul_eq_mul, he', hx]

end Lift

/-- The lift of a conditional rank-one operator is the product of the tensor
map with its adjoint. -/
theorem Lift.rank_projection (L : Lift p C) (e : X.X.H) (he : Uniform C.D.sec e 1)
    (P : C.K) (hp : BoundedField C.D.hs P)
    (hr : ∀ u : X.X.H, ∀ᵐ b ∂B.μ, C.D.sec.part b (C.D.op P u) =
      ⟪C.D.sec.part b e, C.D.sec.part b u⟫_ℂ • C.D.sec.part b e)
    (T : Y.X.H →L[ℂ] p.total.X.H)
    (hT : ∀ v : Y.X.H, ∀ᵐ z ∂p.total.X.μ, T v z = e (p.left.π z) * v (p.right.π z)) :
    L.act P = T.comp T.adjoint := by
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro z ⟨h, hh, u, hz⟩
  rw [ContinuousLinearMap.comp_apply]
  apply Lp.ext
  filter_upwards [L.pure P hp h hh u z hz, hT (T.adjoint z),
    p.left.law.quasiMeasurePreserving.ae (Lift.op_rank_ae C e h P (hr h)),
    p.right.law.quasiMeasurePreserving.ae
      (Lift.adjoint_tensor (C := C) (p := p) e he T hT h hh u z hz),
    p.left_base.trans p.right_base.symm] with t hL ht hl hr' hb
  change X.base.π (p.left.π t) = Y.base.π (p.right.π t) at hb
  rw [hL, ht, hl, hr', hb]
  ring

end RigidProducts
