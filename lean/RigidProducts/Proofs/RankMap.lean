-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace RigidProducts

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : Coordinate X}

/-- Integrate the fibrewise comparison before taking the square root. -/
private theorem eLpNorm_le_of_law {f : X.X.Ω → ℂ} {g : Y.X.Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ b ∂B.μ, eLpNorm f 2 (X.law b) ≤ eLpNorm g 2 (Y.law b)) :
    eLpNorm f 2 X.X.μ ≤ eLpNorm g 2 Y.X.μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hg.aestronglyMeasurable,
      ← X.lintegral_law (hf.eNorm.pow_const _), ← Y.lintegral_law (hg.eNorm.pow_const _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [h] with b hb
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable] at hb
  have hpos := ENNReal.toReal_pos (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpos, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hpos]
  exact ENNReal.rpow_le_rpow hb hpos.le

/-- Conditional independence gives the contraction estimate even for unbounded v. -/
private theorem rankMap_bound (p : Pair X Y) {e : X.X.H} (he : Uniform C.D.sec e 1)
    (v : Y.X.H) :
    eLpNorm (fun z => e (p.left.π z) * v (p.right.π z)) 2 p.total.X.μ ≤
      eLpNorm v 2 Y.X.μ := by
  have hm := (Lp.stronglyMeasurable e).measurable
  have hv := (Lp.stronglyMeasurable v).measurable
  have hnorm : ∀ᵐ b ∂B.μ, eLpNorm e 2 (X.law b) ≤ 1 := by
    rw [← C.D.sec_law]
    filter_upwards [he, C.D.sec.represent e] with b hb hr
    rw [← eLpNorm_congr_ae hr, ← Lp.eNorm_def, ← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal hb
  apply eLpNorm_le_of_law (X := p.total) (Y := Y)
    ((hm.comp p.left.law.measurable).fun_mul (hv.comp p.right.law.measurable)) hv
  filter_upwards [hnorm, p.joint, p.indepFun] with b hb hj hi
  have hp : MeasurePreserving (fun z => (p.left.π z, p.right.π z)) (p.total.law b)
      ((X.law b).prod (Y.law b)) :=
    ⟨p.left.law.measurable.prodMk p.right.law.measurable, hj⟩
  have hl : MeasurePreserving p.left.π (p.total.law b) (X.law b) :=
    measurePreserving_fst.comp hp
  have hr : MeasurePreserving p.right.π (p.total.law b) (Y.law b) :=
    measurePreserving_snd.comp hp
  have h := Flattening.independent_product_norm (hm.comp hl.measurable) (hv.comp hr.measurable)
    (hi.comp hm hv)
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hl,
      eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hr] at h
  exact h.trans_le ((mul_le_mul' hb le_rfl).trans_eq (one_mul _))

private theorem rankMap_exists_clm (p : Pair X Y) {e : X.X.H} (he : Uniform C.D.sec e 1) :
    ∃ T : Y.X.H →L[ℂ] p.total.X.H, ∀ v : Y.X.H,
      ∀ᵐ z ∂p.total.X.μ, T v z = e (p.left.π z) * v (p.right.π z) := by
  let m (v : Y.X.H) (z : p.total.X.Ω) := e (p.left.π z) * v (p.right.π z)
  have hm (v : Y.X.H) : MemLp (m v) 2 p.total.X.μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    exact (rankMap_bound p he v).trans_lt (Lp.eLpNorm_lt_top v)
  let t (v : Y.X.H) := (hm v).toLp (m v)
  have ht (v : Y.X.H) : ∀ᵐ z ∂p.total.X.μ, t v z = e (p.left.π z) * v (p.right.π z) :=
    (hm v).coeFn_toLp
  let L : Y.X.H →ₗ[ℂ] p.total.X.H :=
    { toFun := t
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [ht (v + w), Lp.coeFn_add (t v) (t w), ht v, ht w,
          p.right.law.quasiMeasurePreserving.ae (Lp.coeFn_add v w)] with z h hvw hv hw ha
        rw [h, hvw, Pi.add_apply, hv, hw, ha, Pi.add_apply, mul_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [ht (c • v), Lp.coeFn_smul c (t v), ht v,
          p.right.law.quasiMeasurePreserving.ae (Lp.coeFn_smul c v)] with z h hcv hv ha
        rw [RingHom.id_apply, h, hcv, Pi.smul_apply, hv, ha, Pi.smul_apply, mul_smul_comm] }
  have hL (v : Y.X.H) : ‖L v‖ ≤ 1 * ‖v‖ := by
    change ‖(hm v).toLp (m v)‖ ≤ 1 * ‖v‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top v).ne (rankMap_bound p he v)
  exact ⟨L.mkContinuous 1 hL, ht⟩

private theorem rankMap_inner_star (u v : Y.X.H) :
    ⟪star u, star v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with y hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.inner_apply', RCLike.inner_apply']
  change star (star (u y)) * star (v y) = star (v y) * u y
  rw [star_star, mul_comm]

/-- The conjugation converts the bilinear integrand of the flattening into
the sesquilinear pairing with a product vector. -/
private theorem rankMap_adjoint {T : Y.X.H →L[ℂ] p.total.X.H} {e : X.X.H}
    (hT : ∀ v : Y.X.H, ∀ᵐ z ∂p.total.X.μ, T v z = e (p.left.π z) * v (p.right.π z))
    {f : p.total.X.H} (hf : BoundedField p.total.view f) :
    T.adjoint f = star ((Flattening.operator p.left p.right f).adjoint e) := by
  obtain ⟨c, hc⟩ := Flattening.exists_integralBound_of_indepFun p.left p.right
    p.total.view_ν p.indepFun hf
  apply ext_inner_left ℂ
  intro v
  have hs := rankMap_inner_star (star v) ((Flattening.operator p.left p.right f).adjoint e)
  rw [star_star] at hs
  rw [T.adjoint_inner_right, hs, ContinuousLinearMap.adjoint_inner_left,
    hc.inner_operator, L2.inner_def]
  have hl : ∀ᵐ z ∂p.total.X.μ, p.left.pull e z = e (p.left.π z) :=
    Lp.coeFn_compMeasurePreserving e p.left.law
  have hr : ∀ᵐ z ∂p.total.X.μ, p.right.pull (star v) z = star v (p.right.π z) :=
    Lp.coeFn_compMeasurePreserving (star v) p.right.law
  apply integral_congr_ae
  filter_upwards [hT v, hl, hr, p.right.law.quasiMeasurePreserving.ae (Lp.coeFn_star v)]
    with z hz he hv hstar
  rw [hz, he, hv, hstar, Pi.star_apply, RCLike.inner_apply']
  change star (e (p.left.π z) * v (p.right.π z)) * f z =
    star (e (p.left.π z)) * f z * star (v (p.right.π z))
  rw [star_mul]
  ring

/-- Multiplication by a fibrewise unit-bounded section gives the rank-one
pairing of the two flattenings. -/
theorem exists_rankMap (p : Pair X Y) (C : Coordinate X) (e : X.X.H)
    (he : Uniform C.D.sec e 1) :
    ∃ T : Y.X.H →L[ℂ] p.total.X.H,
      (∀ v : Y.X.H, ∀ᵐ z ∂p.total.X.μ, T v z = e (p.left.π z) * v (p.right.π z)) ∧
      ∀ f g, BoundedField p.total.view f → BoundedField p.total.view g →
        ⟪T (T.adjoint g), f⟫_ℂ = ⟪(Flattening.operator p.left p.right f).adjoint e,
          (Flattening.operator p.left p.right g).adjoint e⟫_ℂ := by
  obtain ⟨T, hT⟩ := rankMap_exists_clm p he
  refine ⟨T, hT, fun f g hf hg => ?_⟩
  rw [← T.adjoint_inner_right, rankMap_adjoint hT hg, rankMap_adjoint hT hf,
    rankMap_inner_star]

end RigidProducts
