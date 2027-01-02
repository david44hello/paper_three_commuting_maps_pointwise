-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift
public import RigidProducts.Proofs.AxisCommutation

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : Coordinate X}

namespace Lift

/-- Additivity of the kernel action extends from pure tensors by continuity. -/
theorem add (L : Lift p C) (P Q : C.K)
    (hP : BoundedField C.D.hs P) (hQ : BoundedField C.D.hs Q) :
    L.act (P + Q) = L.act P + L.act Q := by
  have hPQ : BoundedField C.D.hs (P + Q) := by
    obtain ⟨c, hc⟩ := hP
    obtain ⟨d, hd⟩ := hQ
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd, C.D.hs.part_add P Q] with b h₁ h₂ h
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro v ⟨f, hf, g, hv⟩
  change L.act (P + Q) v = L.act P v + L.act Q v
  have ha := L.pure (P + Q) hPQ f hf g v hv
  rw [C.ops.formula.add P Q hP hQ] at ha
  change ∀ᵐ x ∂p.total.X.μ, L.act (P + Q) v x =
    (C.D.op P f + C.D.op Q f) (p.left.π x) * g (p.right.π x) at ha
  apply Lp.ext
  filter_upwards [ha, L.pure P hP f hf g v hv, L.pure Q hQ f hf g v hv,
    Lp.coeFn_add (L.act P v) (L.act Q v),
    p.left.law.quasiMeasurePreserving.ae (Lp.coeFn_add (C.D.op P f) (C.D.op Q f))]
    with x h h₁ h₂ hout hin
  rw [h, hout, Pi.add_apply, h₁, h₂, hin, Pi.add_apply, add_mul]

/-- Complex homogeneity of the lifted action on bounded kernels. -/
theorem smul (L : Lift p C) (P : C.K) (hP : BoundedField C.D.hs P) (z : ℂ) :
    L.act (z • P) = z • L.act P := by
  have hzP : BoundedField C.D.hs (z • P) := by
    obtain ⟨c, hc⟩ := hP
    refine ⟨‖z‖ * c, ?_⟩
    filter_upwards [hc, C.D.hs.part_smul z P] with b hb h
    rw [h, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg z)
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro v ⟨f, hf, g, hv⟩
  change L.act (z • P) v = z • L.act P v
  have ha := L.pure (z • P) hzP f hf g v hv
  rw [C.ops.formula.smul z P hP] at ha
  change ∀ᵐ x ∂p.total.X.μ, L.act (z • P) v x =
    (z • C.D.op P f) (p.left.π x) * g (p.right.π x) at ha
  apply Lp.ext
  filter_upwards [ha, L.pure P hP f hf g v hv, Lp.coeFn_smul z (L.act P v),
    p.left.law.quasiMeasurePreserving.ae (Lp.coeFn_smul z (C.D.op P f))]
    with x h h₁ hout hin
  rw [h, hout, Pi.smul_apply, h₁, hin, Pi.smul_apply, smul_mul_assoc]

/-- A second action can be applied to a pure tensor because the first
operator preserves boundedness of its left section. -/
theorem mul (L : Lift p C) (P Q : C.K)
    (hP : BoundedField C.D.hs P) (hQ : BoundedField C.D.hs Q) :
    L.act (C.D.right Q P) = (L.act P).comp (L.act Q) := by
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro v ⟨f, hf, g, hv⟩
  have h₁ := L.pure (C.D.right Q P) (C.ops.prod_bound P Q hP hQ) f hf g v hv
  rw [(C.ops.mul P Q hP hQ).2] at h₁
  have h₂ := L.pure P hP (C.D.op Q f) (C.op_bounded Q hQ f hf) g (L.act Q v)
    (L.pure Q hQ f hf g v hv)
  apply Lp.ext
  filter_upwards [h₁, h₂] with x hx hy
  exact hx.trans hy.symm

open GeneralSpectral

/-- Restrict both test sections to a measurable base set before applying
the global adjoint identity. This identifies the conditional pairings. -/
private theorem adj_pairing (P : C.K) (hP : BoundedField C.D.hs P)
    (ha : BoundedField C.D.hs (C.D.adj P)) (f h : X.X.H) :
    ∀ᵐ b ∂B.μ, ⟪C.D.sec.part b (C.D.op (C.D.adj P) f), C.D.sec.part b h⟫_ℂ =
      ⟪C.D.sec.part b f, C.D.sec.part b (C.D.op P h)⟫_ℂ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := fun b => ⟪C.D.sec.part b (C.D.op (C.D.adj P) f), C.D.sec.part b h⟫_ℂ)
    (g := fun b => ⟪C.D.sec.part b f, C.D.sec.part b (C.D.op P h)⟫_ℂ)
    (fun _ _ _ => (inner_integral C _ _).1.integrableOn)
    (fun _ _ _ => (inner_integral C _ _).1.integrableOn) ?_
  intro S hS _
  obtain ⟨u, hu⟩ := exists_restriction C hS f
  obtain ⟨v, hv⟩ := exists_restriction C hS h
  rw [(hu.op ha).inner hv hS, hu.inner (hv.op hP) hS, C.ops.adj_op P hP,
    ContinuousLinearMap.adjoint_inner_left]

/-- The joint law factors a pure-tensor pairing over each base point.
The right sections only need to be square integrable. -/
private theorem pure_inner (p : Pair X Y) (C : Coordinate X)
    {u v : p.total.X.H} {f h : X.X.H} {g w : Y.X.H}
    (hu : ∀ᵐ z ∂p.total.X.μ, u z = f (p.left.π z) * g (p.right.π z))
    (hv : ∀ᵐ z ∂p.total.X.μ, v z = h (p.left.π z) * w (p.right.π z)) :
    ⟪u, v⟫_ℂ = ∫ b, ⟪C.D.sec.part b f, C.D.sec.part b h⟫_ℂ *
      (∫ y, ⟪g y, w y⟫_ℂ ∂Y.law b) ∂B.μ := by
  let κ : Kernel B.Ω p.total.X.Ω := ⟨p.total.law, p.total.measurable_law⟩
  have hdis : (κ ∘ₖ Kernel.const Unit B.μ) () = p.total.X.μ := p.total.bind_law
  have hi : Integrable (fun z => ⟪u z, v z⟫_ℂ) ((κ ∘ₖ Kernel.const Unit B.μ) ()) := by
    rw [hdis]
    exact L2.integrable_inner u v
  have hd := Kernel.integral_comp hi
  rw [hdis] at hd
  have hx : ∀ᵐ b ∂B.μ, ⟪C.D.sec.part b f, C.D.sec.part b h⟫_ℂ =
      ∫ x, ⟪f x, h x⟫_ℂ ∂X.law b := by
    rw [← C.D.sec_law]
    filter_upwards [C.D.sec.represent f, C.D.sec.represent h] with b hf hh
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf, hh] with x h₁ h₂
    rw [h₁, h₂]
  have hm : StronglyMeasurable (fun t : X.X.Ω × Y.X.Ω =>
      ⟪f t.1, h t.1⟫_ℂ * ⟪g t.2, w t.2⟫_ℂ) :=
    (((Lp.stronglyMeasurable f).inner (𝕜 := ℂ) (Lp.stronglyMeasurable h)).comp_measurable
      measurable_fst).mul
      (((Lp.stronglyMeasurable g).inner (𝕜 := ℂ) (Lp.stronglyMeasurable w)).comp_measurable
        measurable_snd)
  rw [L2.inner_def, hd]
  change (∫ b, ∫ z, ⟪u z, v z⟫_ℂ ∂p.total.law b ∂B.μ) = _
  apply integral_congr_ae
  filter_upwards [hx, p.joint, p.total.ae_law hu, p.total.ae_law hv] with b hb hj hu' hv'
  rw [hb, ← integral_prod_mul, ← hj,
    integral_map_of_stronglyMeasurable (p.left.law.measurable.prodMk p.right.law.measurable) hm]
  apply integral_congr_ae
  filter_upwards [hu', hv'] with z h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply', map_mul]
  ring

/-- The lifted adjoint agrees with the Hilbert space adjoint. -/
theorem adj (L : Lift p C) (P : C.K) (hP : BoundedField C.D.hs P) :
    L.act (C.D.adj P) = (L.act P).adjoint := by
  have ha := BoundedAdjoints.of_conj_swap (D := C.D) C.ops.transpose P hP
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro u ⟨f, hf, g, hu⟩
  suffices he : innerSL ℂ (L.act (C.D.adj P) u) = innerSL ℂ ((L.act P).adjoint u) from
    ext_inner_right ℂ (fun v => DFunLike.congr_fun he v)
  apply ContinuousLinearMap.ext_on (p.dense_tensors C)
  rintro v ⟨h, hh, w, hv⟩
  rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    pure_inner p C (L.pure _ ha f hf g u hu) hv, pure_inner p C hu (L.pure P hP h hh w v hv)]
  apply integral_congr_ae
  filter_upwards [adj_pairing P hP ha f h] with b hb
  rw [hb]

/-- The representation laws depend only on the lifted action. -/
theorem representation (L : Lift p C) (cross : p.total.X.H → p.total.X.H → C.K) :
    ActionRepresentation (Axis.mk (C := C) (V := p.total.view) cross L.act) :=
  ⟨L.adj, L.mul⟩

end Lift
end RigidProducts
