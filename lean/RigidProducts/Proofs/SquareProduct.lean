-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.GeneralRows

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Pairing a kernel with a product vector reads its operator matrix coefficient.
Only the kernel needs a bound once the product vector is given. -/
private theorem squareProduct_inner {D : Kernels s}
    (hop : D.op = Flattening.operator s.left s.right)
    {u : s.total.X.H} (hu : BoundedField D.hs u) (h f : X.X.H) (v : s.total.X.H)
    (hv : ∀ᵐ z ∂s.total.X.μ, v z = h (s.left.π z) * star f (s.right.π z)) :
    ⟪v, u⟫_ℂ = ⟪h, D.op u f⟫_ℂ := by
  obtain ⟨_, hc⟩ := Flattening.exists_integralBound_of_indepFun s.left s.right
    D.hs_law s.indepFun hu
  rw [hop, hc.inner_operator, L2.inner_def]
  have hl : ∀ᵐ z ∂s.total.X.μ, s.left.pull h z = h (s.left.π z) :=
    Lp.coeFn_compMeasurePreserving h s.left.law
  have hr : ∀ᵐ z ∂s.total.X.μ, s.right.pull f z = f (s.right.π z) :=
    Lp.coeFn_compMeasurePreserving f s.right.law
  apply integral_congr_ae
  filter_upwards [hv, hl, hr, s.right.law.quasiMeasurePreserving.ae (Lp.coeFn_star f)]
    with z hz hh hf hs
  rw [hz, hh, hf, hs, Pi.star_apply, RCLike.inner_apply']
  change star (h (s.left.π z) * star (f (s.right.π z))) * u z =
    star (h (s.left.π z)) * u z * f (s.right.π z)
  rw [star_mul, star_star, mul_assoc, mul_comm (f _)]

/-- The adjoint action on products determines the operator of the left product.
Simple right inputs give L² test vectors with every bounded left section. -/
theorem squareLeft_mul {D : Kernels s}
    (hop : D.op = Flattening.operator s.left s.right)
    (A : s.total.X.H → s.total.X.H →L[ℂ] s.total.X.H)
    (ha : ∀ k, BoundedField D.hs k → ∀ h : X.X.H, BoundedField D.sec h →
      ∀ (g : X.X.H) (v : s.total.X.H),
        (∀ᵐ z ∂s.total.X.μ, v z = h (s.left.π z) * g (s.right.π z)) →
        ∀ᵐ z ∂s.total.X.μ,
          (A k).adjoint v z = (D.op k).adjoint h (s.left.π z) * g (s.right.π z))
    (k l : s.total.X.H) (hk : BoundedField D.hs k) (hl : BoundedField D.hs l)
    (hb : BoundedField D.hs (A k l)) : D.op (A k l) = D.op k * D.op l := by
  apply ContinuousLinearMap.ext
  intro u
  refine closure_minimal ?_ (isClosed_eq (D.op (A k l)).continuous (D.op k * D.op l).continuous)
    (Lp.simpleFunc.dense (E := ℂ) (μ := X.X.μ) (p := 2) ENNReal.ofNat_ne_top u)
  intro f hf
  let t : Lp.simpleFunc ℂ 2 X.X.μ := ⟨f, hf⟩
  have htop : MemLp f ∞ X.X.μ :=
    MemLp.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun t)
      ((Lp.simpleFunc.toSimpleFunc t).memLp_top _)
  have hstar : MemLp (⇑(star f)) ∞ X.X.μ :=
    MemLp.ae_eq (Lp.coeFn_star f).symm htop.star
  change D.op (A k l) f = D.op k (D.op l f)
  apply ext_inner_left ℂ
  intro w
  refine closure_minimal ?_ (isClosed_eq (continuous_id.inner (𝕜 := ℂ) continuous_const)
    (continuous_id.inner continuous_const)) (GeneralRows.dense_bounded D.sec D.sec_law w)
  intro h hh
  have hm : MemLp (fun z => h (s.left.π z) * star f (s.right.π z)) 2 s.total.X.μ :=
    ((Lp.memLp h).comp_measurePreserving s.left.law).mul
      (hstar.comp_measurePreserving s.right.law)
  let v := hm.toLp _
  have hv : ∀ᵐ z ∂s.total.X.μ, v z = h (s.left.π z) * star f (s.right.π z) :=
    hm.coeFn_toLp
  calc
    ⟪h, D.op (A k l) f⟫_ℂ = ⟪v, A k l⟫_ℂ := (squareProduct_inner hop hb h f v hv).symm
    _ = ⟪(A k).adjoint v, l⟫_ℂ := ((A k).adjoint_inner_left l v).symm
    _ = ⟪(D.op k).adjoint h, D.op l f⟫_ℂ :=
      squareProduct_inner hop hl _ f _ (ha k hk h hh (star f) v hv)
    _ = ⟪h, D.op k (D.op l f)⟫_ℂ := (D.op k).adjoint_inner_left _ _

end RigidProducts
