-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.SectionViews
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open Filter MeasureTheory Function

namespace RigidProducts.Product

variable {ι : Type}

section Fibre

variable [Fintype ι] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
  {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]

/-- The square of the norm is a product of integrable one-coordinate functions. -/
private theorem memLp_piTensor (f : ∀ i, Lp ℂ 2 (ν i)) :
    MemLp (fun x : ∀ i, Y i => ∏ i, f i (x i)) 2 (Measure.pi ν) := by
  have hm : Measurable (fun x : ∀ i, Y i => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ =>
      (Lp.stronglyMeasurable (f i)).measurable.comp (measurable_pi_apply i)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [Complex.norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod_dep (f := fun i x => ‖f i x‖ ^ 2)
    fun i => (Lp.memLp (f i)).norm.integrable_sq

/-- Pull the product back by the joint map. Each marginal preserves null sets,
so the one-coordinate linearity identities descend to the L² classes. -/
private theorem exists_piTensor {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → ∀ i, Y i} (hP : MeasurePreserving P μ (Measure.pi ν)) :
    ∃ T : (Π i, Lp ℂ 2 (ν i)) →ₘₗ[ℂ] Lp ℂ 2 μ,
      ∀ f, T f =ᵐ[μ] fun y => ∏ i, f i (P y i) := by
  let T (f : ∀ i, Lp ℂ 2 (ν i)) := ((memLp_piTensor f).comp_measurePreserving hP).toLp _
  have hT (f : ∀ i, Lp ℂ 2 (ν i)) :
      T f =ᵐ[μ] fun y => ∏ i, f i (P y i) :=
    ((memLp_piTensor f).comp_measurePreserving hP).coeFn_toLp
  have marginal (i : ι) : MeasurePreserving (fun y => P y i) μ (ν i) :=
    (measurePreserving_eval ν i).comp hP
  have hup [DecidableEq ι] (f : ∀ i, Lp ℂ 2 (ν i)) (i : ι) (a : Lp ℂ 2 (ν i)) :
      T (update f i a) =ᵐ[μ] fun y => a (P y i) * ∏ j ∈ Finset.univ.erase i, f j (P y j) := by
    filter_upwards [hT (update f i a)] with y hy
    rw [hy, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  refine ⟨{ toFun := T, map_update_add' := ?_, map_update_smul' := ?_ }, hT⟩
  · intro _ f i a b
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [hup f i (a + b), hup f i a, hup f i b,
      (marginal i).quasiMeasurePreserving.ae (Lp.coeFn_add a b)] with y hab ha hb he
    rw [Pi.add_apply, hab, ha, hb, he, Pi.add_apply, add_mul]
  · intro _ f i c a
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [hup f i (c • a), hup f i a,
      (marginal i).quasiMeasurePreserving.ae (Lp.coeFn_smul c a)] with y hca ha he
    rw [Pi.smul_apply, hca, ha, he, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]

end Fibre

variable {B : System} {X : ι → Extension B}

/-- On almost every fibre the joint law supplies the multilinear tensor map.
The exceptional fibres can all be assigned the zero map. -/
theorem tensorMap [Fintype ι] (p : Product X) (C : ∀ i, Coordinate (X i))
    (V : View B p.total.X) (hV : V.ν = p.total.law) : TensorMap p C V := by
  classical
  let ν (b : B.Ω) (i : ι) := (C i).D.sec.ν b
  have prob (b : B.Ω) (i : ι) : IsProbabilityMeasure (ν b i) := by
    dsimp only [ν]
    rw [(C i).D.sec_law]
    infer_instance
  let P (y : p.total.X.Ω) (i : ι) := (p.coord i).π y
  have hjoint : ∀ᵐ b ∂B.μ, MeasurePreserving P (V.ν b) (Measure.pi (ν b)) := by
    filter_upwards [p.joint] with b hb
    refine ⟨measurable_pi_iff.mpr fun i => (p.coord i).law.measurable, ?_⟩
    have he : ν b = fun i => (X i).law b := funext fun i => congrFun (C i).D.sec_law b
    rw [hV, he, ← Measure.infinitePi_eq_pi]
    exact hb
  refine ⟨fun b => if h : MeasurePreserving P (V.ν b) (Measure.pi (ν b)) then
      (exists_piTensor h).choose else 0, ?_⟩
  intro f v hv
  have hv' : ∀ᵐ b ∂B.μ, ∀ᵐ y ∂V.ν b, v y = ∏ i, f i (P y i) := by
    rw [hV]
    exact p.total.ae_law hv
  filter_upwards [hjoint, V.represent v, hv',
    ae_all_iff.mpr fun i => (C i).D.sec.represent (f i)] with b hb hr he hf
  rw [dite_eq_left hb]
  apply Lp.ext
  refine (hr.trans he).trans (EventuallyEq.trans ?_ ((exists_piTensor hb).choose_spec _).symm)
  have marginal (i : ι) : MeasurePreserving (fun y => P y i) (V.ν b) (ν b i) :=
    (measurePreserving_eval (ν b) i).comp hb
  filter_upwards [ae_all_iff.mpr fun i =>
    (marginal i).quasiMeasurePreserving.ae (hf i)] with y hy
  exact Finset.prod_congr rfl fun i _ => (hy i).symm

end RigidProducts.Product
