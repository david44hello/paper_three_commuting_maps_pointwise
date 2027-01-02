-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Pull
public import RigidProducts.Proofs.Transport
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X}
  {V : View B Z.X} {a : Axis C V}

namespace Flattening

variable {W : System} (p : Factor Z.X X.X) (q : Factor Z.X W)
  (F : Z.X.H → W.H →L[ℂ] X.X.H)

/-- Simultaneous transport of all three entries leaves the integral unchanged.
Only the section indexing the operator needs a uniform fibre bound. -/
theorem equivariant_of_integral
    (pairing : ∀ f, BoundedField V f → ∀ (h : X.X.H) (u : W.H),
      ⟪h, F f u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ)
    (f : Z.X.H) (hf : BoundedField V f) (u : W.H) :
    F (Z.X.U f) (W.U u) = X.X.U (F f u) := by
  have hUf : BoundedField V (Z.X.U f) := by
    obtain ⟨c, hc⟩ := hf
    exact ⟨c, by simpa only [pow_one] using V.tr_uniform f c 1 hc⟩
  apply ext_inner_left ℂ
  intro h
  obtain ⟨h, rfl⟩ := X.X.U.surjective h
  rw [X.X.U.inner_map_map, pairing _ hUf, pairing _ hf, p.pull_U, q.pull_U]
  refine Eq.trans ?_ (Z.X.preserves.integral_comp'
    (fun z => conj (p.pull h z) * f z * q.pull u z))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (p.pull h) Z.X.preserves,
    Lp.coeFn_compMeasurePreserving f Z.X.preserves,
    Lp.coeFn_compMeasurePreserving (q.pull u) Z.X.preserves] with z hh hz hu
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg conj hh) hz) hu

/-- The coordinate pairing and cross factorization give a flattening with
the complementary Koopman operator as its common unitary. -/
theorem of_integral
    (pairing : ∀ f, BoundedField V f → ∀ (h : X.X.H) (u : W.H),
      ⟪h, F f u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ)
    (cross : ∀ f g, BoundedField V f → BoundedField V g →
      BoundedField C.D.hs (a.cross f g) ∧
        C.D.op (a.cross f g) = (F f).comp (F g).adjoint) :
    Flattening a :=
  ⟨W.H, inferInstance, inferInstance, inferInstance, W.U, F, cross,
    equivariant_of_integral p q F pairing⟩

section Construction

/-- A single absolute integral estimate supplies both integrability and the
bound on the sesquilinear form. -/
def IntegralBound (f : Z.X.H) (c : ℝ≥0) : Prop :=
  ∀ (h : X.X.H) (u : W.H),
    (∫⁻ z, ‖conj (p.pull h z) * f z * q.pull u z‖ₑ ∂Z.X.μ) ≤
      (c : ℝ≥0∞) * ‖h‖ₑ * ‖u‖ₑ

variable {p q} {f : Z.X.H} {c : ℝ≥0}

theorem IntegralBound.integrable (hb : IntegralBound p q f c) (h : X.X.H) (u : W.H) :
    Integrable (fun z => conj (p.pull h z) * f z * q.pull u z) Z.X.μ := by
  refine ⟨?_, (hasFiniteIntegral_iff_eNorm.mpr ((hb h u).trans_lt (by finiteness)))⟩
  exact (((Complex.continuous_conj.measurable.comp
      (Lp.stronglyMeasurable (p.pull h)).measurable).mul
    (Lp.stronglyMeasurable f).measurable).mul
      (Lp.stronglyMeasurable (q.pull u)).measurable).aestronglyMeasurable

theorem IntegralBound.norm_le (hb : IntegralBound p q f c) (h : X.X.H) (u : W.H) :
    ‖∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ‖ ≤ (c : ℝ) * ‖h‖ * ‖u‖ := by
  have he := (eNorm_integral_le_lintegral_eNorm _).trans (hb h u)
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness) he

/-- Riesz representation in the complementary variable gives the adjoint
of the desired operator. -/
theorem IntegralBound.exists_operator (hb : IntegralBound p q f c) :
    ∃ A : W.H →L[ℂ] X.X.H, ∀ (h : X.X.H) (u : W.H),
      ⟪h, A u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ := by
  let L : X.X.H →ₗ⋆[ℂ] W.H →ₗ[ℂ] ℂ := by
    refine LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun h u => ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ) ?_ ?_ ?_ ?_
    · intro h k u
      rw [map_add, ← integral_add (hb.integrable h u) (hb.integrable k u)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add (p.pull h) (p.pull k)] with z hz
      rw [hz, Pi.add_apply, map_add, add_mul, add_mul]
    · intro r h u
      rw [map_smul, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul r (p.pull h)] with z hz
      rw [hz, Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_mul, mul_assoc, mul_assoc, mul_assoc]
    · intro h u v
      rw [map_add, ← integral_add (hb.integrable h u) (hb.integrable h v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add (q.pull u) (q.pull v)] with z hz
      rw [hz, Pi.add_apply, mul_add]
    · intro r h u
      rw [map_smul, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul r (q.pull u)] with z hz
      rw [hz, Pi.smul_apply, mul_smul_comm, RingHom.id_apply]
  let S : X.X.H →L⋆[ℂ] W.H →L[ℂ] ℂ := L.mkContinuous₂ c hb.norm_le
  let A : X.X.H →L[ℂ] W.H :=
    (InnerProductSpace.toDual ℂ W.H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S
  refine ⟨A.adjoint, fun h u => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact InnerProductSpace.toDual_symm_apply (y := S h) (x := u)

variable (p q) in
/-- Choose the unique representing operator wherever one exists. The value
outside this domain is immaterial for flattening. -/
def operator (f : Z.X.H) : W.H →L[ℂ] X.X.H :=
  open Classical in
  if h : ∃ A : W.H →L[ℂ] X.X.H, ∀ (h : X.X.H) (u : W.H),
      ⟪h, A u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ then
    h.choose
  else 0

/-- Any operator with these matrix coefficients is the chosen operator. -/
theorem eq_operator_of_integral {A : W.H →L[ℂ] X.X.H}
    (ha : ∀ (h : X.X.H) (u : W.H),
      ⟪h, A u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ) :
    A = operator p q f := by
  have hex := Exists.intro (p := fun T : W.H →L[ℂ] X.X.H => ∀ (h : X.X.H) (u : W.H),
    ⟪h, T u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ) A ha
  rw [operator, dite_eq_left hex]
  exact ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun h =>
    (ha h u).trans (hex.choose_spec h u).symm

theorem IntegralBound.inner_operator (hb : IntegralBound p q f c) (h : X.X.H) (u : W.H) :
    ⟪h, operator p q f u⟫_ℂ = ∫ z, conj (p.pull h z) * f z * q.pull u z ∂Z.X.μ := by
  rw [operator, dite_eq_left hb.exists_operator]
  exact hb.exists_operator.choose_spec h u

theorem IntegralBound.operator_norm_le (hb : IntegralBound p q f c) :
    ‖operator p q f‖ ≤ (c : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le c.coe_nonneg
  intro u h hu hh
  rw [inner_re_symm, hb.inner_operator]
  exact (RCLike.re_le_norm _).trans (by simpa only [hu, hh, mul_one] using hb.norm_le h u)

/-- A scalar estimate suffices in place of a supplied family of operators. -/
theorem of_integralBound (p : Factor Z.X X.X) (q : Factor Z.X W)
    (bound : ∀ f, BoundedField V f → ∃ c, IntegralBound p q f c)
    (cross : ∀ f g, BoundedField V f → BoundedField V g →
      BoundedField C.D.hs (a.cross f g) ∧
        C.D.op (a.cross f g) = (operator p q f).comp (operator p q g).adjoint) :
    Flattening a :=
  of_integral p q (operator p q) (fun f hf => (bound f hf).choose_spec.inner_operator) cross

end Construction

section Independence

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integral_mul_le_two {x y : Ω → ℂ} (hx : Measurable x) (hy : Measurable y) :
    (∫⁻ z, ‖x z‖ₑ * ‖y z‖ₑ ∂μ) ≤ eLpNorm x 2 μ * eLpNorm y 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (hx.aestronglyMeasurable (μ := μ)) hy.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hx.smul hy).aestronglyMeasurable] at h
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, eNorm_mul] using h

theorem independent_product_norm {x y : Ω → ℂ} (hx : Measurable x) (hy : Measurable y)
    (hi : IndepFun x y μ) :
    eLpNorm (fun z => x z * y z) 2 μ = eLpNorm x 2 μ * eLpNorm y 2 μ := by
  have hm : Measurable (fun t : ℂ => ‖t‖ₑ ^ (2 : ℝ)) := measurable_id.eNorm.pow_const _
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (hm.comp hx) (hm.comp hy) (hi.comp hm hm)
  simp only [Function.comp_apply, Pi.mul_apply] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hx.fun_mul hy).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hx.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hy.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem fibre_norm (V : View B Z.X) (g : Z.X.H) :
    ∀ᵐ b ∂B.μ, eLpNorm g 2 (V.ν b) = ‖V.size g b‖ₑ := by
  filter_upwards [V.represent g, V.part_size g] with b hr hs
  rw [← eLpNorm_congr_ae hr, ← Lp.eNorm_def, ← ofReal_norm, hs, ofReal_norm]

private theorem independent_pulls (hν : V.ν = Z.law)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) (h : X.X.H) (u : W.H) :
    ∀ᵐ b ∂B.μ, IndepFun (p.pull h) (q.pull u) (V.ν b) := by
  rw [hν]
  filter_upwards [hi, Z.ae_law (Lp.coeFn_compMeasurePreserving h p.law),
    Z.ae_law (Lp.coeFn_compMeasurePreserving u q.law)] with b hb hp hq
  exact (hb.comp (Lp.stronglyMeasurable h).measurable
    (Lp.stronglyMeasurable u).measurable).congr (Filter.EventuallyEq.symm hp)
      (Filter.EventuallyEq.symm hq)

/-- Conditional independence factors the squared norm of the product of the
two test functions. Apply Cauchy-Schwarz on each fibre and then on the base. -/
theorem integralBound_of_indepFun (hν : V.ν = Z.law)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) {f : Z.X.H} {c : ℝ≥0}
    (hf : Uniform V f c) : IntegralBound p q f c := by
  intro h u
  have hx := (Lp.stronglyMeasurable (p.pull h)).measurable
  have hy := (Lp.stronglyMeasurable (q.pull u)).measurable
  have hm := (Lp.stronglyMeasurable f).measurable
  have hs := (Lp.stronglyMeasurable (V.size (p.pull h))).measurable
  have ht := (Lp.stronglyMeasurable (V.size (q.pull u))).measurable
  have hmeas : Measurable (fun z => ‖conj (p.pull h z) * f z * q.pull u z‖ₑ) :=
    (((Complex.continuous_conj.measurable.comp hx).mul hm).mul hy).eNorm
  rw [← Z.lintegral_law hmeas, ← hν, mul_assoc]
  calc
    _ ≤ ∫⁻ b, (c : ℝ≥0∞) * (‖V.size (p.pull h) b‖ₑ * ‖V.size (q.pull u) b‖ₑ) ∂B.μ := by
      apply lintegral_mono_ae
      filter_upwards [hf, V.represent f, independent_pulls p q hν hi h u,
        fibre_norm V (p.pull h), fibre_norm V (q.pull u)] with b hb hr hind hh hu
      have hc : eLpNorm f 2 (V.ν b) ≤ (c : ℝ≥0∞) := by
        rw [← eLpNorm_congr_ae hr, ← Lp.eNorm_def, eNorm_le_coe]
        exact hb
      have hcs := integral_mul_le_two (μ := V.ν b) hm (hx.fun_mul hy)
      rw [independent_product_norm hx hy hind, hh, hu] at hcs
      refine le_trans ?_ (hcs.trans (mul_le_mul_left hc _))
      apply lintegral_mono
      intro z
      simp only [eNorm_mul, RCLike.eNorm_conj]
      rw [mul_assoc, mul_left_comm]
    _ ≤ _ := by
      rw [lintegral_const_mul _ (hs.eNorm.fun_mul ht.eNorm)]
      have hcs := integral_mul_le_two (μ := B.μ) hs ht
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, V.norm_size,
        V.norm_size, p.pull.norm_map, q.pull.norm_map, ofReal_norm, ofReal_norm] at hcs
      exact mul_le_mul_right hcs _

/-- For conditionally independent projections the representing operator is
available for every bounded field, with the same bound as the field. -/
theorem exists_integralBound_of_indepFun (hν : V.ν = Z.law)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) {f : Z.X.H} (hf : BoundedField V f) :
    ∃ c, IntegralBound p q f c := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := Filter.Eventually.exists hc
  refine ⟨⟨c, (norm_nonneg _).trans hb⟩, ?_⟩
  exact integralBound_of_indepFun p q hν hi hc

/-- Here the two coordinate maps need only be conditionally independent.
They need not generate the total space. -/
theorem of_indepFun (hν : V.ν = Z.law)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b))
    (cross : ∀ f g, BoundedField V f → BoundedField V g →
      BoundedField C.D.hs (a.cross f g) ∧
        C.D.op (a.cross f g) = (operator p q f).comp (operator p q g).adjoint) :
    Flattening a :=
  of_integralBound p q (fun _ => exists_integralBound_of_indepFun p q hν hi) cross

end Independence

end Flattening

/-- The fibrewise Hilbert-Schmidt estimate supplies the boundedness clause
of the cross factorization. -/
theorem FibreEstimates.bounded_cross (est : FibreEstimates a) {f g : Z.X.H}
    (hf : BoundedField V f) (hg : BoundedField V g) : BoundedField C.D.hs (a.cross f g) := by
  have h := est.cross f g hg
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c * d, ?_⟩
  filter_upwards [h, hc, hd] with b hb h₁ h₂
  exact hb.trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

variable {Y : Extension B}

/-- The joint law of a relative pair gives independence on almost every fibre. -/
theorem Pair.indepFun (s : Pair X Y) :
    ∀ᵐ b ∂B.μ, IndepFun s.left.π s.right.π (s.total.law b) := by
  filter_upwards [s.joint] with b hb
  have hm : MeasurePreserving (fun z => (s.left.π z, s.right.π z)) (s.total.law b)
      ((X.law b).prod (Y.law b)) :=
    ⟨s.left.law.measurable.prodMk s.right.law.measurable, hb⟩
  have hl : MeasurePreserving s.left.π (s.total.law b) (X.law b) :=
    measurePreserving_fst.comp hm
  have hr : MeasurePreserving s.right.π (s.total.law b) (Y.law b) :=
    measurePreserving_snd.comp hm
  rw [indepFun_iff_map_prod_eq_prod_map_map hl.measurable.aemeasurable
    hr.measurable.aemeasurable, hl.map_eq, hr.map_eq]
  exact hb

namespace Flattening

/-- For a relative pair with the usual fibre estimates, only the operator
identity for the cross remains to be supplied. -/
theorem of_pair (s : Pair X Y) {V : View B s.total.X} {a : Axis C V}
    (hν : V.ν = s.total.law) (est : FibreEstimates a)
    (cross : ∀ f g, BoundedField V f → BoundedField V g →
      C.D.op (a.cross f g) =
        (operator s.left s.right f).comp (operator s.left s.right g).adjoint) :
    Flattening a :=
  of_indepFun s.left s.right hν s.indepFun
    (fun f g hf hg => ⟨est.bounded_cross hf hg, cross f g hf hg⟩)

end Flattening

end RigidProducts
