-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System}

namespace Extension

variable (X : Extension B) {A : Set B.Ω} (hA : MeasurableSet A)

/-- Multiplication on global L² by the indicator of the preimage of a base set. -/
def baseIndicator : X.X.H →L[ℂ] X.X.H := by
  let U := X.base.π ⁻¹' A
  have hU : MeasurableSet U := X.base.law.measurable hA
  let I (f : X.X.H) := ((Lp.memLp f).indicator hU.nullMeasurableSet).toLp _
  have hI (f : X.X.H) : I f =ᵐ[X.X.μ] U.indicator f :=
    ((Lp.memLp f).indicator hU.nullMeasurableSet).coeFn_toLp
  let L : X.X.H →ₗ[ℂ] X.X.H :=
    { toFun := I
      map_add' := by
        intro f g
        apply Lp.ext
        refine (hI _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (I f) (I g)).symm)
        filter_upwards [hI f, hI g, Lp.coeFn_add f g] with x hf hg hfg
        rw [Pi.add_apply, hf, hg]
        by_cases hx : x ∈ U
        · simp only [Set.indicator_of_mem hx]
          exact hfg
        · simp [hx]
      map_smul' := by
        intro z f
        apply Lp.ext
        refine (hI _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul z (I f)).symm)
        filter_upwards [hI f, Lp.coeFn_smul z f] with x hf hzf
        by_cases hx : x ∈ U <;> simp [hx, hf, hzf] }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  change ‖I f‖ ≤ ‖f‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hI f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

theorem baseIndicator_ae (f : X.X.H) :
    X.baseIndicator hA f =ᵐ[X.X.μ] (X.base.π ⁻¹' A).indicator f :=
  ((Lp.memLp f).indicator (X.base.law.measurable hA).nullMeasurableSet).coeFn_toLp

theorem baseIndicator_isSelfAdjoint : IsSelfAdjoint (X.baseIndicator hA) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪X.baseIndicator hA f, g⟫_ℂ = ⟪f, X.baseIndicator hA g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [X.baseIndicator_ae hA f, X.baseIndicator_ae hA g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ X.base.π ⁻¹' A <;> simp [hx]

/-- On a base set, the conditional measure gives its lifted complement mass zero. -/
private theorem ae_preimage_mem (hA : MeasurableSet A) :
    ∀ᵐ b ∂B.μ, b ∈ A → ∀ᵐ x ∂X.law b, X.base.π x ∈ A := by
  have hU := (X.base.law.measurable hA).compl
  have hz : (∫⁻ b in A, X.law b (X.base.π ⁻¹' A)ᶜ ∂B.μ) = 0 := by
    rw [← X.disintegration _ _ hU hA]
    simp
  filter_upwards [(setLIntegral_eq_zero_iff hA (X.measurable _ hU)).mp hz] with b hb
  exact fun ha => ae_iff.mpr (hb ha)

end Extension

variable {X : Extension B} {V : View B X.X} {A : Set B.Ω}

open Classical in
/-- The indicator acts by zero or the identity according to the base point. -/
theorem View.part_baseIndicator (hν : V.ν = X.law) (hA : MeasurableSet A) (f : X.X.H) :
    ∀ᵐ b ∂B.μ, V.part b (X.baseIndicator hA f) = if b ∈ A then V.part b f else 0 := by
  have hI : ∀ᵐ b ∂B.μ, X.baseIndicator hA f =ᵐ[V.ν b] (X.base.π ⁻¹' A).indicator f := by
    rw [hν]
    have hm := (Measure.measurable_of_measurable_coe _ X.measurable).aemeasurable (μ := B.μ)
    have hbind : B.μ.bind X.law = X.X.μ := by
      ext U hU
      rw [Measure.bind_apply hU hm]
      simpa using (X.disintegration U Set.univ hU MeasurableSet.univ).symm
    apply Measure.ae_ae_of_ae_bind hm
    rw [hbind]
    exact X.baseIndicator_ae hA f
  have hmem : ∀ᵐ b ∂B.μ, ∀ᵐ x ∂V.ν b, x ∈ X.base.π ⁻¹' A ↔ b ∈ A := by
    rw [hν]
    filter_upwards [X.ae_preimage_mem hA, X.ae_preimage_mem hA.compl] with b hin hout
    by_cases hb : b ∈ A
    · exact (hin hb).mono fun _ hx => iff_of_true hx hb
    · exact (hout hb).mono fun _ hx => iff_of_false hx hb
  filter_upwards [hI, hmem, V.represent (X.baseIndicator hA f), V.represent f]
    with b hi hb hp hf
  apply Lp.ext
  refine (hp.trans hi).trans ?_
  split
  next ha =>
    filter_upwards [hb, hf] with x hx hfx
    rw [Set.indicator_of_mem (hx.mpr ha), hfx]
  next ha =>
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [hb] with x hx
    exact Set.indicator_of_notMem (fun h => ha (hx.mp h)) f

end RigidProducts

namespace RigidProducts.GeneralSpectral

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X} {a : Axis C V}
    {A : Set B.Ω}

/-- Squared local L² norms are set integrals of the squared fibre norms. -/
private theorem indicator_norm_sq (hν : V.ν = Z.law) (hA : MeasurableSet A) (f : Z.X.H) :
    ‖Z.baseIndicator hA f‖ ^ 2 = ∫ b in A, ‖V.part b f‖ ^ 2 ∂B.μ := by
  classical
  rw [← V.norm_size, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [V.part_size (Z.baseIndicator hA f), View.part_baseIndicator hν hA f]
    with b hs hi
  rw [real_inner_self_eq_norm_sq, ← hs, hi]
  by_cases hb : b ∈ A <;> simp [hb]

private theorem integrable_part_sq (V : View B Z.X) (f : Z.X.H) :
    Integrable (fun b => ‖V.part b f‖ ^ 2) B.μ := by
  apply (Lp.memLp (V.size f)).norm.integrable_sq.congr
  filter_upwards [V.part_size f] with b hb
  exact congrArg (· ^ 2) hb.symm

/-- The estimate against the zero kernel preserves vanishing on each fibre,
with an exceptional set allowed to depend on the input. -/
private theorem act_part_zero (hest : FibreEstimates a) (hzero : a.act 0 = 0)
    {k : C.K} (hk : BoundedField C.D.hs k) (u : Z.X.H) :
    ∀ᵐ b ∂B.μ, V.part b u = 0 → V.part b (a.act k u) = 0 := by
  have h0 : BoundedField C.D.hs 0 := by
    refine ⟨0, ?_⟩
    filter_upwards [C.D.hs.part_smul (0 : ℂ) 0] with b hb
    simp only [zero_smul] at hb
    rw [hb, norm_zero]
  have h := hest.act k 0 u hk h0
  simp [hzero] at h
  filter_upwards [h] with b hb hu
  rw [hu, norm_zero, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

private theorem eq_of_part_eq_ae {u v : Z.X.H}
    (h : ∀ᵐ b ∂B.μ, V.part b u = V.part b v) : u = v := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← V.norm_size, norm_eq_zero]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 B.μ).symm
  filter_upwards [h, V.part_add (u - v) v, V.part_size (u - v)] with b he ha hn
  rw [sub_add_cancel] at ha
  change V.size (u - v) b = 0
  rw [← norm_eq_zero, ← hn, eq_sub_iff_add_eq.mpr ha.symm, he, sub_self, norm_zero]

/-- Localize the input on the set and on its complement. -/
private theorem act_baseIndicator (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hzero : a.act 0 = 0) {k : C.K} (hk : BoundedField C.D.hs k)
    (hA : MeasurableSet A) (f : Z.X.H) :
    a.act k (Z.baseIndicator hA f) = Z.baseIndicator hA (a.act k f) := by
  classical
  let u := Z.baseIndicator hA f
  have hout := act_part_zero hest hzero hk u
  have hin := act_part_zero hest hzero hk (f - u)
  rw [map_sub] at hin
  apply eq_of_part_eq_ae (V := V)
  filter_upwards [View.part_baseIndicator hν hA f, View.part_baseIndicator hν hA (a.act k f),
    hout, hin, V.part_add (f - u) u, V.part_add (a.act k f - a.act k u) (a.act k u)]
    with b hf hkf ho hi hsub hact
  rw [hkf]
  by_cases hb : b ∈ A
  · rw [ite_eq_left hb] at hf ⊢
    rw [sub_add_cancel] at hsub
    have hz : V.part b (f - u) = 0 := by
      rw [eq_sub_iff_add_eq.mpr hsub.symm, show V.part b u = V.part b f from hf, sub_self]
    rw [sub_add_cancel, hi hz, zero_add] at hact
    exact hact.symm
  · rw [ite_eq_right hb] at hf ⊢
    exact ho hf

/-- Invariance passes from each slot to the supremum and then by continuity
to its closure. Self-adjointness gives invariance of the orthogonal complement. -/
private theorem span_projection_baseIndicator (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hzero : a.act 0 = 0) (S : Slot → Submodule ℂ Z.X.H)
    [∀ j, (S j).HasOrthogonalProjection]
    (hp : ∀ j, ∃ k, BoundedField C.D.hs k ∧ (S j).starProjection = a.act k)
    (hA : MeasurableSet A) (f : Z.X.H) :
    (⨆ j, S j).topologicalClosure.starProjection (Z.baseIndicator hA f) =
      Z.baseIndicator hA ((⨆ j, S j).topologicalClosure.starProjection f) := by
  let M := ⨆ j, S j
  have hinv : M ≤ M.comap (Z.baseIndicator hA).toLinearMap := by
    refine iSup_le fun j g hg => ?_
    change Z.baseIndicator hA g ∈ M
    apply le_iSup S j
    apply Submodule.starProjection_eq_self_iff.mp
    obtain ⟨k, hk, hj⟩ := hp j
    rw [hj, act_baseIndicator hν hest hzero hk hA, ← hj,
      Submodule.starProjection_eq_self_iff.mpr hg]
  have hcl : ∀ g ∈ M.topologicalClosure, Z.baseIndicator hA g ∈ M.topologicalClosure :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (Submodule.topologicalClosure_mem_invtSubmodule (f := Z.baseIndicator hA) (s := M) hinv)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hcl _ (M.topologicalClosure.starProjection_apply_mem f))
  intro g hg
  rw [← map_sub, ← (Z.baseIndicator hA).adjoint_inner_right,
    (Z.baseIndicator_isSelfAdjoint hA).adjoint_eq]
  exact Submodule.starProjection_inner_eq_zero _ _ (hcl _ hg)

/-- The residual of the projection onto the closed span of the slots preserves
the original essential bound, even when the slots overlap. -/
theorem bounded_residual (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hzero : a.act 0 = 0) (S : Slot → Submodule ℂ Z.X.H)
    [∀ j, (S j).HasOrthogonalProjection]
    (hp : ∀ j, ∃ k, BoundedField C.D.hs k ∧ (S j).starProjection = a.act k)
    (f : Z.X.H) (hf : BoundedField V f) :
    BoundedField V (f - (⨆ j, S j).topologicalClosure.starProjection f) := by
  let M := (⨆ j, S j).topologicalClosure
  let r := f - M.starProjection f
  have hlocal (D : Set B.Ω) (hD : MeasurableSet D) :
      ‖Z.baseIndicator hD r‖ ≤ ‖Z.baseIndicator hD f‖ := by
    dsimp only [r, M]
    rw [map_sub, ← span_projection_baseIndicator hν hest hzero S hp hD,
      ← Submodule.starProjection_orthogonal_val]
    exact Mᗮ.norm_starProjection_apply_le _
  have hle := ae_le_of_forall_setIntegral_le (integrable_part_sq V r) (integrable_part_sq V f)
    (by
      intro D hD _
      rw [← indicator_norm_sq hν hD, ← indicator_norm_sq hν hD]
      exact pow_le_pow_left₀ (norm_nonneg _) (hlocal D hD) 2)
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, ?_⟩
  filter_upwards [hle, hc] with b hb hfb
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb).trans hfb

end RigidProducts.GeneralSpectral
