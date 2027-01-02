-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Skew
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section
noncomputable section

open Filter MeasureTheory Function
open scoped Topology

namespace RigidProducts
namespace CircleShift

open Skew

/-- The two-sided Bernoulli shift with independent Haar coordinates. -/
abbrev B : System where
  Ω := Base
  μ := baseLaw
  T := {
    toFun := shift
    invFun := fun b i => b (i - 1)
    left_inv := by intro b; funext i; simp [shift]
    right_inv := by intro b; funext i; simp [shift]
    measurable_toFun := continuous_shift.measurable
    measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (i - 1) }
  preserves := measurePreserving_shift

private def addPath : C(Base, C(Base, Base)) :=
  (⟨fun p => p.1 + p.2, continuous_fst.add continuous_snd⟩ : C(Base × Base, Base)).curry

private theorem addPath_preserves (b : Base) : MeasurePreserving (addPath b) baseLaw baseLaw := by
  have := baseLaw_haar
  exact measurePreserving_add_left baseLaw b

private def translate (b : Base) : B.H →ₗᵢ[ℂ] B.H :=
  Lp.compMeasurePreservingₗᵢ ℂ (addPath b) (addPath_preserves b)

private theorem continuous_translate (f : B.H) : Continuous (fun b => translate b f) := by
  have : baseLaw.InnerRegularCompactLTTop := by
    have := baseLaw_haar
    rw [Measure.isAddInvariant_eq_smul_of_compactSpace baseLaw Measure.addHaar]
    infer_instance
  exact (continuous_const (y := f)).compMeasurePreservingLp addPath.continuous
    addPath_preserves (by norm_num)

private theorem translate_zero (f : B.H) : translate 0 f = f := by
  have h : ⇑(addPath 0) = id := funext fun b => zero_add b
  change Lp.compMeasurePreserving (addPath 0) (addPath_preserves 0) f = f
  simp only [h, Lp.compMeasurePreserving_id_apply]

private theorem translate_U (b : Base) (f : B.H) :
    translate b (B.U f) = B.U (translate (shift b) f) := by
  change Lp.compMeasurePreserving (addPath b) (addPath_preserves b)
      (Lp.compMeasurePreserving shift measurePreserving_shift f) =
    Lp.compMeasurePreserving shift measurePreserving_shift
      (Lp.compMeasurePreserving (addPath (shift b)) (addPath_preserves (shift b)) f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  rfl

private theorem translate_pow (k : ℕ) (b : Base) (f : B.H) :
    translate b ((B.U ^ k) f) = (B.U ^ k) (translate (shift^[k] b) f) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' B.U]
    change translate b (B.U ((B.U ^ k) f)) = B.U ((B.U ^ k) (translate (shift^[k + 1] b) f))
    rw [translate_U, ih, iterate_succ_apply]

/-- A displacement of a returning vector can be computed after shifting the path.
For paths that shift to zero, this forces the displacement to vanish. -/
private theorem translate_rigid {n : Times} (hn : Tendsto n atTop atTop)
    {f : B.H} (hf : Rigid B n f) (b : Base) : translate b f = f := by
  refine closure_minimal (s := {p : Base | Tendsto (fun k : ℕ => shift^[k] p) atTop (𝓝 0)})
    (t := {p : Base | translate p f = f}) ?_
    (isClosed_eq (continuous_translate f) continuous_const) (dense_shift_to_zero b)
  intro p hp
  change Tendsto (fun k : ℕ => shift^[k] p) atTop (𝓝 0) at hp
  change translate p f = f
  unfold Rigid at hf
  have h₁ := (((translate p).continuous.tendsto f).comp hf).dist hf
  have h₂ := (((continuous_translate f).tendsto 0).comp (hp.comp hn)).dist
    (tendsto_const_nhds (x := f))
  rw [translate_zero, dist_self] at h₂
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun j => ?_))
  simp only [comp_apply]
  rw [translate_pow (n j) p f]
  exact ((B.U ^ n j).isometry.dist_eq _ _).symm

/-- Fubini gives a single point whose value agrees with almost every translate. -/
private theorem const_of_translate (f : B.H) (h : ∀ b, translate b f = f) : f ∈ B.consts := by
  have := baseLaw_haar
  have hm : Measurable (f : Base → ℂ) := (Lp.stronglyMeasurable f).measurable
  have ha : ∀ᵐ x ∂baseLaw, ∀ᵐ b ∂baseLaw, f (b + x) = f x := by
    refine (Measure.ae_ae_comm (p := fun b x : Base => f (b + x) = f x) ?_).mp ?_
    · exact measurableSet_eq_fun (hm.comp (measurable_fst.add measurable_snd))
        (hm.comp measurable_snd)
    · refine ae_of_all _ fun b => ?_
      have hb : ⇑(translate b f) =ᵐ[baseLaw] f ∘ addPath b :=
        Lp.coeFn_compMeasurePreserving f (addPath_preserves b)
      rw [h b] at hb
      exact hb.symm
  obtain ⟨x, hx⟩ := ha.exists
  have he : ⇑f =ᵐ[baseLaw] fun _ => f x := by
    have ht := measurePreserving_add_right baseLaw x
    have hs : MeasurableSet {y : Base | f y = f x} := measurableSet_eq_fun hm measurable_const
    rw [← ht.map_eq]
    exact (ae_map_iff ht.measurable.aemeasurable hs).mpr hx
  exact ⟨f x, Lp.ext ((Lp.coeFn_const 2 baseLaw (f x)).trans he.symm)⟩

/-- Every vector returning along times tending to infinity is constant. -/
theorem mild : Mild B := by
  intro n hn f hf
  exact const_of_translate f (translate_rigid hn hf)


end CircleShift
end RigidProducts
