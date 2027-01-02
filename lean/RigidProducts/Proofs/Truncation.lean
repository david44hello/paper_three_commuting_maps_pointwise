-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import RigidProducts.Defs.Core

@[expose] public section

open Filter Topology MeasureTheory

namespace RigidProducts

private theorem koopman_pow_apply (X : System) (k : ℕ) (g : X.H) :
    (X.U ^ k) g = Lp.compMeasurePreserving (X.T^[k]) (X.preserves.iterate k) g := by
  induction k with
  | zero => exact (Lp.compMeasurePreserving_id_apply g).symm
  | succ k ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih]
    exact (Lp.compMeasurePreserving_comp_apply g (X.preserves.iterate k) X.preserves).symm

/-- A bounded continuous transform turns return in measure into return in L².
Every subsequence admits a further subsequence to which Vitali's theorem applies. -/
private theorem rigid_of_tendstoInMeasure {X : System} {n : Times} {f : X.Ω → ℂ}
    (hf : TendstoInMeasure X.μ (fun j => f ∘ X.T^[n j]) atTop f)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hb : ∀ z, ‖φ z‖ ≤ 1)
    (hg : MemLp (φ ∘ f) 2 X.μ) : Rigid X n (hg.toLp _) := by
  let F := fun j => (φ ∘ f) ∘ X.T^[n j]
  have hF (j : ℕ) : MemLp (F j) 2 X.μ :=
    hg.comp_measurePreserving (X.preserves.iterate (n j))
  have hmeas (j : ℕ) := (hF j).aestronglyMeasurable
  have hui : UnifIntegrable F 2 X.μ := by
    refine (unifIntegrable_const (by norm_num : 1 ≤ (2 : ENNReal)) ENNReal.ofNat_ne_top
      (memLp_const (1 : ℂ))).ae_mono hmeas fun j => Eventually.of_forall fun x => ?_
    exact eNorm_le_iff_norm_le.mpr ((hb _).trans_eq (norm_one (α := ℂ)).symm)
  simp only [Rigid, koopman_pow_apply, Lp.toLp_compMeasurePreserving]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF _ hg).mpr ?_
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨t, -, ht⟩ := (hf.comp hs).exists_seq_tendsto_ae
  refine ⟨t, tendsto_Lp_finite_of_tendsto_ae (by norm_num) ENNReal.ofNat_ne_top
    (fun j => hmeas (s (t j))) hg (hui.comp (s ∘ t)) ?_⟩
  filter_upwards [ht] with x hx
  exact (hφ.tendsto (f x)).comp hx

/-- Triviality of the returning L² space forces every L¹ function returning
along the same times to be constant. -/
theorem TrivialAt.l1_eq_const {X : System} {n : Times} (ht : TrivialAt X n)
    (f : Lp ℂ 1 X.μ)
    (hf : Tendsto (fun j => Lp.compMeasurePreserving (X.T^[n j])
      (X.preserves.iterate (n j)) f) atTop (𝓝 f)) :
    ∃ c : ℂ, f = Lp.const 1 X.μ c := by
  have hm : TendstoInMeasure X.μ (fun j => f ∘ X.T^[n j]) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp hf).congr_left fun j =>
      Lp.coeFn_compMeasurePreserving f (X.preserves.iterate (n j))
  let φ := fun z : ℂ => (Homeomorph.unitBall z : ℂ)
  have hφ : Continuous φ := continuous_subtypeVal.comp Homeomorph.unitBall.continuous
  have hinj : Function.Injective φ := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hb (z : ℂ) : ‖φ z‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (Homeomorph.unitBall z).property).le
  have hg : MemLp (φ ∘ f) 2 X.μ :=
    MemLp.of_bound (hφ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) 1
      (Eventually.of_forall fun x => hb (f x))
  obtain ⟨c, hc⟩ := ht _ (rigid_of_tendstoInMeasure hm hφ hb hg)
  have he : ∀ᵐ x ∂X.μ, φ (f x) = c := by
    change Lp.const 2 X.μ c = hg.toLp _ at hc
    exact hg.coeFn_toLp.symm.trans (hc ▸ Lp.coeFn_const 2 X.μ c)
  obtain ⟨x, hx⟩ := he.exists
  refine ⟨f x, Lp.ext ?_⟩
  filter_upwards [he, Lp.coeFn_const 1 X.μ (f x)] with y hy hconst
  exact (hinj (hy.trans hx.symm)).trans hconst.symm

end RigidProducts
