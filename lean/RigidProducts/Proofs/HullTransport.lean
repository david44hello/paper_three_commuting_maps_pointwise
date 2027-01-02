-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.SectionViews
public import RigidProducts.Proofs.ProductRank

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

/-- Transport the field as in `View.Fits.map_of_fibrewise`. Injectivity on
almost every fibre and invertibility on the base give the converse inclusion. -/
private theorem full_map_pullback (D : Kernels s)
    (U : X.X.H ≃ₗᵢ[ℂ] X.X.H) (T : X.X.Ω ≃ᵐ X.X.Ω) (R : B.Ω ≃ᵐ B.Ω)
    (hR : MeasurePreserving R B.μ B.μ)
    (hT : ∀ᵐ b ∂B.μ, MeasurePreserving T (X.law b) (X.law (R b)))
    (hU : ∀ f : X.X.H, U f =ᵐ[X.X.μ] f ∘ T) :
    ∀ N d, D.sec.Full N d → D.sec.Full (N.map U.toLinearEquiv.toLinearMap) d := by
  classical
  rintro N d ⟨S, hdim, hmem⟩
  rw [← D.sec_law] at hT
  let F (b : B.Ω) : Lp ℂ 2 (D.sec.ν (R b)) →ₗ[ℂ] Lp ℂ 2 (D.sec.ν b) :=
    if hb : MeasurePreserving T (D.sec.ν b) (D.sec.ν (R b)) then
      (Lp.compMeasurePreservingₗᵢ ℂ T hb).toLinearMap
    else 0
  refine ⟨fun b => (S (R b)).map (F b), ?_, ?_⟩
  · filter_upwards [hR.quasiMeasurePreserving.ae hdim] with b hb
    let : FiniteDimensional ℂ (S (R b)) := hb.1
    exact ⟨inferInstance, (Submodule.finrank_map_le (F b) (S (R b))).trans hb.2⟩
  · intro g
    obtain ⟨f, rfl⟩ := U.surjective g
    have hpre : (∀ᵐ b ∂B.μ, D.sec.part (R b) f ∈ S (R b)) ↔
        ∀ᵐ b ∂B.μ, D.sec.part b f ∈ S b := by
      constructor
      · intro h
        filter_upwards [(hR.symm R).quasiMeasurePreserving.ae h] with b hb
        rwa [R.apply_symm_apply] at hb
      · exact fun h => hR.quasiMeasurePreserving.ae h
    have hmap : U f ∈ N.map U.toLinearEquiv.toLinearMap ↔ f ∈ N :=
      U.injective.mem_set_image
    rw [hmap, hmem, ← hpre]
    have hu := X.ae_law (hU f)
    rw [← D.sec_law] at hu
    apply Filter.eventually_congr
    filter_upwards [hT, D.sec.represent (U f), hu,
      hR.quasiMeasurePreserving.ae (D.sec.represent f)] with b hb hg ht hf
    let e : Lp ℂ 2 (D.sec.ν (R b)) →ₗᵢ[ℂ] Lp ℂ 2 (D.sec.ν b) :=
      Lp.compMeasurePreservingₗᵢ ℂ T hb
    have he : D.sec.part b (U f) = e.toLinearMap (D.sec.part (R b) f) := by
      apply Lp.ext
      exact (hg.trans ht).trans ((Lp.coeFn_compMeasurePreserving _ hb).trans
        (hb.quasiMeasurePreserving.ae_eq_comp hf)).symm
    rw [show F b = e.toLinearMap from dite_eq_left hb, he]
    exact e.injective.mem_set_image.symm

/-- Pulling a full field back by the dynamics preserves its rank bound. -/
theorem Kernels.hull_forward (D : Kernels s) :
    ∀ N d, D.sec.Full N d →
      D.sec.Full (N.map X.X.U.toLinearEquiv.toLinearMap) d :=
  full_map_pullback D X.X.U X.X.T B.T B.preserves X.law_preserving
    (fun f => Lp.coeFn_compMeasurePreserving f X.X.preserves)

/-- The inverse dynamics transports the same conditional laws in reverse. -/
theorem Kernels.hull_inverse (D : Kernels s) :
    ∀ N d, D.sec.Full N d →
      D.sec.Full (N.map X.X.U.symm.toLinearEquiv.toLinearMap) d := by
  refine full_map_pullback D X.X.U.symm X.X.T.symm B.T.symm (B.preserves.symm B.T) ?_ ?_
  · filter_upwards [(B.preserves.symm B.T).quasiMeasurePreserving.ae X.law_preserving]
      with b hb
    simpa only [MeasurableEquiv.apply_symm_apply] using hb.symm X.X.T
  · intro f
    have h : X.X.U (X.X.U.symm f) =ᵐ[X.X.μ] X.X.U.symm f ∘ X.X.T :=
      Lp.coeFn_compMeasurePreserving (X.X.U.symm f) X.X.preserves
    rw [X.X.U.apply_symm_apply] at h
    simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using
      (X.X.preserves.symm X.X.T).quasiMeasurePreserving.ae_eq_comp h.symm

end RigidProducts
