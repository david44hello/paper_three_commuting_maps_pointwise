-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Transport the witnessing spaces by the fibre maps over a change of base. -/
theorem View.Fits.map_of_fibrewise {Y : System} {V : View B Y}
    {M : Submodule ℂ Y.H} {d : ℕ} (h : V.Fits M d)
    (L : Y.H →ₗ[ℂ] Y.H) {T : B.Ω → B.Ω} (hT : MeasurePreserving T B.μ B.μ)
    (F : ∀ b, Lp ℂ 2 (V.ν (T b)) →ₗ[ℂ] Lp ℂ 2 (V.ν b))
    (hF : ∀ x : Y.H, ∀ᵐ b ∂B.μ, V.part b (L x) = F b (V.part (T b) x)) :
    V.Fits (M.map L) d := by
  obtain ⟨S, hdim, hmem⟩ := h
  refine ⟨fun b => (S (T b)).map (F b), ?_, ?_⟩
  · filter_upwards [hT.quasiMeasurePreserving.ae hdim] with b hb
    let : FiniteDimensional ℂ (S (T b)) := hb.1
    exact ⟨inferInstance, (Submodule.finrank_map_le (F b) (S (T b))).trans hb.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    filter_upwards [hF x, hT.quasiMeasurePreserving.ae (hmem x hx)] with b he hm
    exact ⟨_, hm, he.symm⟩

/-- Left multiplication maps the image of the projection fibre by fibre. -/
theorem PointAction.rank_mul (H : PointAction D) (A : OperatorLaws D) :
    ∀ P d, D.Proj P d → ∀ k, BoundedField D.hs k →
      D.sec.Fits (Image (D.op (D.right P k))) d := by
  intro P d hP k hk
  obtain ⟨F, hF⟩ := H.action k hk
  rw [(A.mul k P hk hP.1).2]
  have h := hP.2.2.2.map_of_fibrewise (D.op k).toLinearMap (MeasurePreserving.id B.μ)
    (fun b => (F b).toLinearMap) hF
  rw [← LinearMap.range_comp] at h
  exact h

/-- The representative of the global pullback agrees with composition on
almost every fibre, by disintegrating the global almost-everywhere equality. -/
private theorem pullback_ae (D : Kernels s) (x : X.X.H) :
    ∀ᵐ b ∂B.μ, X.X.U x =ᵐ[D.sec.ν b] x ∘ X.X.T := by
  rw [D.sec_law]
  have hm : Measurable X.law := Measure.measurable_of_measurable_coe _ X.measurable
  have hbind : B.μ.bind X.law = X.X.μ := by
    ext A hA
    rw [Measure.bind_apply hA hm.aemeasurable]
    simpa using (X.disintegration A Set.univ hA MeasurableSet.univ).symm
  apply Measure.ae_ae_of_ae_bind hm.aemeasurable
  rw [hbind]
  exact Lp.coeFn_compMeasurePreserving x X.X.preserves

/-- One step uses the pullback isometry from the fibre over `B.T b` to the
fibre over `b`. The zero map fills in the exceptional fibres. -/
private theorem translate_step (D : Kernels s)
    (hT : ∀ᵐ b ∂B.μ, MeasurePreserving X.X.T (X.law b) (X.law (B.T b)))
    {M : Submodule ℂ X.X.H} {d : ℕ} (h : D.sec.Fits M d) :
    D.sec.Fits (M.map X.X.U.toLinearEquiv.toLinearMap) d := by
  classical
  rw [← D.sec_law] at hT
  let F (b : B.Ω) : Lp ℂ 2 (D.sec.ν (B.T b)) →ₗ[ℂ] Lp ℂ 2 (D.sec.ν b) :=
    if hb : MeasurePreserving X.X.T (D.sec.ν b) (D.sec.ν (B.T b)) then
      (Lp.compMeasurePreservingₗᵢ ℂ X.X.T hb).toLinearMap
    else 0
  refine h.map_of_fibrewise _ B.preserves F ?_
  intro x
  filter_upwards [hT, D.sec.represent (X.X.U x), pullback_ae D x,
    B.preserves.quasiMeasurePreserving.ae (D.sec.represent x)] with b hb hg hu hx
  rw [show F b = (Lp.compMeasurePreservingₗᵢ ℂ X.X.T hb).toLinearMap from dite_eq_left hb]
  apply Lp.ext
  exact (hg.trans hu).trans ((Lp.coeFn_compMeasurePreserving _ hb).trans
    (hb.quasiMeasurePreserving.ae_eq_comp hx)).symm

/-- The conditional measure identity supplied by `Extension.law_preserving`
in SectionViews suffices for all nonnegative translates. -/
theorem Kernels.translate (D : Kernels s)
    (hT : ∀ᵐ b ∂B.μ, MeasurePreserving X.X.T (X.law b) (X.law (B.T b))) :
    ∀ M d (m : ℕ), D.sec.Fits M d →
      D.sec.Fits (M.map (X.X.U ^ m).toLinearEquiv.toLinearMap) d := by
  intro M d m h
  induction m with
  | zero =>
    rw [pow_zero]
    exact (Submodule.map_id M).symm ▸ h
  | succ m ih =>
    have hstep := translate_step D hT ih
    rw [← Submodule.map_comp] at hstep
    rw [pow_succ']
    exact hstep

end RigidProducts
