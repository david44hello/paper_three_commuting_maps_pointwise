-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.HullLeast
public import RigidProducts.Proofs.SectionViews

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace RigidProducts

variable {B Y : System} {X : Extension B}

/-- The unitary from the fibre over `B.T b` to the fibre over `b`, given by
composition with the dynamics on the total space. -/
def View.fibrePullback (V : View B Y) (b : B.Ω)
    (hb : MeasurePreserving Y.T (V.ν b) (V.ν (B.T b))) :
    Lp ℂ 2 (V.ν (B.T b)) ≃ₗᵢ[ℂ] Lp ℂ 2 (V.ν b) :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ Y.T hb) (by
    intro f
    have hi := hb.symm Y.T
    refine ⟨Lp.compMeasurePreserving Y.T.symm hi f, ?_⟩
    change Lp.compMeasurePreserving Y.T hb
      (Lp.compMeasurePreserving Y.T.symm hi f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp)

/-- Full section space of a field of uniformly bounded finite dimension.
A single countable family in `M` spans the fibres almost everywhere, and
the dynamical pullback carries each successor fibre onto the current one
almost everywhere. -/
def View.MeasurableFiniteModule (V : View B Y) (M : Submodule ℂ Y.H) : Prop :=
  ∃ d : ℕ, ∃ S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b)),
    (∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d) ∧
    (∀ f, f ∈ M ↔ ∀ᵐ b ∂B.μ, V.part b f ∈ S b) ∧
    (∃ A : Set Y.H, A.Countable ∧ A ⊆ (M : Set Y.H) ∧
      ∀ᵐ b ∂B.μ, S b = Submodule.span ℂ (V.part b '' A)) ∧
    ∀ᵐ b ∂B.μ, ∃ hb : MeasurePreserving Y.T (V.ν b) (V.ν (B.T b)),
      (S (B.T b)).map (V.fibrePullback b hb).toLinearEquiv.toLinearMap = S b

/-- Disintegrating the identity for a global pullback gives the identity on
fibres, with an exceptional set that may depend on the section. -/
theorem View.part_U_ae (V : View B X.X) (hν : V.ν = X.law) (f : X.X.H) :
    ∀ᵐ b ∂B.μ, ∀ hb : MeasurePreserving X.X.T (V.ν b) (V.ν (B.T b)),
      V.part b (X.X.U f) = V.fibrePullback b hb (V.part (B.T b) f) := by
  have hu : ∀ᵐ b ∂B.μ, X.X.U f =ᵐ[V.ν b] f ∘ X.X.T := by
    rw [hν]
    exact X.ae_law (Lp.coeFn_compMeasurePreserving f X.X.preserves)
  filter_upwards [V.represent (X.X.U f), hu, B.preserves.quasiMeasurePreserving.ae
    (V.represent f)] with b hg ht hf
  intro hb
  apply Lp.ext
  exact (hg.trans ht).trans ((Lp.coeFn_compMeasurePreserving _ hb).trans
    (hb.quasiMeasurePreserving.ae_eq_comp hf)).symm

/-- It suffices to transport the countably many generators and their preimages.
Fullness puts their translates back in the same field. -/
private theorem map_span_ae {V : View B X.X} (hν : V.ν = X.law)
    {M : Submodule ℂ X.X.H} (hM : Stable X.X M)
    {A : Set X.X.H} (hc : A.Countable) (hA : A ⊆ (M : Set X.X.H))
    (S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b)))
    (hspan : ∀ b, S b = Submodule.span ℂ (V.part b '' A))
    (hmem : ∀ f ∈ M, ∀ᵐ b ∂B.μ, V.part b f ∈ S b) :
    ∀ᵐ b ∂B.μ, ∃ hb : MeasurePreserving X.X.T (V.ν b) (V.ν (B.T b)),
      (S (B.T b)).map (V.fibrePullback b hb).toLinearEquiv.toLinearMap = S b := by
  have hT := X.law_preserving
  rw [← hν] at hT
  have hgen : ∀ᵐ b ∂B.μ, ∀ f ∈ A, ∀ hb : MeasurePreserving X.X.T (V.ν b) (V.ν (B.T b)),
      V.fibrePullback b hb (V.part (B.T b) f) ∈ S b ∧
      V.part b f ∈ (S (B.T b)).map (V.fibrePullback b hb).toLinearEquiv.toLinearMap := by
    refine (ae_ball_iff hc).mpr fun f hf => ?_
    have hUf : X.X.U f ∈ M := hM.le ⟨f, hA hf, rfl⟩
    obtain ⟨g, hg, he⟩ : ∃ g ∈ M, X.X.U g = f := hM.ge (hA hf)
    filter_upwards [V.part_U_ae hν f, hmem _ hUf, V.part_U_ae hν g,
      B.preserves.quasiMeasurePreserving.ae (hmem g hg)] with b ef hfb eg hgb
    intro hb
    refine ⟨(ef hb) ▸ hfb, V.part (B.T b) g, hgb, ?_⟩
    rw [← he]
    exact (eg hb).symm
  filter_upwards [hT, hgen] with b hb h
  refine ⟨hb, le_antisymm ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap, hspan (B.T b)]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact (h f hf hb).1
  · rw [hspan b]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact (h f hf hb).2

/-- Shrink an arbitrary witnessing field to the spans of a countable dense
subset of the module. Closedness of its full section space recovers all of `M`. -/
theorem View.FiniteModule.measurableFiniteModule {V : View B X.X}
    {M : Submodule ℂ X.X.H} (h : V.FiniteModule M) (hν : V.ν = X.law) :
    V.MeasurableFiniteModule M := by
  obtain ⟨hM, d, T, hdim, hmem⟩ := h
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨A, hc, hA, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (M : Set X.X.H)
  let S (b : B.Ω) := Submodule.span ℂ (V.part b '' A)
  have hle : ∀ᵐ b ∂B.μ, S b ≤ T b := by
    have hAT : ∀ᵐ b ∂B.μ, ∀ f ∈ A, V.part b f ∈ T b :=
      (ae_ball_iff hc).mpr fun f hf => (hmem f).mp (hA hf)
    filter_upwards [hAT] with b hb
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact hb f hf
  have hrank : ∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d := by
    filter_upwards [hdim, hle] with b hb hsub
    let : FiniteDimensional ℂ (T b) := hb.1
    exact ⟨Submodule.finiteDimensional_of_le hsub, (Submodule.finrank_mono hsub).trans hb.2⟩
  have hclosed : IsClosed (V.fullSections S : Set X.X.H) := by
    apply V.isClosed_fullSections
    filter_upwards [hrank] with b hb
    let : FiniteDimensional ℂ (S b) := hb.1
    exact (S b).isClosed_of_finiteDimensional
  have hAS : A ⊆ (V.fullSections S : Set X.X.H) := by
    intro f hf
    exact View.mem_fullSections.mpr (Eventually.of_forall fun b =>
      Submodule.subset_span (Set.mem_image_of_mem (V.part b) hf))
  have hMS : M ≤ V.fullSections S := hdense.trans (closure_minimal hAS hclosed)
  refine ⟨d, S, hrank, ?_, ⟨A, hc, hA, Eventually.of_forall fun _ => rfl⟩,
    map_span_ae hν hM hc hA S (fun _ => rfl) (fun _ hf => View.mem_fullSections.mp (hMS hf))⟩
  intro f
  refine ⟨fun hf => View.mem_fullSections.mp (hMS hf), fun hf => (hmem f).mpr ?_⟩
  filter_upwards [hle, hf] with b hb hfb
  exact hb hfb

/-- Onto transport of the field implies stability of its full section space
in both directions. -/
theorem View.MeasurableFiniteModule.finiteModule {V : View B X.X}
    {M : Submodule ℂ X.X.H} (h : V.MeasurableFiniteModule M) (hν : V.ν = X.law) :
    V.FiniteModule M := by
  obtain ⟨d, S, hdim, hmem, -, hmap⟩ := h
  refine ⟨?_, d, S, hdim, hmem⟩
  unfold Stable
  ext g
  obtain ⟨f, rfl⟩ := X.X.U.surjective g
  have hU : X.X.U f ∈ M.map X.X.U.toLinearEquiv.toLinearMap ↔ f ∈ M :=
    X.X.U.injective.mem_set_image
  have hbase : (∀ᵐ b ∂B.μ, V.part (B.T b) f ∈ S (B.T b)) ↔ ∀ᵐ b ∂B.μ, V.part b f ∈ S b := by
    constructor
    · intro h
      filter_upwards [(B.preserves.symm B.T).quasiMeasurePreserving.ae h] with b hb
      rwa [B.T.apply_symm_apply] at hb
    · exact fun h => B.preserves.quasiMeasurePreserving.ae h
  rw [hU, hmem, hmem, ← hbase]
  apply Filter.eventually_congr
  filter_upwards [hmap, V.part_U_ae hν f] with b hb he
  obtain ⟨ht, htS⟩ := hb
  rw [he ht, ← htS]
  exact (V.fibrePullback b ht).injective.mem_set_image.symm

/-- A finite module over an extension is equivalently the full section space
of a countably generated, equivariant field of uniformly bounded dimension. -/
theorem View.finiteModule_iff_measurableFiniteModule (V : View B X.X)
    (hν : V.ν = X.law) (M : Submodule ℂ X.X.H) :
    V.FiniteModule M ↔ V.MeasurableFiniteModule M :=
  ⟨fun h => h.measurableFiniteModule hν, fun h => h.finiteModule hν⟩

end RigidProducts
