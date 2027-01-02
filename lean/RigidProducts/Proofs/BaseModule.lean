-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Subspaces
public import RigidProducts.Proofs.SectionViews
public import RigidProducts.Proofs.Pull
public import RigidProducts.Proofs.BaseTensor

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts

variable {B : System}

/-- The pushforward of the conditional law is the point mass at the base point. -/
theorem Extension.ae_base_fibre (X : Extension B) :
    ∀ᵐ b ∂B.μ, ∀ᵐ x ∂X.law b, X.base.π x = b := by
  let κ : Kernel B.Ω X.X.Ω := ⟨X.law, X.measurable_law⟩
  let : IsMarkovKernel κ := ⟨X.prob⟩
  have h : κ.map X.base.π =ᵐ[B.μ] Kernel.id := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro D A hD hA
    rw [Measure.compProd_apply_prod hD hA, Measure.compProd_apply_prod hD hA]
    simp_rw [Kernel.map_apply' _ X.base.law.measurable _ hA, Kernel.id_apply]
    change (∫⁻ b in D, X.law b (X.base.π ⁻¹' A) ∂B.μ) =
      ∫⁻ b in D, B.idExtension.law b A ∂B.μ
    rw [← X.disintegration _ _ (X.base.law.measurable hA) hD,
      ← B.idExtension.disintegration _ _ hA hD, ← Set.preimage_inter]
    exact X.base.law.measure_preimage (hA.inter hD).nullMeasurableSet
  filter_upwards [h] with b hb
  rw [Kernel.map_apply _ X.base.law.measurable, Kernel.id_apply] at hb
  apply ae_of_ae_map (μ := κ b) X.base.law.measurable.aemeasurable (p := fun y => y = b)
  rw [hb]
  simp

/-- The base pullback intertwines the two invertible dynamics. -/
theorem base_stable (X : Extension B) : Stable X.X (BaseSpace X) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨B.U g, X.base.pull_U g⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨u, rfl⟩ := B.U.surjective g
    exact ⟨X.base.pull u, ⟨u, rfl⟩, (X.base.pull_U u).symm⟩

private theorem ae_of_ae_law (X : Extension B) {p : X.X.Ω → Prop}
    (hp : MeasurableSet {x | p x}) (h : ∀ᵐ b ∂B.μ, ∀ᵐ x ∂X.law b, p x) :
    ∀ᵐ x ∂X.X.μ, p x := by
  have hn : MeasurableSet {x | ¬p x} := hp.compl
  rw [ae_iff, ← X.bind_law, Measure.bind_apply hn X.measurable_law.aemeasurable]
  exact (lintegral_eq_zero_iff (X.measurable _ hn)).mpr (h.mono fun _ hb => ae_iff.mp hb)

/-- Fibrewise constants are precisely pullbacks. Integrating the representative
on each fibre gives a measurable choice of the constant. -/
theorem mem_baseSpace_iff (X : Extension B) (f : X.X.H) :
    f ∈ BaseSpace X ↔ ∀ᵐ b ∂B.μ, ∃ c : ℂ, ∀ᵐ x ∂X.law b, f x = c := by
  constructor
  · rintro ⟨g, rfl⟩
    filter_upwards [X.ae_law (Lp.coeFn_compMeasurePreserving g X.base.law),
      X.ae_base_fibre] with b hg hb
    refine ⟨g b, ?_⟩
    filter_upwards [hg, hb] with x hx hbx
    exact hx.trans (congrArg g hbx)
  intro hf
  let g : B.Ω → ℂ := fun b => ∫ x, f x ∂X.law b
  have hg : StronglyMeasurable g := by
    let κ : Kernel B.Ω X.X.Ω := ⟨X.law, X.measurable_law⟩
    exact (Lp.stronglyMeasurable f).integral_kernel (κ := κ)
  have he : f =ᵐ[X.X.μ] g ∘ X.base.π := by
    have hm := measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable
      (hg.measurable.comp X.base.law.measurable)
    apply ae_of_ae_law X hm
    filter_upwards [hf, X.ae_base_fibre] with b hc hb
    obtain ⟨c, hc⟩ := hc
    have hgc : g b = c := by
      change (∫ x, f x ∂X.law b) = c
      rw [integral_congr_ae (show f =ᵐ[X.law b] fun _ => c from hc)]
      simp
    filter_upwards [hc, hb] with x hx hbx
    exact hx.trans ((congrArg g hbx).trans hgc).symm
  have h₂ : MemLp g 2 B.μ := by
    rw [← X.base.law.map_eq]
    exact (memLp_map_measure_iff hg.aestronglyMeasurable X.base.law.aemeasurable).mpr
      ((memLp_congr_ae he).mp (Lp.memLp f))
  refine ⟨h₂.toLp g, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (h₂.toLp g) X.base.law).trans
    ((X.base.law.quasiMeasurePreserving.ae_eq_comp h₂.coeFn_toLp).trans he.symm)

/-- The base is the full invariant module of the constant lines on the fibres. -/
theorem base_finiteModule (X : Extension B) (V : View B X.X) (hν : V.ν = X.law) :
    V.FiniteModule (BaseSpace X) := by
  let : ∀ b, IsProbabilityMeasure (V.ν b) := by
    rw [hν]
    exact X.prob
  let C (b : B.Ω) : ℂ →ₗ[ℂ] Lp ℂ 2 (V.ν b) := Lp.constₗ 2 (V.ν b) ℂ
  refine ⟨base_stable X, 1, fun b => (C b).range, ?_, ?_⟩
  · exact Eventually.of_forall fun b =>
      ⟨inferInstance, (C b).finrank_range_le.trans_eq (Module.finrank_self ℂ)⟩
  intro f
  rw [mem_baseSpace_iff, ← hν]
  constructor
  · intro hf
    filter_upwards [hf, V.represent f] with b hc hp
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, Lp.ext ((Lp.coeFn_const 2 (V.ν b) c).trans (hp.trans hc).symm)⟩
  · intro hf
    filter_upwards [hf, V.represent f] with b hc hp
    obtain ⟨c, hc⟩ := hc
    rw [← hc] at hp
    exact ⟨c, hp.symm.trans (Lp.coeFn_const 2 (V.ν b) c)⟩

variable {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Under ergodicity of the relative square, the closed span of all finite
modules is exactly the base space. -/
theorem finiteModule_closedSpan_eq_base (A : OperatorLaws D) (L : ModuleLaws D)
    (he : ErgodicL2 s.total.X) :
    (Submodule.span ℂ {f : X.X.H | ∃ N, D.sec.FiniteModule N ∧ f ∈ N}).topologicalClosure =
      BaseSpace X := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (base_closed X)
    apply Submodule.span_le.mpr
    rintro f ⟨N, hn, hf⟩
    exact invariant_is_base A L he hn hf
  · refine le_trans ?_ (Submodule.le_topologicalClosure _)
    intro f hf
    exact Submodule.subset_span ⟨BaseSpace X, base_finiteModule X D.sec D.sec_law, hf⟩

end RigidProducts
