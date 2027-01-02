-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace RigidProducts

variable {B Y : System}

/-- All global sections whose values belong to the prescribed fibres almost everywhere. -/
def View.fullSections (V : View B Y) (S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b))) :
    Submodule ℂ Y.H where
  carrier := {f | ∀ᵐ b ∂B.μ, V.part b f ∈ S b}
  zero_mem' := by
    filter_upwards [V.part_smul (0 : ℂ) (0 : Y.H)] with b hb
    simp only [zero_smul] at hb
    rw [hb]
    exact (S b).zero_mem
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, V.part_add f g] with b hfb hgb hb
    rw [hb]
    exact (S b).add_mem hfb hgb
  smul_mem' := by
    intro z f hf
    filter_upwards [hf, V.part_smul z f] with b hfb hb
    rw [hb]
    exact (S b).smul_mem z hfb

theorem View.mem_fullSections {V : View B Y} {S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b))}
    {f : Y.H} : f ∈ V.fullSections S ↔ ∀ᵐ b ∂B.μ, V.part b f ∈ S b :=
  Iff.rfl

/-- An L² limit remains in the same field of closed subspaces, by taking a subsequence
along which the fibre norms of the errors tend to zero almost everywhere. -/
theorem View.isClosed_fullSections (V : View B Y) (S : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b)))
    (hS : ∀ᵐ b ∂B.μ, IsClosed (S b : Set (Lp ℂ 2 (V.ν b)))) :
    IsClosed (V.fullSections S : Set Y.H) := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨u, hu, huf⟩ := mem_closure_iff_seq_limit.mp hf
  have hsize : Tendsto (fun n => V.size (u n - f)) atTop (𝓝 (0 : B.H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [V.norm_size] using tendsto_iff_norm_sub_tendsto_zero.mp huf
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hsize).exists_seq_tendsto_ae
  have hdist (n : ℕ) : ∀ᵐ b ∂B.μ,
      ‖V.part b (u n) - V.part b f‖ = ‖V.size (u n - f) b‖ := by
    filter_upwards [V.part_add (u n - f) f, V.part_size (u n - f)] with b ha hs
    rw [sub_add_cancel] at ha
    rw [ha, add_sub_cancel_right, hs]
  have huS : ∀ᵐ b ∂B.μ, ∀ n, V.part b (u n) ∈ S b :=
    ae_all_iff.mpr fun n => View.mem_fullSections.mp (hu n)
  apply View.mem_fullSections.mpr
  filter_upwards [hS, hk, Lp.coeFn_zero ℂ 2 B.μ, ae_all_iff.mpr hdist, huS]
    with b hb hkb hzero hdb hub
  have hpart : Tendsto (fun n => V.part b (u (k n))) atTop (𝓝 (V.part b f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [hdb, hzero, Pi.zero_apply, norm_zero] using hkb.norm
  exact hb.mem_of_tendsto hpart (Eventually.of_forall fun n => hub (k n))

/-- Span the values of a countable dense subset of the given submodule. Each field
containing the submodule contains this span on a common conull set of its own. -/
theorem View.Fits.least {V : View B Y} {M : Submodule ℂ Y.H} {d : ℕ}
    (h : V.Fits M d) : ∃ N, IsLeast {P | M ≤ P ∧ V.Full P d} N := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨A, hcount, hAM, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (M : Set Y.H)
  let S (b : B.Ω) := Submodule.span ℂ (V.part b '' A)
  have hspan (T : ∀ b, Submodule ℂ (Lp ℂ 2 (V.ν b)))
      (hT : ∀ f ∈ M, ∀ᵐ b ∂B.μ, V.part b f ∈ T b) : ∀ᵐ b ∂B.μ, S b ≤ T b := by
    have hA : ∀ᵐ b ∂B.μ, ∀ f ∈ A, V.part b f ∈ T b :=
      (ae_ball_iff hcount).mpr fun f hf => hT f (hAM hf)
    filter_upwards [hA] with b hb
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact hb f hf
  obtain ⟨T, hdim, hmem⟩ := h
  have hrank : ∀ᵐ b ∂B.μ, FiniteDimensional ℂ (S b) ∧ Module.finrank ℂ (S b) ≤ d := by
    filter_upwards [hdim, hspan T hmem] with b hb hle
    have : FiniteDimensional ℂ (T b) := hb.1
    exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hb.2⟩
  refine ⟨V.fullSections S, ⟨?_, S, hrank, fun _ => View.mem_fullSections⟩, ?_⟩
  · have hclosed : IsClosed (V.fullSections S : Set Y.H) := by
      apply V.isClosed_fullSections
      filter_upwards [hrank] with b hb
      have : FiniteDimensional ℂ (S b) := hb.1
      exact (S b).isClosed_of_finiteDimensional
    have hAS : A ⊆ (V.fullSections S : Set Y.H) := by
      intro f hf
      exact View.mem_fullSections.mpr (Eventually.of_forall fun b =>
        Submodule.subset_span (Set.mem_image_of_mem (V.part b) hf))
    exact hdense.trans (closure_minimal hAS hclosed)
  · rintro P ⟨hMP, U, -, hU⟩ f hf
    apply (hU f).mpr
    filter_upwards [hspan U (fun g hg => (hU g).mp (hMP hg)), View.mem_fullSections.mp hf]
      with b hle hb
    exact hle hb

/-- The least full space for the section view of any kernel data. -/
theorem Kernels.least_full {X : Extension B} {s : Pair X X} (D : Kernels s) :
    ∀ M d, D.sec.Fits M d → ∃ N, IsLeast {P | M ≤ P ∧ D.sec.Full P d} N :=
  fun _ _ h => h.least

end RigidProducts
