-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.SectionViews
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section
noncomputable section
open MeasureTheory MeasurableSpace Filter Topology
open scoped ENNReal

namespace RigidProducts

section
variable {Ω : Type} [m : MeasurableSpace Ω] [CountablyGenerated Ω]

private def setsOf (Ω : Type) [MeasurableSpace Ω] [CountablyGenerated Ω] : Set (Set Ω) :=
  generateSetAlgebra (countableGeneratingSet Ω)

private theorem setsOf_countable : (setsOf Ω).Countable :=
  countable_generateSetAlgebra countable_countableGeneratingSet

private theorem setsOf_dense (μ : Measure Ω) [IsFiniteMeasure μ] :
    μ.MeasureDense (setsOf Ω) := by
  refine Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ isSetAlgebra_generateSetAlgebra ?_
  refine le_antisymm ?_ (generateFrom_le fun s hs => ?_)
  · exact (generateFrom_countableGeneratingSet (α := Ω)).ge.trans
      (generateFrom_mono self_subset_generateSetAlgebra)
  · induction hs using generateSetAlgebra_induction with
    | base s hs => exact measurableSet_countableGeneratingSet hs
    | empty => exact MeasurableSet.empty
    | compl _ _ ih => exact ih.compl
    | union _ _ _ _ ih hk => exact ih.union hk

private def simpleFamily (μ : Measure Ω) [IsFiniteMeasure μ] (z : ℕ → ℂ)
    (l : List (setsOf Ω × ℕ)) : Lp ℂ 2 μ :=
  (l.map fun i => z i.2 •
    indicatorConstLp 2 ((setsOf_dense μ).measurable _ i.1.property) (measure_ne_top _ _) (1 : ℂ)).sum

private theorem simpleFamily_dense (μ : Measure Ω) [IsFiniteMeasure μ] (z : ℕ → ℂ)
    (hz : DenseRange z) : DenseRange (simpleFamily μ z) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let M : AddSubmonoid (Lp ℂ 2 μ) :=
    { carrier := Set.range (simpleFamily μ z)
      zero_mem' := ⟨[], rfl⟩
      add_mem' := by
        rintro _ _ ⟨l, rfl⟩ ⟨k, rfl⟩
        exact ⟨l ++ k, by simp [simpleFamily]⟩ }
  have hA := setsOf_dense μ
  have hconst (s : Set Ω) (hs : s ∈ setsOf Ω) (c : ℂ) :
      indicatorConstLp 2 (hA.measurable _ hs) (measure_ne_top μ s) c ∈ M.topologicalClosure := by
    let g := indicatorConstLp 2 (hA.measurable _ hs) (measure_ne_top μ s) (1 : ℂ)
    have he : indicatorConstLp 2 (hA.measurable _ hs) (measure_ne_top μ s) c = c • g := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c g, indicatorConstLp_coeFn (hs := hA.measurable _ hs)
        (hμs := measure_ne_top μ s) (p := 2) (c := c),
        indicatorConstLp_coeFn (hs := hA.measurable _ hs)
          (hμs := measure_ne_top μ s) (p := 2) (c := (1 : ℂ))] with x hx hc h1
      change g x = _ at h1
      simp only [hx, Pi.smul_apply, hc, h1, smul_eq_mul]
      by_cases h : x ∈ s <;> simp [h]
    rw [he]
    have hm : Set.MapsTo (fun t : ℂ => t • g) (Set.range z) (M : Set (Lp ℂ 2 μ)) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨[(⟨s, hs⟩, j)], by simp [simpleFamily, g]⟩
    exact hm.closure (by fun_prop) (hz c)
  intro f
  change f ∈ M.topologicalClosure
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (motive := fun f => f ∈ M.topologicalClosure) ?_ ?_ M.isClosed_topologicalClosure f
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hx := hA.indicatorConstLp_subset_closure 2 c ⟨s, hs, ne_of_lt hμ, rfl⟩
    exact closure_minimal (by rintro _ ⟨t, ht, _, rfl⟩; exact hconst t ht c)
      M.isClosed_topologicalClosure hx
  · exact fun _ _ _ _ _ hf hg => M.topologicalClosure.add_mem hf hg

end

/-- A single countable list of global sections is dense on almost every fibre.
The same generating algebra works for all the conditional probabilities. -/
theorem View.dense_parts {B : System} {X : Extension B} (V : View B X.X)
    (hν : V.ν = X.law) :
    ∃ F : ℕ → X.X.H, ∀ᵐ b ∂B.μ, DenseRange (fun j => V.part b (F j)) := by
  classical
  let z := TopologicalSpace.denseSeq ℂ
  have hz := TopologicalSpace.denseRange_denseSeq ℂ
  let I := setsOf X.X.Ω × ℕ
  have : Countable (setsOf X.X.Ω) := setsOf_countable.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (List I)
  have hprob (b) : IsProbabilityMeasure (V.ν b) := by rw [hν]; infer_instance
  have hi (i : I) : ∀ᵐ b ∂B.μ,
      V.part b (simpleFamily X.X.μ z [i]) = simpleFamily (V.ν b) z [i] := by
    let s := i.1.val
    have hs := (setsOf_dense X.X.μ).measurable _ i.1.property
    have hm := X.ae_law (indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top X.X.μ s)
      (p := 2) (c := (1 : ℂ)))
    rw [← hν] at hm
    let g := indicatorConstLp 2 hs (measure_ne_top X.X.μ s) (1 : ℂ)
    filter_upwards [hm, V.represent g, V.part_smul (z i.2) g] with b h1 h2 h3
    have hg : V.part b g = indicatorConstLp 2 hs (measure_ne_top (V.ν b) s) (1 : ℂ) :=
      Lp.ext ((h2.trans h1).trans (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top (V.ν b) s) (c := (1 : ℂ))).symm)
    simp only [simpleFamily, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact h3.trans (congrArg (z i.2 • ·) hg)
  have hall (l : List I) : ∀ᵐ b ∂B.μ,
      V.part b (simpleFamily X.X.μ z l) = simpleFamily (V.ν b) z l := by
    induction l with
    | nil =>
      filter_upwards [V.part_smul (0 : ℂ) 0] with b hb
      simpa [simpleFamily] using hb
    | cons i l ih =>
      filter_upwards [V.part_add (simpleFamily X.X.μ z [i]) (simpleFamily X.X.μ z l),
        hi i, ih] with b h h1 h2
      rw [h1,h2] at h
      simpa [simpleFamily] using h
  refine ⟨fun n => simpleFamily X.X.μ z (e n), ?_⟩
  filter_upwards [ae_all_iff.mpr hall] with b hb
  intro f
  apply closure_mono _ (simpleFamily_dense (V.ν b) z hz f)
  rintro _ ⟨l, rfl⟩
  obtain ⟨n, rfl⟩ := he l
  exact ⟨n, hb _⟩

end RigidProducts
