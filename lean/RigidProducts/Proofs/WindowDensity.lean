-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {ι : Type} {X : ι → Extension B}

namespace WindowTower

variable {p : Product X} (t : WindowTower p)

/-- An event determined, up to a null set, by stage k. -/
private def AtStage (k : ℕ) (s : Set p.total.X.Ω) : Prop :=
  ∃ D, MeasurableSet D ∧ (t.stage k).project.π ⁻¹' D =ᵐ[p.total.X.μ] s

private theorem indicator_mem_range {Y Z : System} (q : Factor Y Z)
    {D : Set Z.Ω} (hD : MeasurableSet D) :
    indicatorConstLp 2 (hD.preimage q.law.measurable)
      (measure_ne_top Y.μ _) (1 : ℂ) ∈ Set.range q.pull :=
  ⟨indicatorConstLp 2 hD (measure_ne_top Z.μ _) (1 : ℂ), rfl⟩

/-- Nestedness of the L² ranges implies nestedness of the events. Recover
the event in the larger window as the level set of the lifted indicator. -/
private theorem atStage_mono {k l : ℕ} (hkl : k ≤ l) {s : Set p.total.X.Ω}
    (hs : t.AtStage k s) : t.AtStage l s := by
  obtain ⟨D, hD, hDs⟩ := hs
  obtain ⟨g, hg⟩ := t.nested hkl (indicator_mem_range (t.stage k).project hD)
  refine ⟨g ⁻¹' {1}, (measurableSet_singleton _).preimage (Lp.stronglyMeasurable g).measurable,
    EventuallyEqSet.trans ?_ hDs⟩
  have h : ⇑((t.stage l).project.pull g) =ᵐ[p.total.X.μ]
      ((t.stage k).project.π ⁻¹' D).indicator (fun _ => (1 : ℂ)) := by
    rw [hg]
    exact indicatorConstLp_coeFn
  filter_upwards [h, Lp.coeFn_compMeasurePreserving g (t.stage l).project.law] with x hx hx'
  change g ((t.stage l).project.π x) = 1 ↔ x ∈ (t.stage k).project.π ⁻¹' D
  rw [show g ((t.stage l).project.π x) = _ from hx'.symm.trans hx]
  by_cases hmem : x ∈ (t.stage k).project.π ⁻¹' D <;> simp [hmem]

private theorem atStage_univ (k : ℕ) : t.AtStage k Set.univ :=
  ⟨Set.univ, MeasurableSet.univ, .rfl⟩

private theorem atStage_coord (i : ι) {s : Set (X i).X.Ω} (hs : MeasurableSet s) :
    ∃ k, t.AtStage k ((p.coord i).π ⁻¹' s) := by
  obtain ⟨k, j, rfl⟩ := t.covers i
  exact ⟨k, ((t.stage k).small.coord j).π ⁻¹' s,
    hs.preimage ((t.stage k).small.coord j).law.measurable,
    ((t.stage k).coordinates j).preimage s⟩

private theorem atStage_inter {s u : Set p.total.X.Ω}
    (hs : ∃ k, t.AtStage k s) (hu : ∃ k, t.AtStage k u) :
    ∃ k, t.AtStage k (s ∩ u) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hu
  obtain ⟨D, hD, hDs⟩ := t.atStage_mono (le_max_left k l) hk
  obtain ⟨E, hE, hEu⟩ := t.atStage_mono (le_max_right k l) hl
  exact ⟨max k l, D ∩ E, hD.inter hE, hDs.inter hEu⟩

private theorem atStage_rectangle (s : Finset ι) (D : ∀ i, Set (X i).X.Ω)
    (hD : ∀ i, MeasurableSet (D i)) :
    ∃ k, t.AtStage k ((fun x i => (p.coord i).π x) ⁻¹' (s : Set ι).pi D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.empty_pi, Set.preimage_univ]
    exact ⟨0, t.atStage_univ 0⟩
  | insert i s _ ih =>
    rw [Finset.coe_insert, Set.insert_pi, Set.preimage_inter]
    exact t.atStage_inter (t.atStage_coord i (hD i)) ih

/-- An orthogonal vector integrates to zero over every stage event. -/
private theorem integral_atStage {f : p.total.X.H}
    (hf : ∀ k, ∀ v ∈ Set.range (t.stage k).project.pull, ⟪v, f⟫_ℂ = 0)
    {k : ℕ} {s : Set p.total.X.Ω} (hs : t.AtStage k s) :
    ∫ x in s, f x ∂p.total.X.μ = 0 := by
  obtain ⟨D, hD, hDs⟩ := hs
  rw [← setIntegral_congr_set hDs,
    ← L2.inner_indicatorConstLp_one (hD.preimage (t.stage k).project.law.measurable)
      (measure_ne_top _ _) f]
  exact hf k _ (indicator_mem_range _ hD)

/-- The cylinder π-system detects every vector because the joint coordinate
map has a measurable left inverse almost everywhere. -/
private theorem eq_zero_of_orthogonal (f : p.total.X.H)
    (hf : ∀ k, ∀ v ∈ Set.range (t.stage k).project.pull, ⟪v, f⟫_ℂ = 0) : f = 0 := by
  let F : p.total.X.Ω → ∀ i, (X i).X.Ω := fun x i => (p.coord i).π x
  have hF : Measurable F := Measurable.of_eval fun i => (p.coord i).law.measurable
  have hi : Integrable f p.total.X.μ := (Lp.memLp f).integrable (by norm_num)
  have h0 : ∫ x, f x ∂p.total.X.μ = 0 := by
    rw [← setIntegral_univ]
    exact t.integral_atStage hf (t.atStage_univ 0)
  have hprod : ∀ S, MeasurableSet S → ∫ x in F ⁻¹' S, f x ∂p.total.X.μ = 0 := by
    refine MeasurableSpace.induction_on_inter
      (C := fun S _ => ∫ x in F ⁻¹' S, f x ∂p.total.X.μ = 0)
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
      ?_ ?_ ?_ ?_
    · rw [Set.preimage_empty, setIntegral_empty]
    · rintro _ ⟨s, D, hD, rfl⟩
      obtain ⟨k, hk⟩ := t.atStage_rectangle s D (fun i => hD i (Set.mem_univ _))
      exact t.integral_atStage hf hk
    · intro S hS ih
      rw [Set.preimage_compl, setIntegral_compl (hS.preimage hF) hi, ih, h0, sub_zero]
    · intro S hdisj hm ih
      rw [Set.preimage_iUnion, integral_iUnion (fun i => (hm i).preimage hF)
        (fun i j hij => (hdisj hij).preimage F) hi.integrableOn]
      simp only [ih, tsum_zero]
  obtain ⟨r, hr, hrec⟩ := p.generates
  apply Lp.ext
  refine EventuallyEq.trans (hi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_)
    (Lp.coeFn_zero _ _ _).symm
  intro A hA _
  have he : F ⁻¹' (r ⁻¹' A) =ᵐ[p.total.X.μ] A :=
    (show r ∘ F =ᵐ[p.total.X.μ] id from hrec).preimage A
  exact (setIntegral_congr_set he.symm).trans (hprod _ (hA.preimage hr))

/-- The finite-window pullbacks are dense in the total L² space. -/
theorem dense : Dense (⋃ k, Set.range (t.stage k).project.pull) := by
  let M (k : ℕ) := LinearMap.range (t.stage k).project.pull.toLinearMap
  have hM : Monotone M := fun _ _ h => t.nested h
  change Dense (⋃ k, (M k : Set p.total.X.H))
  rw [← Submodule.coe_iSup_of_directed M hM.directed_le,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  exact t.eq_zero_of_orthogonal f fun k v hv => hf v (le_iSup M k hv)

/-- Supply the density field of a window chain from coordinate coverage. -/
def toWindowChain : WindowChain p where
  stage := t.stage
  nested := t.nested
  dense := t.dense

end WindowTower

end RigidProducts
