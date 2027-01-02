-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Complement

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts.Product

variable {B : System} {ι : Type} {X : ι → Extension B} (p : Product X)
  {m : ℕ} (e : Fin m ↪ ι)

/-- Read the chosen coordinates in their finite indexing. -/
private def readout (z : p.total.X.Ω) : ∀ j, (X (e j)).X.Ω :=
  fun j => (p.coord (e j)).π z

private theorem measurable_readout : Measurable (p.readout e) :=
  measurable_pi_iff.mpr fun j => (p.coord (e j)).law.measurable

private def readoutAction (X : ι → Extension B) (e : Fin m ↪ ι) :
    (∀ j, (X (e j)).X.Ω) ≃ᵐ (∀ j, (X (e j)).X.Ω) :=
  MeasurableEquiv.piCongrRight fun j => (X (e j)).X.T

private theorem readout_intertwines :
    p.readout e ∘ p.total.X.T =ᵐ[p.total.X.μ] readoutAction X e ∘ p.readout e := by
  filter_upwards [ae_all_iff.mpr fun j => (p.coord (e j)).intertwines] with z hz
  exact funext hz

/-- The unconditional law retains the dependence through the common base. -/
private def readoutSystem : System where
  Ω := ∀ j, (X (e j)).X.Ω
  μ := p.total.X.μ.map (p.readout e)
  T := readoutAction X e
  preserves := p.total.X.preserves_map_of_intertwines (p.measurable_readout e)
    (p.readout_intertwines e)

private def readoutFactor : Factor p.total.X (p.readoutSystem e) where
  π := p.readout e
  law := ⟨p.measurable_readout e, rfl⟩
  intertwines := p.readout_intertwines e

private def readoutCoord (j : Fin m) : Factor (p.readoutSystem e) (X (e j)).X where
  π := Function.eval j
  law := MeasurePreserving.map_of_comp (f := p.readout e) (g := Function.eval j)
    (p.coord (e j)).law (measurable_pi_apply j) (p.measurable_readout e)
  intertwines := .rfl

variable (hm : 0 < m)

/-- Coordinate zero defines the base map on the whole tuple space. -/
private def readoutBase : Factor (p.readoutSystem e) B where
  π := (X (e ⟨0, hm⟩)).base.π ∘ (p.readoutCoord e ⟨0, hm⟩).π
  law := (X (e ⟨0, hm⟩)).base.law.comp (p.readoutCoord e ⟨0, hm⟩).law
  intertwines := (p.readoutCoord e ⟨0, hm⟩).law.quasiMeasurePreserving.ae
    (X (e ⟨0, hm⟩)).base.intertwines

private theorem readout_base_comp :
    (p.readoutBase e hm).π ∘ (p.readoutFactor e).π =ᵐ[p.total.X.μ] p.total.base.π :=
  p.common (e ⟨0, hm⟩)

/-- Push each conditional law through exactly the same readout. -/
private def readoutExtension : Extension B where
  X := p.readoutSystem e
  base := p.readoutBase e hm
  law b := (p.total.law b).map (p.readoutFactor e).π
  prob b := by infer_instance
  measurable A hA := by
    have hf := (p.readoutFactor e).law.measurable
    simp_rw [Measure.map_apply hf hA]
    exact p.total.measurable _ (hA.preimage hf)
  disintegration A D hA hD := by
    have hf := (p.readoutFactor e).law.measurable
    have hb := (p.readoutBase e hm).law.measurable
    rw [← (p.readoutFactor e).law.map_eq, Measure.map_apply hf (hA.inter (hD.preimage hb)),
      Set.preimage_inter, Set.preimage_preimage]
    simp_rw [Measure.map_apply hf hA]
    rw [← p.total.disintegration _ _ (hA.preimage hf) hD]
    exact measure_congr (EventuallyEqSet.inter .rfl ((p.readout_base_comp e hm).preimage D))

private theorem readout_common (j : Fin m) :
    (X (e j)).base.π ∘ (p.readoutCoord e j).π =ᵐ[(p.readoutSystem e).μ]
      (p.readoutBase e hm).π := by
  apply (ae_map_iff (p.measurable_readout e).aemeasurable
    (measurableSet_eq_fun ((X (e j)).base.law.measurable.comp (p.readoutCoord e j).law.measurable)
      (p.readoutBase e hm).law.measurable)).mpr
  exact (p.common (e j)).trans (p.readout_base_comp e hm).symm

/-- Injectivity preserves conditional independence. Evaluation of the original
product measure identifies every marginal, including those in this window. -/
private theorem readout_joint :
    ∀ᵐ b ∂B.μ, (p.total.law b).map (p.readout e) =
      Measure.infinitePi (fun j => (X (e j)).law b) := by
  filter_upwards [p.ae_iIndepFun, p.joint] with b hi hb
  have hfull : MeasurePreserving (fun z i => (p.coord i).π z) (p.total.law b)
      (Measure.infinitePi fun i => (X i).law b) :=
    ⟨measurable_pi_iff.mpr fun i => (p.coord i).law.measurable, hb⟩
  have hmap := (hi.precomp e.injective).map_fun_eq_infinitePi_map
    (fun j => (p.coord (e j)).law.measurable)
  refine hmap.trans (congrArg Measure.infinitePi (funext fun j => ?_))
  exact ((measurePreserving_eval_infinitePi (fun i => (X i).law b) (e j)).comp hfull).map_eq

private def readoutProduct : Product (fun j => X (e j)) where
  total := p.readoutExtension e hm
  coord := p.readoutCoord e
  common := p.readout_common e hm
  joint := by
    filter_upwards [p.readout_joint e] with b hb
    change ((p.total.law b).map (p.readoutFactor e).π).map id = _
    rw [Measure.map_id]
    exact hb
  generates := ⟨id, measurable_id, Eventually.of_forall fun _ => rfl⟩

private def finiteWindow : Window p where
  m := m
  pos := hm
  idx := e
  small := p.readoutProduct e hm
  project := p.readoutFactor e
  base := p.readout_base_comp e hm
  coordinates _ := .rfl

/-- A measurable map computing one factor from another induces inclusion of
the pullback ranges. Both target measures are fixed by the original factors. -/
private theorem pull_range_of_comp {Y Z W : System} (q : Factor Y Z) (r : Factor Y W)
    (g : W.Ω → Z.Ω) (hg : Measurable g) (h : g ∘ r.π =ᵐ[Y.μ] q.π) :
    Set.range q.pull ⊆ Set.range r.pull := by
  have hpres : MeasurePreserving g W.μ Z.μ := by
    refine ⟨hg, ?_⟩
    rw [← r.law.map_eq, Measure.map_map hg r.law.measurable, Measure.map_congr h, q.law.map_eq]
  rintro _ ⟨f, rfl⟩
  refine ⟨Lp.compMeasurePreserving g hpres f, ?_⟩
  change Lp.compMeasurePreserving r.π r.law (Lp.compMeasurePreserving g hpres f) =
    Lp.compMeasurePreserving q.π q.law f
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Subtype.ext
  exact f.val.compMeasurePreserving_congr (hpres.comp r.law) q.law.measurable h

/-- Each index present in a window has a measurable evaluator with the right
dependent codomain, regardless of the order of the finite indexing. -/
private theorem readout_eval (i : ι) (hi : i ∈ Set.range e) :
    ∃ g : (p.readoutSystem e).Ω → (X i).X.Ω, Measurable g ∧
      ∀ z, g (p.readout e z) = (p.coord i).π z := by
  obtain ⟨j, rfl⟩ := hi
  exact ⟨(p.readoutCoord e j).π, (p.readoutCoord e j).law.measurable, fun _ => rfl⟩

private theorem readout_nested {n : ℕ} (d : Fin n ↪ ι) (h : Set.range e ⊆ Set.range d) :
    Set.range (p.readoutFactor e).pull ⊆ Set.range (p.readoutFactor d).pull := by
  choose g hg he using fun j => p.readout_eval d (e j) (h (Set.mem_range_self j))
  refine pull_range_of_comp _ _ (fun y j => g j y) (measurable_pi_iff.mpr hg) ?_
  exact Eventually.of_forall fun z => funext fun j => he j z

private def indices (s : Finset ι) : Fin s.card ↪ ι :=
  ⟨fun j => (s.equivFin.symm j).val, Subtype.val_injective.comp s.equivFin.symm.injective⟩

private theorem range_indices (s : Finset ι) : Set.range (indices s) = (s : Set ι) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact (s.equivFin.symm j).property
  · intro hi
    refine ⟨s.equivFin ⟨i, hi⟩, ?_⟩
    simp [indices]

/-- The nonempty initial segments of a surjective enumeration, with repeated
indices removed, give a nested tower covering every coordinate. -/
theorem windowTower [Countable ι] [Nonempty ι] : Nonempty (WindowTower p) := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat ι
  let s (k : ℕ) := (Finset.range (k + 1)).image a
  have hmem (k : ℕ) : a k ∈ s k :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
  have hpos (k : ℕ) : 0 < (s k).card := Finset.card_pos.mpr ⟨_, hmem k⟩
  refine ⟨⟨fun k => p.finiteWindow (indices (s k)) (hpos k), ?_, ?_⟩⟩
  · intro k l hkl
    apply p.readout_nested (indices (s k)) (indices (s l))
    rw [range_indices, range_indices]
    exact Finset.image_mono a (Finset.range_mono (Nat.succ_le_succ hkl))
  · intro i
    obtain ⟨k, rfl⟩ := ha i
    refine ⟨k, ?_⟩
    change a k ∈ Set.range (indices (s k))
    rw [range_indices]
    exact hmem k

end RigidProducts.Product
