-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.BaseModule

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace RigidProducts

/-- An almost everywhere equivariant map transports the invariant measure. -/
theorem System.preserves_map_of_intertwines (Z : System) {Ω : Type} [MeasurableSpace Ω]
    {f : Z.Ω → Ω} {T : Ω ≃ᵐ Ω} (hf : Measurable f)
    (h : f ∘ Z.T =ᵐ[Z.μ] T ∘ f) :
    MeasurePreserving T (Z.μ.map f) (Z.μ.map f) := by
  refine ⟨T.measurable, ?_⟩
  rw [Measure.map_map T.measurable hf, Measure.map_congr h.symm,
    ← Measure.map_map hf Z.T.measurable, Z.preserves.map_eq]

namespace Product

variable {B : System} {ι : Type} {X : ι → Extension B} (p : Product X) (i : ι)

/-- The coordinate maps are jointly independent on almost every fibre. -/
theorem ae_iIndepFun :
    ∀ᵐ b ∂B.μ, iIndepFun (fun j => (p.coord j).π) (p.total.law b) := by
  filter_upwards [p.joint] with b hb
  have hm : MeasurePreserving (fun z j => (p.coord j).π z) (p.total.law b)
      (Measure.infinitePi fun j => (X j).law b) :=
    ⟨measurable_pi_iff.mpr fun j => (p.coord j).law.measurable, hb⟩
  have marginal (j : ι) : MeasurePreserving (p.coord j).π (p.total.law b) ((X j).law b) :=
    (measurePreserving_eval_infinitePi (fun k => (X k).law b) j).comp hm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => (marginal j).measurable)]
  exact hb.trans (congrArg Measure.infinitePi (funext fun j => (marginal j).map_eq.symm))

/-- All coordinates except the one at which we flatten. -/
def complementTuple (z : p.total.X.Ω) : ∀ j : {j // j ≠ i}, (X j.val).X.Ω :=
  fun j => (p.coord j.val).π z

theorem measurable_complementTuple : Measurable (p.complementTuple i) :=
  measurable_pi_iff.mpr fun j => (p.coord j.val).law.measurable

/-- A factor determined almost everywhere by the other coordinates is independent
of coordinate `i` under almost every conditional law. -/
theorem indepFun_of_complement {W : System} (q : Factor p.total.X W)
    (hq : ∃ h : (∀ j : {j // j ≠ i}, (X j.val).X.Ω) → W.Ω, Measurable h ∧
      q.π =ᵐ[p.total.X.μ] fun z => h fun j => (p.coord j.val).π z) :
    ∀ᵐ b ∂B.μ, IndepFun (p.coord i).π q.π (p.total.law b) := by
  obtain ⟨h, hh, he⟩ := hq
  filter_upwards [p.ae_iIndepFun, p.total.ae_law he] with b hb heq
  have hs := hb.indepFun_set {i} {j | j ≠ i} (by simp)
    (fun j => (p.coord j).law.measurable)
  exact (hs.comp (measurable_pi_apply (⟨i, rfl⟩ : ({i} : Set ι))) hh).congr .rfl
    (EventuallyEq.symm heq)

/-- Coordinatewise dynamics on the remaining tuple. -/
def complementAction (X : ι → Extension B) (i : ι) :
    (∀ j : {j // j ≠ i}, (X j.val).X.Ω) ≃ᵐ (∀ j : {j // j ≠ i}, (X j.val).X.Ω) :=
  MeasurableEquiv.piCongrRight fun j => (X j.val).X.T

variable [Fintype ι]

theorem complement_intertwines :
    p.complementTuple i ∘ p.total.X.T =ᵐ[p.total.X.μ]
      complementAction X i ∘ p.complementTuple i := by
  filter_upwards [ae_all_iff.mpr fun j => (p.coord j).intertwines] with z hz
  exact funext fun j => hz j.val

/-- The complementary product carries the actual marginal of the total law. -/
def complement : System where
  Ω := ∀ j : {j // j ≠ i}, (X j.val).X.Ω
  μ := p.total.X.μ.map (p.complementTuple i)
  T := complementAction X i
  preserves := p.total.X.preserves_map_of_intertwines (p.measurable_complementTuple i)
    (p.complement_intertwines i)

/-- Projection onto all other coordinates, with no assumption that any remain. -/
def complementFactor : Factor p.total.X (p.complement i) where
  π := p.complementTuple i
  law := ⟨p.measurable_complementTuple i, rfl⟩
  intertwines := p.complement_intertwines i

theorem complementFactor_π :
    (p.complementFactor i).π = fun z (j : {j // j ≠ i}) => (p.coord j.val).π z := rfl

/-- For a singleton family the empty tuple is measurably equivalent to `Unit`. -/
def complementEquivUnit [Subsingleton ι] : (p.complement i).Ω ≃ᵐ Unit := by
  letI : IsEmpty {j // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  exact MeasurableEquiv.ofUniqueOfUnique (∀ j : {j // j ≠ i}, (X j.val).X.Ω) Unit

/-- Independence of a coordinate and the entire complementary tuple over the base. -/
theorem indepFun_complement :
    ∀ᵐ b ∂B.μ, IndepFun (p.coord i).π (p.complementFactor i).π (p.total.law b) :=
  p.indepFun_of_complement i (p.complementFactor i) ⟨id, measurable_id, .rfl⟩

/-- The base and complementary tuple evolve simultaneously. -/
theorem complementWithBase_intertwines :
    (fun z => (p.total.base.π z, p.complementTuple i z)) ∘ p.total.X.T =ᵐ[p.total.X.μ]
      (B.T.prodCongr (complementAction X i)) ∘
        (fun z => (p.total.base.π z, p.complementTuple i z)) := by
  filter_upwards [p.total.base.intertwines, p.complement_intertwines i] with z hb hc
  exact Prod.ext hb hc

/-- Retain the base even when there are no remaining coordinates. The law is
the joint pushforward, so the dependence of the tuple on the base is preserved. -/
def complementWithBase : System where
  Ω := B.Ω × (∀ j : {j // j ≠ i}, (X j.val).X.Ω)
  μ := p.total.X.μ.map (fun z => (p.total.base.π z, p.complementTuple i z))
  T := B.T.prodCongr (complementAction X i)
  preserves := p.total.X.preserves_map_of_intertwines
    (p.total.base.law.measurable.prodMk (p.measurable_complementTuple i))
    (p.complementWithBase_intertwines i)

/-- Projection onto the common base together with the other coordinates. -/
def complementWithBaseFactor : Factor p.total.X (p.complementWithBase i) where
  π := fun z => (p.total.base.π z, p.complementTuple i z)
  law := ⟨p.total.base.law.measurable.prodMk (p.measurable_complementTuple i), rfl⟩
  intertwines := p.complementWithBase_intertwines i

theorem complementWithBaseFactor_π :
    (p.complementWithBaseFactor i).π =
      fun z => (p.total.base.π z, fun j : {j // j ≠ i} => (p.coord j.val).π z) := rfl

/-- The first projection makes the complementary system a system over `B`. -/
def complementBase : Factor (p.complementWithBase i) B where
  π := Prod.fst
  law := MeasurePreserving.map_of_comp
    (f := fun z => (p.total.base.π z, p.complementTuple i z)) (g := Prod.fst)
    p.total.base.law measurable_fst (p.complementWithBaseFactor i).law.measurable
  intertwines := .rfl

theorem complementBase_comp :
    (p.complementBase i).π ∘ (p.complementWithBaseFactor i).π = p.total.base.π := rfl

/-- In the singleton case projection onto the base is a measurable equivalence. -/
def complementWithBaseEquivBase [Subsingleton ι] : (p.complementWithBase i).Ω ≃ᵐ B.Ω :=
  ((MeasurableEquiv.refl B.Ω).prodCongr (p.complementEquivUnit i)).trans
    MeasurableEquiv.prodPUnit

theorem complementWithBaseEquivBase_apply [Subsingleton ι] (y : (p.complementWithBase i).Ω) :
    p.complementWithBaseEquivBase i y = (p.complementBase i).π y := rfl

/-- On the fibre over `b`, adding the base to the other coordinates just
adjoins the constant `b`, which preserves independence. -/
theorem indepFun_complementWithBase :
    ∀ᵐ b ∂B.μ, IndepFun (p.coord i).π (p.complementWithBaseFactor i).π (p.total.law b) := by
  filter_upwards [p.indepFun_complement i, p.total.ae_base_fibre] with b hi hb
  have hm : Measurable (fun y : (p.complement i).Ω => (b, y)) :=
    measurable_const.prodMk measurable_id
  refine (hi.comp measurable_id hm).congr .rfl ?_
  filter_upwards [hb] with z hz
  exact Prod.ext hz.symm rfl

/-- Conditional independence also holds for any measurable factor of the
base and the remaining coordinates, up to almost everywhere equality. -/
theorem indepFun_of_complementWithBase {W : System} (q : Factor p.total.X W)
    (hq : ∃ h : B.Ω × (∀ j : {j // j ≠ i}, (X j.val).X.Ω) → W.Ω, Measurable h ∧
      q.π =ᵐ[p.total.X.μ] fun z =>
        h (p.total.base.π z, fun j => (p.coord j.val).π z)) :
    ∀ᵐ b ∂B.μ, IndepFun (p.coord i).π q.π (p.total.law b) := by
  obtain ⟨h, hh, he⟩ := hq
  filter_upwards [p.indepFun_complementWithBase i, p.total.ae_law he] with b hi heq
  exact (hi.comp measurable_id hh).congr .rfl (EventuallyEq.symm heq)

end Product
end RigidProducts
