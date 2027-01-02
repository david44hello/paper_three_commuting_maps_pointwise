-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.CircleShift
public import RigidProducts.Proofs.Identity

@[expose] public section

/-!
# An ergodic relative product of mildly mixing systems that fails mild mixing

The two skew systems share a path of Haar increments. Their initial circle values
are conditionally independent given that path. Subtracting the circle coordinates
cancels each increment, leaving a rotation by the difference of the drifts.
-/

noncomputable section

open Filter MeasureTheory

namespace RigidProducts
namespace SharpExample

open CircleShift Skew

/-- Undo the base step before subtracting the increment from the circle coordinate. -/
def skewStep {α : Type} [MeasurableSpace α] (T : α ≃ᵐ α)
    (d : α → UnitAddCircle) (hd : Measurable d) (c : UnitAddCircle) :
    α × UnitAddCircle ≃ᵐ α × UnitAddCircle where
  toFun x := (T x.1, x.2 + d x.1 + c)
  invFun y := (T.symm y.1, y.2 - c - d (T.symm y.1))
  left_inv x := by simp
  right_inv y := by simp
  measurable_toFun := (T.measurable.comp measurable_fst).prodMk
    ((measurable_snd.add (hd.comp measurable_fst)).add measurable_const)
  measurable_invFun := (T.symm.measurable.comp measurable_fst).prodMk
    ((measurable_snd.sub measurable_const).sub (hd.comp (T.symm.measurable.comp measurable_fst)))

/-- The circle extension with drift `c`. -/
abbrev skewSystem (c : UnitAddCircle) : System where
  Ω := Skew.Extension
  standard := StandardBorelSpace.prod
  μ := extensionLaw
  T := skewStep B.T (fun b => b 0) (measurable_pi_apply 0) c
  preserves := measurePreserving_skew c

/-- Both circle coordinates see the same increment. Only the second has drift `a`. -/
abbrev relativeSystem (a : UnitAddCircle) : System where
  Ω := Relative
  standard := by
    have : StandardBorelSpace Skew.Extension := StandardBorelSpace.prod
    exact StandardBorelSpace.prod
  μ := relativeLaw
  T := skewStep (skewSystem 0).T (fun x => x.1 0) ((measurable_pi_apply 0).comp measurable_fst) a
  preserves := measurePreserving_relative a

/-- Disintegrate a product parametrization by fixing the path and sampling the fibre. -/
def overBase {K : Type} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {X : System} (p : Factor X B) (f : Base × K → X.Ω)
    (hf : MeasurePreserving f (baseLaw.prod ν) X.μ) (hp : ∀ x, p.π (f x) = x.1) :
    RigidProducts.Extension B where
  X := X
  base := p
  law b := ν.map (f ∘ Prod.mk b)
  measurable A hA := by
    simp_rw [Measure.map_apply (hf.measurable.comp measurable_prodMk_left) hA]
    exact measurable_measure_prodMk_left (hf.measurable hA)
  disintegration A D hA hD := by
    have hpre : f ⁻¹' (p.π ⁻¹' D) = D ×ˢ Set.univ := by
      ext x
      simp [hp]
    change X.μ (A ∩ p.π ⁻¹' D) = ∫⁻ b in D, ν.map (f ∘ Prod.mk b) A ∂baseLaw
    rw [← hf.measure_preimage (hA.inter (p.law.measurable hD)).nullMeasurableSet,
      Set.preimage_inter, hpre, ← Measure.restrict_apply (hf.measurable hA),
      ← Measure.restrict_prod_eq_prod_univ, Measure.prod_apply (hf.measurable hA)]
    exact lintegral_congr fun b =>
      (Measure.map_apply (hf.measurable.comp measurable_prodMk_left) hA).symm

/-- Conditional on the path, the initial circle coordinate is Haar distributed. -/
def coordinate (c : UnitAddCircle) : RigidProducts.Extension B :=
  overBase haar (X := skewSystem c) ⟨Prod.fst, measurePreserving_fst, .rfl⟩
    id (MeasurePreserving.id extensionLaw) (fun _ => rfl)

/-- The path is an invertible coding of the skew system by the Bernoulli shift. -/
def coding (c : UnitAddCircle) : Factor (skewSystem c) B where
  π := pathEquiv c
  law := measurePreserving_path c
  intertwines := Eventually.of_forall (path_skew c)

theorem coordinate_mild (c : UnitAddCircle) : Mild (coordinate c).X := by
  intro n hn f hf
  obtain ⟨g, rfl⟩ := (coding c).pull_surjective_of_recovery (pathEquiv c).symm
    (pathEquiv c).symm.measurable (Eventually.of_forall (pathEquiv c).symm_apply_apply) f
  exact ((coding c).pull_const_iff g).mpr
    (CircleShift.mild n hn g (((coding c).pull_rigid_iff n g).mp hf))

/-- Reassociate the product measure to sample the two initial values at a fixed path. -/
def total (a : UnitAddCircle) : RigidProducts.Extension B :=
  overBase (haar.prod haar) (X := relativeSystem a)
    ⟨fun x => x.1.1, measurePreserving_fst.comp relative_marginals.1, .rfl⟩
    MeasurableEquiv.prodAssoc.symm
    ((measurePreserving_prodAssoc baseLaw haar haar).symm MeasurableEquiv.prodAssoc)
    (fun _ => rfl)

theorem joint_law (b : Base) :
    ((haar.prod haar).map (fun uv => ((b, uv.1), uv.2))).map
        (fun x : Relative => (x.1, second x)) =
      (haar.map (Prod.mk b)).prod (haar.map (Prod.mk b)) := by
  have hf : Measurable (fun uv : UnitAddCircle × UnitAddCircle => ((b, uv.1), uv.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hg : Measurable (fun x : Relative => (x.1, second x)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.map_map hg hf, Measure.map_prod_map haar haar measurable_prodMk_left
    measurable_prodMk_left]
  rfl

/-- Relatively independent coordinates recover the triple by keeping the first
coordinate and the circle value of the second. -/
def pair (a : UnitAddCircle) : Pair (coordinate 0) (coordinate a) where
  total := total a
  left := ⟨Prod.fst, relative_marginals.1, Eventually.of_forall (relative_fst a)⟩
  right := ⟨second, relative_marginals.2, Eventually.of_forall (relative_second a)⟩
  left_base := .rfl
  right_base := .rfl
  joint := Eventually.of_forall joint_law
  generates := ⟨fun xy => (xy.1, xy.2.2), measurable_fst.prodMk
    (measurable_snd.comp measurable_snd), Eventually.of_forall fun _ => rfl⟩

private theorem iterate_U (X : System) (k : ℕ) (g : X.H) :
    (X.U ^ k) g = Lp.compMeasurePreserving (X.T^[k]) (X.preserves.iterate k) g := by
  induction k with
  | zero => exact (Lp.compMeasurePreserving_id_apply g).symm
  | succ k ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih]
    exact (Lp.compMeasurePreserving_comp_apply g (X.preserves.iterate k) X.preserves).symm

/-- The character of the fibre difference returns along a strictly increasing
sequence, yet it is not almost everywhere constant. -/
theorem relative_not_mild (a : UnitAddCircle) : ¬ Mild (relativeSystem a) := by
  intro hm
  obtain ⟨r, hr, hlim⟩ := rigid_eigenvector a
  have hrigid : Rigid (relativeSystem a) r eigenvector :=
    hlim.congr' (Eventually.of_forall fun j =>
      (iterate_U (relativeSystem a) (r j) eigenvector).symm)
  obtain ⟨z, hz⟩ := hm r hr.tendsto_atTop eigenvector hrigid
  apply eigenvector_nonconstant z
  rw [← hz]
  exact Lp.coeFn_const 2 relativeLaw z

end SharpExample

/-- Two mildly mixing extensions can have an ergodic relatively independent
product which fails to be mildly mixing. -/
theorem ergodic_not_mild :
    ∃ (B : System) (X Y : Extension B) (p : Pair X Y),
      Mild X.X ∧ Mild Y.X ∧ Ergodic p.total.X.T p.total.X.μ ∧ ¬ Mild p.total.X := by
  let a : UnitAddCircle := Real.sqrt 2
  exact ⟨CircleShift.B, SharpExample.coordinate 0, SharpExample.coordinate a,
    SharpExample.pair a, SharpExample.coordinate_mild 0, SharpExample.coordinate_mild a,
    (Skew.relative_ergodic_iff_irrational _).mpr irrational_sqrt_two,
    SharpExample.relative_not_mild a⟩

end RigidProducts
