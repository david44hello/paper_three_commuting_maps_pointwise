-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

/-!
# A joining of two Haar Bernoulli shifts with a prescribed factor

We sample a point of the given system independently of a two-sided Haar sequence.
Translating the sequence by the coded orbit preserves its law, and the difference
of the two sequences at time zero determines the sampled point.
-/

noncomputable section

namespace RigidProducts.Joining

open MeasureTheory Function

theorem shift_apply (x : Path) (n : ℤ) : shift x n = x (n + 1) := rfl

theorem shift_preserving : MeasurePreserving shift bernoulli bernoulli := by
  have h : MeasurePreserving shift.symm bernoulli bernoulli :=
    ⟨shift.symm.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : ℤ => haar) (Equiv.addRight 1)⟩
  exact h.symm shift.symm

/-- Translation by any fixed sequence preserves the full product measure. -/
theorem translate_preserving (b : Path) :
    MeasurePreserving (fun x : Path => x + b) bernoulli bernoulli := by
  have h (i : ℤ) : MeasurePreserving (· + b i) haar haar :=
    measurePreserving_add_right haar (b i)
  refine ⟨by fun_prop, ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℤ => haar)
    (f := fun i x => x + b i) (fun i => (h i).measurable)).trans
      (congrArg Measure.infinitePi (funext fun i => (h i).map_eq))

/-- A standard Borel model can be coded in the unit circle. -/
theorem exists_circle_embedding (Z : Type*) [MeasurableSpace Z] [StandardBorelSpace Z] :
    ∃ a : Z → UnitAddCircle, MeasurableEmbedding a := by
  have hu : ¬ Countable UnitAddCircle := by
    intro h
    have hz := (Set.countable_univ (α := UnitAddCircle)).measure_zero volume
    exact one_ne_zero (UnitAddCircle.measure_univ.symm.trans hz)
  have hr : ¬ Countable ℝ := fun _ => Cardinal.not_countable_real Set.countable_univ
  let e : ℝ ≃ᵐ UnitAddCircle := PolishSpace.measurableEquivOfNotCountable hr hu
  exact ⟨e ∘ embeddingReal Z, e.measurableEmbedding.comp (measurableEmbedding_embeddingReal Z)⟩

variable {Z : Type*} [MeasurableSpace Z]
variable (R : Z ≃ᵐ Z) (a : Z → UnitAddCircle)

/-- The integer orbit of the point, coded one coordinate at a time. -/
def code (z : Z) (n : ℤ) : UnitAddCircle :=
  a (((R.toEquiv : Equiv.Perm Z) ^ n) z)

theorem measurable_code (ha : Measurable a) : Measurable (code R a) := by
  refine measurable_pi_iff.mpr fun n => ha.comp ?_
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact R.measurable.iterate k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact R.symm.measurable.iterate (k + 1)

theorem code_zero (z : Z) : code R a z 0 = a z := by
  simp [code]

theorem code_shift : Semiconj (code R a) R shift := by
  intro z
  funext n
  simp [shift_apply, code, zpow_add]

/-- From the independent inputs `(z, x)`, output `(x, y)` with
`y n = x n + a (R^n z)`. -/
def pair (p : Z × Path) : Path × Path := (p.2, p.2 + code R a p.1)

theorem measurable_pair (ha : Measurable a) : Measurable (pair R a) :=
  measurable_snd.prodMk (measurable_snd.add ((measurable_code R a ha).comp measurable_fst))

/-- Shifting both outputs agrees pointwise with advancing both inputs. -/
theorem pair_shift :
    Semiconj (pair R a) (Prod.map R shift) (Prod.map shift shift) := by
  intro p
  change (shift p.2, shift p.2 + code R a (R p.1)) = (shift p.2, shift (p.2 + code R a p.1))
  rw [code_shift R a p.1]
  rfl

variable (ρ : Measure Z)

/-- The joining is the image of the independent product of the system and the shift. -/
def law : Measure (Path × Path) := (ρ.prod bernoulli).map (pair R a)

section JoiningLaw

variable [IsProbabilityMeasure ρ]

instance law_isProbabilityMeasure : IsProbabilityMeasure (law R a ρ) := by
  unfold law
  infer_instance

theorem law_shift (ha : Measurable a) (hR : MeasurePreserving R ρ ρ) :
    MeasurePreserving (Prod.map shift shift) (law R a ρ) (law R a ρ) :=
  ((measurable_pair R a ha).measurePreserving (ρ.prod bernoulli)).of_semiconj
    (hR.prod shift_preserving) (pair_shift R a)
    (shift.measurable.prodMap shift.measurable)

theorem fst_marginal (ha : Measurable a) :
    (law R a ρ).map Prod.fst = bernoulli := by
  unfold law
  rw [Measure.map_map measurable_fst (measurable_pair R a ha)]
  exact measurePreserving_snd.map_eq

/-- Holding the system point fixed leaves a translation of the independent Haar
sequence. Thus even the joint law of the system point and the second path is a product. -/
theorem translated_product (ha : Measurable a) :
    MeasurePreserving (fun p : Z × Path => (p.1, (pair R a p).2))
      (ρ.prod bernoulli) (ρ.prod bernoulli) :=
  (MeasurePreserving.id ρ).skew_product (g := fun z x => x + code R a z)
    (measurable_pair R a ha).snd
    (ae_of_all _ fun z => (translate_preserving (code R a z)).map_eq)

theorem snd_marginal (ha : Measurable a) :
    (law R a ρ).map Prod.snd = bernoulli := by
  unfold law
  rw [Measure.map_map measurable_snd (measurable_pair R a ha)]
  exact (measurePreserving_snd.comp (translated_product R a ρ ha)).map_eq

end JoiningLaw

theorem measurable_difference : Measurable difference := by
  unfold difference
  fun_prop

theorem difference_pair (p : Z × Path) : difference (pair R a p) = a p.1 := by
  change p.2 0 + code R a p.1 0 - p.2 0 = a p.1
  rw [code_zero, add_sub_cancel_left]

section Recovery

variable {a} [Nonempty Z] (ha : MeasurableEmbedding a)

/-- Decode the time-zero difference. The value off the image of the code is immaterial. -/
def recover : Path × Path → Z := ha.invFun ∘ difference

theorem measurable_recover : Measurable (recover ha) :=
  ha.measurable_invFun.comp measurable_difference

theorem recover_pair (p : Z × Path) : recover ha (pair R a p) = p.1 := by
  rw [recover, comp_apply, difference_pair, ha.leftInverse_invFun p.1]

theorem recover_preserving : MeasurePreserving (recover ha) (law R a ρ) ρ := by
  refine ⟨measurable_recover ha, ?_⟩
  unfold law
  rw [Measure.map_map (measurable_recover ha) (measurable_pair R a ha.measurable),
    show recover ha ∘ pair R a = Prod.fst from funext (recover_pair R ha)]
  exact measurePreserving_fst.map_eq

theorem recover_shift [StandardBorelSpace Z] :
    ∀ᵐ p ∂law R a ρ, recover ha (Prod.map shift shift p) = R (recover ha p) := by
  refine (ae_map_iff (measurable_pair R a ha.measurable).aemeasurable
    (measurableSet_eq_fun ((measurable_recover ha).comp
      (shift.measurable.prodMap shift.measurable))
      (R.measurable.comp (measurable_recover ha)))).mpr ?_
  apply ae_of_all
  intro p
  rw [comp_apply, comp_apply, ← pair_shift R a p, recover_pair, recover_pair]
  rfl

end Recovery

/-- Every invertible standard Borel probability system is a factor of a joining
of two copies of the Haar Bernoulli shift. The factor map uses only the difference
at coordinate zero. -/
theorem exists_joining [StandardBorelSpace Z] [IsProbabilityMeasure ρ]
    (hR : MeasurePreserving R ρ ρ) :
    ∃ (ν : Measure (Path × Path)) (d : UnitAddCircle → Z),
      IsProbabilityMeasure ν ∧
      MeasurePreserving (Prod.map shift shift) ν ν ∧
      ν.map Prod.fst = bernoulli ∧ ν.map Prod.snd = bernoulli ∧
      Measurable d ∧ MeasurePreserving (d ∘ difference) ν ρ ∧
      ∀ᵐ p ∂ν, d (difference (Prod.map shift shift p)) = R (d (difference p)) := by
  let := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨a, ha⟩ := exists_circle_embedding Z
  exact ⟨law R a ρ, ha.invFun, inferInstance, law_shift R a ρ ha.measurable hR,
    fst_marginal R a ρ ha.measurable, snd_marginal R a ρ ha.measurable,
    ha.measurable_invFun, recover_preserving R ρ ha, recover_shift R ρ ha⟩

end RigidProducts.Joining
