-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.ExternalInputs
public import ThreeCommuting.Defs.Assemble
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset

namespace ThreeCommuting

/-! ### Non-vacuous witnesses for all core definitions

Every foundation definition in `ThreeCommuting/Defs/` is instantiated on concrete,
nontrivial mathematical objects to verify non-vacuity. -/

/-- Concrete jumping sequence `a_N = (-1)^N` attains `disjointJumps 1 4 a ≥ 2`. -/
lemma witness_disjointJumps_pos :
    2 ≤ disjointJumps 1 4 (fun N : ℕ => ((-1 : ℂ) ^ N)) := by
  rw [le_disjointJumps_iff]
  let l : Fin 2 → ℕ := ![1, 3]
  let r : Fin 2 → ℕ := ![2, 4]
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [l, r]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [l, r]
  · intro i; fin_cases i <;> simp [l, r] <;> norm_num

/-- Every constant complex sequence is a 0-step (hence 1-step) nilsequence,
realized on the trivial compact group `Unit`. -/
theorem isNilsequence_const (c : ℂ) : IsSStepNilsequence 0 (fun _ => c) := by
  intro ε hε
  let d : BasicNilsequence 0 :=
    { G := Unit
      nilp := by
        ext x; simp only [Subgroup.mem_top, iff_true]
        exact Subgroup.one_mem _
      Γ := ⊤
      F := ContinuousMap.const _ c
      a := ()
      u := QuotientGroup.mk () }
  refine ⟨d, fun n => ?_⟩
  simpa [BasicNilsequence.eval, d] using hε

/-- Every linear exponential `n ↦ exp(2πi n α)` is a genuine 1-step nilsequence,
realized by rotation by `exp(2πi α)` on the compact abelian group `Circle`. -/
theorem isSStepNilsequence_exp (α : ℝ) :
    IsSStepNilsequence 1 (fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) := by
  intro ε hε
  have hnilp : Subgroup.upperCentralSeries Circle 1 = ⊤ := by
    rw [Subgroup.upperCentralSeries_one, Subgroup.center_eq_top]
  have hcomp : CompactSpace (Circle ⧸ (⊥ : Subgroup Circle)) := by
    refine ⟨?_⟩
    have h1 : IsCompact (Set.range (QuotientGroup.mk : Circle → Circle ⧸ (⊥ : Subgroup Circle))) :=
      isCompact_range QuotientGroup.continuous_mk
    rwa [QuotientGroup.mk_surjective.range_eq] at h1
  let liftF : Circle ⧸ (⊥ : Subgroup Circle) → ℂ :=
    Quotient.lift (fun z : Circle => (z : ℂ)) (by
      intro x y hxy
      have hmem : x⁻¹ * y ∈ (⊥ : Subgroup Circle) := QuotientGroup.leftRel_apply.mp hxy
      have heq : x = y := inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem)
      rw [heq])
  have hF_cont : Continuous liftF :=
    continuous_quot_lift _ continuous_subtypeVal
  let F : C(Circle ⧸ (⊥ : Subgroup Circle), ℂ) := ⟨liftF, hF_cont⟩
  let a : Circle := Circle.exp (2 * Real.pi * α)
  let d : BasicNilsequence 1 :=
    { G := Circle
      nilp := hnilp
      Γ := ⊥
      compactQuot := hcomp
      F := F
      a := a
      u := QuotientGroup.mk 1 }
  refine ⟨d, fun n => ?_⟩
  have hpow : ∀ k : ℕ, ((a ^ k : Circle) : ℂ) = (a : ℂ) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Circle.coe_mul, ih]
  have heval : d.eval n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) := by
    change liftF ((a ^ n) • QuotientGroup.mk (1 : Circle)) = _
    change liftF (QuotientGroup.mk (a ^ n * 1)) = _
    rw [mul_one]
    change ((a ^ n : Circle) : ℂ) = _
    rw [hpow n]
    simp only [a, Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast; ring
  rw [heval, sub_self, norm_zero]
  exact hε

theorem isNilsequence_exp (α : ℝ) :
    IsNilsequence (fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ))) :=
  ⟨1, isSStepNilsequence_exp α⟩

/-- Non-vacuous witness of a nontrivial `CommutingStandardTriple` on the compact
circle `AddCircle (1 : ℝ)` with Haar probability measure `AddCircle.haarAddCircle`
and three commuting rotations `(α, β, α + β)`. -/
def circleCommutingTriple (α β : ℝ) : CommutingStandardTriple where
  X := AddCircle (1 : ℝ)
  μ := AddCircle.haarAddCircle
  A := MeasurableEquiv.addRight (α : AddCircle (1 : ℝ))
  B := MeasurableEquiv.addRight (β : AddCircle (1 : ℝ))
  C := MeasurableEquiv.addRight ((α + β : ℝ) : AddCircle (1 : ℝ))
  hA := MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle (α : AddCircle (1 : ℝ))
  hB := MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle (β : AddCircle (1 : ℝ))
  hC := MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle ((α + β : ℝ) : AddCircle (1 : ℝ))
  commAB := fun x => by dsimp; abel
  commAC := fun x => by dsimp; abel
  commBC := fun x => by dsimp; abel

/-- On `circleCommutingTriple α α` (`A = B = rot_α`, `C = rot_{2α}`), the nonconstant
character `h(x) = e(x)` satisfies BOTH identities of Theorem 1.1 (`h ∘ A = h ∘ B`
and `h ∘ C = h ∘ A ∘ B`) everywhere! -/
lemma circleCommutingTriple_identities (α : ℝ) :
    let T := circleCommutingTriple α α
    let h : AddCircle (1 : ℝ) → ℂ := fun x => (AddCircle.toCircle x : ℂ)
    BoundedMeasurable h ∧
    (∀ x, h (T.A x) = h (T.B x)) ∧
    (∀ x, h (T.C x) = h (T.A (T.B x))) ∧
    h 0 ≠ h (1 / 2 : ℝ) := by
  refine ⟨⟨(continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable, 1,
      fun x => by simp⟩, fun x => rfl, fun x => ?_, ?_⟩
  · let y : AddCircle (1 : ℝ) := x
    change (AddCircle.toCircle (y + ((α + α : ℝ) : AddCircle (1 : ℝ))) : ℂ) =
      (AddCircle.toCircle ((y + (α : AddCircle (1 : ℝ))) + (α : AddCircle (1 : ℝ))) : ℂ)
    congr 2
    rw [QuotientAddGroup.mk_add, add_assoc]
  · intro heq
    have h0 : (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by
      rw [AddCircle.toCircle_zero]; rfl
    have hhalf : (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
      simp only [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
      rw [show (2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) = Real.pi by ring]
      exact Complex.exp_pi_mul_I
    change (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) =
      (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) at heq
    rw [h0, hhalf] at heq
    norm_num at heq

end ThreeCommuting
