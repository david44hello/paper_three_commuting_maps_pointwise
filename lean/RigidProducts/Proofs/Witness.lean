-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Logic.Equiv.Bool
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace RigidProducts

namespace System

variable (B : System)

/-- The relative square of the identity extension is supported on the diagonal. -/
def idSquare : Pair B.idExtension B.idExtension where
  total := B.idExtension
  left := B.idFactor
  right := B.idFactor
  left_base := .rfl
  right_base := .rfl
  joint := by
    refine Eventually.of_forall fun b => ?_
    change (Measure.dirac b).map (fun x => (x, x)) = (Measure.dirac b).prod (Measure.dirac b)
    rw [Measure.dirac_prod_dirac]
    exact Measure.map_dirac' (measurable_id.prodMk measurable_id) b
  generates := ⟨Prod.fst, measurable_fst, Eventually.of_forall fun _ => rfl⟩

end System

namespace TwoPoint

/-- The uniform probability measure on the two atoms. -/
def uniform : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure uniform where
  measure_univ := by
    simp only [uniform, smul_apply, smul_eq_mul, add_apply, measure_univ,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem uniform_singleton (b : Bool) : uniform {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniform, Set.indicator]

def swap : Bool ≃ᵐ Bool where
  toEquiv := Equiv.boolNot
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem swap_preserves : MeasurePreserving swap uniform uniform := by
  refine ⟨swap.measurable, ?_⟩
  unfold uniform
  rw [Measure.map_smul _ swap.measurable.aemeasurable, Measure.map_add _ _ swap.measurable,
    Measure.map_dirac, Measure.map_dirac, add_comm]
  rfl

def system : System where
  Ω := Bool
  μ := uniform
  T := swap
  preserves := swap_preserves

abbrev extension : Extension system := system.idExtension

abbrev square : Pair extension extension := system.idSquare

theorem sign_memLp : MemLp (fun b : Bool => if b then (-1 : ℂ) else 1) 2 uniform :=
  MemLp.of_discrete

/-- The sign of the atom, as an element of the Koopman space. -/
def sign : system.H :=
  sign_memLp.toLp _

private theorem at_atom {p : Bool → Prop} (h : ∀ᵐ b ∂uniform, p b) (b : Bool) : p b :=
  ae_iff_of_countable.mp h b (by simp [uniform_singleton])

theorem sign_apply (b : Bool) : sign b = if b then (-1 : ℂ) else 1 := by
  exact at_atom sign_memLp.coeFn_toLp b

theorem sign_eigen : system.U sign = (-1 : ℂ) • sign := by
  change Lp.compMeasurePreserving swap swap_preserves sign = (-1 : ℂ) • sign
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving sign swap_preserves).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul (-1 : ℂ) sign).symm
  refine Eventually.of_forall fun b => ?_
  change sign (!b) = (-1 : ℂ) * sign b
  cases b <;> simp [sign_apply]

theorem sign_nonconstant : sign ∉ system.consts := by
  rintro ⟨c, hc⟩
  have h : ∀ᵐ b ∂uniform, sign b = c := by
    rw [← hc]
    exact Lp.coeFn_const 2 uniform c
  have h' := (at_atom h false).trans (at_atom h true).symm
  norm_num [sign_apply] at h'

theorem sign_return (j : ℕ) : (system.U ^ (2 * j)) sign = sign := by
  have h : (system.U ^ 2) sign = sign := by
    rw [pow_two]
    change system.U (system.U sign) = sign
    rw [sign_eigen, map_smul, sign_eigen]
    simp
  rw [pow_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change (system.U ^ 2) (((system.U ^ 2) ^ j) sign) = sign
    rw [ih, h]

theorem even_tendsto : Tendsto (fun j : ℕ => 2 * j) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with j hj
  omega

theorem sign_rigid : Rigid system (fun j => 2 * j) sign := by
  unfold Rigid
  simp only [sign_return]
  exact tendsto_const_nhds

theorem not_mild : ¬ Mild system :=
  fun h => sign_nonconstant (h _ even_tendsto sign sign_rigid)

end TwoPoint

end RigidProducts
