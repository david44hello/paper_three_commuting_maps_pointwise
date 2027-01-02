-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.LinearOp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ComplexConjugate NNReal

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
  {a : Axis C V} {W : System} {p : Factor Z.X X.X} {q : Factor Z.X W}

namespace Flattening

/-- The sum has the required matrix coefficients, so uniqueness identifies
it with the operator of the sum. -/
theorem IntegralBound.operator_add {f g : Z.X.H} {c d : ℝ≥0}
    (hf : IntegralBound p q f c) (hg : IntegralBound p q g d) :
    operator p q (f + g) = operator p q f + operator p q g := by
  symm
  apply eq_operator_of_integral
  intro h u
  change ⟪h, operator p q f u + operator p q g u⟫_ℂ = _
  rw [inner_add_right, hf.inner_operator, hg.inner_operator,
    ← integral_add (hf.integrable h u) (hg.integrable h u)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with z hz
  rw [hz, Pi.add_apply, mul_add, add_mul]

end Flattening

namespace CrossFormula
open Flattening

private theorem bounded_sub {Y : System} {U : View B Y} {f g : Y.H}
    (hf : BoundedField U f) (hg : BoundedField U g) : BoundedField U (f - g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd, U.part_add (f - g) g] with b h₁ h₂ ha
  rw [sub_add_cancel] at ha
  rw [eq_sub_iff_add_eq.mpr ha.symm]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-- Cancel the same operator from both sides before using faithfulness on
the two bounded kernels. -/
private theorem eq_sub_of_op_add {k l m : C.K}
    (hk : BoundedField C.D.hs k) (hl : BoundedField C.D.hs l)
    (hm : BoundedField C.D.hs m) (h : C.D.op k + C.D.op m = C.D.op l) :
    k = l - m := by
  have hsub := bounded_sub hl hm
  apply C.ops.faith _ _ hk hsub
  have hadd := C.ops.formula.add (l - m) m hsub hm
  rw [sub_add_cancel] at hadd
  exact add_right_cancel (h.trans hadd)

private theorem op_cross (h : CrossFormula a p q) (hν : V.ν = Z.law)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) {f g : Z.X.H}
    (hf : BoundedField V f) (hg : BoundedField V g) :
    C.D.op (a.cross f g) = (operator p q f).comp (operator p q g).adjoint :=
  h f g hf hg _ _
    (exists_integralBound_of_indepFun p q hν hi hf).choose_spec.inner_operator
    (exists_integralBound_of_indepFun p q hν hi hg).choose_spec.inner_operator

variable (p q)

/-- The cross kernel respects subtraction in its first argument on bounded fields. -/
theorem sub_left (h : CrossFormula a p q) (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) :
    ∀ f g u, BoundedField V f → BoundedField V g → BoundedField V u →
      a.cross (f - g) u = a.cross f u - a.cross g u := by
  intro f g u hf hg hu
  have hfg := bounded_sub hf hg
  have bfg := (exists_integralBound_of_indepFun p q hν hi hfg).choose_spec
  have bg := (exists_integralBound_of_indepFun p q hν hi hg).choose_spec
  apply eq_sub_of_op_add (hest.bounded_cross hfg hu) (hest.bounded_cross hf hu)
    (hest.bounded_cross hg hu)
  rw [h.op_cross hν hi hfg hu, h.op_cross hν hi hg hu, h.op_cross hν hi hf hu,
    ← ContinuousLinearMap.add_comp, ← bfg.operator_add bg, sub_add_cancel]

/-- Additivity of the adjoint gives the corresponding law in the second argument. -/
theorem sub_right (h : CrossFormula a p q) (hν : V.ν = Z.law) (hest : FibreEstimates a)
    (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b)) :
    ∀ f g u, BoundedField V f → BoundedField V g → BoundedField V u →
      a.cross u (f - g) = a.cross u f - a.cross u g := by
  intro f g u hf hg hu
  have hfg := bounded_sub hf hg
  have bfg := (exists_integralBound_of_indepFun p q hν hi hfg).choose_spec
  have bg := (exists_integralBound_of_indepFun p q hν hi hg).choose_spec
  apply eq_sub_of_op_add (hest.bounded_cross hu hfg) (hest.bounded_cross hu hf)
    (hest.bounded_cross hu hg)
  rw [h.op_cross hν hi hu hfg, h.op_cross hν hi hu hg, h.op_cross hν hi hu hf,
    ← ContinuousLinearMap.comp_add, ← map_add, ← bfg.operator_add bg, sub_add_cancel]

end CrossFormula

end RigidProducts
