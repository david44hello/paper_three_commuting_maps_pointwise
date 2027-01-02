-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Cartesian
public import RigidProducts.Proofs.MakeSquare

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace RigidProducts

variable {X : System}

private theorem cart_const_inner (c : ℂ) (f : X.H) :
    ⟪Lp.const 2 X.μ c, f⟫_ℂ = ∫ x, conj c * f x ∂X.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 X.μ c] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply']

/-- On a probability space the constant value of each output is recovered by
testing against one. The adjoint then expresses it as a scaled integral. -/
private theorem cart_apply (T : X.H →L[ℂ] X.H) (hr : Image T ≤ X.consts)
    (d : ℂ) (hd : Lp.const 2 X.μ d = T.adjoint (Lp.const 2 X.μ (1 : ℂ))) (f : X.H) :
    ∀ᵐ x ∂X.μ, T f x = ∫ y, conj d * f y ∂X.μ := by
  obtain ⟨a, ha⟩ := hr (show T f ∈ Image T from ⟨f, rfl⟩)
  change Lp.const 2 X.μ a = T f at ha
  have he : (∫ y, conj d * f y ∂X.μ) = a := by
    rw [← cart_const_inner, hd, ContinuousLinearMap.adjoint_inner_left, ← ha,
      cart_const_inner]
    simp only [map_one, one_mul]
    exact (integral_congr_ae (Lp.coeFn_const 2 X.μ a)).trans (by simp)
  rw [he, ← ha]
  exact Lp.coeFn_const 2 X.μ a

/-- A Cartesian kernel is constant if its operator has constant range and
its adjoint sends the constant one to a constant. -/
theorem cart_constant (k : X.cartesian.H) (T : X.H →L[ℂ] X.H)
    (hk : X.selfPair.Represents k T) (hr : Image T ≤ X.consts)
    (hs : T.adjoint (Lp.const 2 X.μ (1 : ℂ)) ∈ X.consts) : k ∈ X.cartesian.consts := by
  obtain ⟨d, hd⟩ := hs
  obtain ⟨D, A, _, hop⟩ := Square.exists_data X.selfPair
  have hb (u : X.cartesian.H) : BoundedField D.hs u := by
    refine ⟨‖D.hs.part () u‖, Eventually.of_forall fun b => ?_⟩
    cases b
    exact le_rfl
  have hT : T = D.op k := by
    rw [hop]
    exact Flattening.eq_operator_of_integral (X := X.overPoint) (Z := X.selfPair.total)
      (p := X.selfPair.left) (q := X.selfPair.right) (f := k) (A := T) hk
  let l := Lp.const 2 X.selfPair.total.X.μ (conj d)
  refine ⟨conj d, A.faith l k (hb l) (hb k) ?_⟩
  rw [← hT]
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hl : ∀ᵐ z ∂X.selfPair.total.X.μ, l z = conj d :=
    Lp.coeFn_const 2 X.selfPair.total.X.μ (conj d)
  have hm := (Lp.stronglyMeasurable f).const_mul (conj d)
  filter_upwards [A.formula.op_apply l (hb l) f, A.formula.right_map,
    A.formula.ae_rows hl, cart_apply T hr d hd f] with x hx hmap hrow hf
  have hi := integral_map_of_stronglyMeasurable (μ := D.rows.ν x)
    X.selfPair.right.law.measurable hm
  rw [hmap] at hi
  refine hx.trans (Eq.trans ?_ (hi.symm.trans (Eq.symm hf)))
  apply integral_congr_ae
  filter_upwards [hrow] with z hz
  rw [hz]

end RigidProducts
