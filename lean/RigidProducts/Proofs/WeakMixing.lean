-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.ActualErgodic
public import RigidProducts.Proofs.CompactRange
public import RigidProducts.Proofs.CartConverse
public import RigidProducts.Proofs.CartCompact
public import RigidProducts.Proofs.CartConstant

@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace RigidProducts

/-- The eigenfunction criterion agrees with ergodicity of the Cartesian square. -/
theorem weak_iff_cartesian (X : System) :
    Weak X ↔ Ergodic (Prod.map X.T X.T) (X.μ.prod X.μ) := by
  change Weak X ↔ Ergodic X.cartesian.T X.cartesian.μ
  refine ⟨?_, weak_of_cartesian⟩
  intro hw
  apply (ergodicL2_iff X.cartesian).mp
  intro k hk
  obtain ⟨T, hT, ht, hc, ha⟩ := cart_operator (X := X) k hk
  apply cart_constant k T hT (hw.compact_range T ht hc)
  apply hw.ergodic
  let u := Lp.const 2 X.μ (1 : ℂ)
  have hu : X.U u = u := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving u X.preserves).trans
      ((X.preserves.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 X.μ (1 : ℂ))).trans
        (Lp.coeFn_const 2 X.μ (1 : ℂ)).symm)
  rw [← ha u, hu]

end RigidProducts
