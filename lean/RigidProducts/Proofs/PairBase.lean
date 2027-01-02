-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Inputs
public import RigidProducts.Proofs.Pull
public import RigidProducts.Proofs.TensorSupport

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

theorem Factor.closed_range {X B : System} (p : Factor X B) :
    IsClosed (LinearMap.range p.pull.toLinearMap : Set X.H) :=
  p.pull.isometry.isClosedEmbedding.isClosed_range

theorem PairData.right_range {B : System} {A Y : Extension B} {C : Coordinate A}
    {p : Pair A Y} (D : PairData p C) {P : C.K} {d : ℕ} (hp : C.D.Proj P d)
    (hle : Image (C.D.op P) ≤ BaseSpace A) (v : p.total.X.H) :
    D.axis.act P v ∈ LinearMap.range p.right.pull.toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_ p.right.closed_range (D.action.support P d hp v)
  apply Submodule.span_le.mpr
  rintro w ⟨u, hu, g, hw⟩
  obtain ⟨f, rfl⟩ := hle hu
  have hleft : A.base.pull f ∘ p.left.π =ᵐ[p.total.X.μ] (f ∘ Y.base.π) ∘ p.right.π :=
    (p.left.law.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f A.base.law)).trans
        ((p.left_base.trans p.right_base.symm).fun_comp f)
  let G : Y.X.Ω → ℂ := fun y => f (Y.base.π y) * g y
  have hwG : w =ᵐ[p.total.X.μ] G ∘ p.right.π := by
    filter_upwards [hw, hleft] with x hx he
    exact hx.trans (congrArg (· * g (p.right.π x)) he)
  -- The generator already lies in L², so its law gives square integrability on Y.
  have hG : MemLp G 2 Y.X.μ := by
    have hm : Measurable G :=
      ((Lp.stronglyMeasurable f).measurable.comp Y.base.law.measurable).mul
        (Lp.stronglyMeasurable g).measurable
    rw [← p.right.law.map_eq]
    exact (memLp_map_measure_iff hm.aestronglyMeasurable p.right.law.aemeasurable).mpr
      ((memLp_congr_ae hwG).mp (Lp.memLp w))
  refine ⟨hG.toLp G, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hG.toLp G) p.right.law).trans
    ((p.right.law.quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp).trans hwG.symm)

end RigidProducts
