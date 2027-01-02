-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Pull

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

theorem base_closed {B : System} (Z : Extension B) : IsClosed (BaseSpace Z : Set Z.X.H) :=
  Z.base.pull.isometry.isClosedEmbedding.isClosed_range

private theorem pull_base_ae {B : System} {Y Z : Extension B} (q : Factor Y.X Z.X)
    (h : Z.base.π ∘ q.π =ᵐ[Y.X.μ] Y.base.π) (g : B.H) :
    Z.base.pull g ∘ q.π =ᵐ[Y.X.μ] g ∘ Y.base.π :=
  (q.law.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving g Z.base.law)).trans (h.fun_comp g)

theorem tensor_base {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B}
    (p : Product X) (M : ∀ i, Submodule ℂ (X i).X.H) (hM : ∀ i, M i ≤ BaseSpace (X i)) :
    tensor p M ≤ BaseSpace p.total := by
  apply Submodule.topologicalClosure_minimal _ _ (base_closed p.total)
  apply Submodule.span_le.mpr
  rintro v ⟨f, hf, hv⟩
  have hbase (i : ι) : ∃ g : B.H, (X i).base.pull g = f i := hM i (hf i)
  choose g hg using hbase
  have hcoord (i : ι) : f i ∘ (p.coord i).π =ᵐ[p.total.X.μ] g i ∘ p.total.base.π := by
    rw [← hg i]
    exact pull_base_ae (p.coord i) (p.common i) (g i)
  let G : B.Ω → ℂ := fun b => ∏ i, g i b
  have hvG : v =ᵐ[p.total.X.μ] G ∘ p.total.base.π := by
    filter_upwards [hv, ae_all_iff.mpr hcoord] with x hx hall
    exact hx.trans (Finset.prod_congr rfl fun i _ => hall i)
  -- The generator supplies square integrability of the product on the base.
  have hG : MemLp G 2 B.μ := by
    have hm : Measurable G :=
      Finset.measurable_fun_prod Finset.univ fun i _ => (Lp.stronglyMeasurable (g i)).measurable
    rw [← p.total.base.law.map_eq]
    exact (memLp_map_measure_iff hm.aestronglyMeasurable p.total.base.law.aemeasurable).mpr
      ((memLp_congr_ae hvG).mp (Lp.memLp v))
  refine ⟨hG.toLp G, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hG.toLp G) p.total.base.law).trans
    ((p.total.base.law.quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp).trans hvG.symm)

theorem cylinder_base {B : System} {ι : Type} {X : ι → Extension B} {p : Product X}
    (w : Window p) {u : w.small.total.X.H} (hu : u ∈ BaseSpace w.small.total) :
    w.project.pull u ∈ BaseSpace p.total := by
  obtain ⟨g, rfl⟩ := hu
  refine ⟨g, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving g p.total.base.law).trans
    ((Lp.coeFn_compMeasurePreserving (w.small.total.base.pull g) w.project.law).trans
      (pull_base_ae w.project w.base g)).symm

end RigidProducts
