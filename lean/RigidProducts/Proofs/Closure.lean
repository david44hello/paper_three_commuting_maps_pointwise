-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter Topology MeasureTheory

namespace RigidProducts

/-- The same field of finite-dimensional subspaces works for the closure. -/
theorem View.Fits.closure {B Y : System} {V : View B Y} {M : Submodule ℂ Y.H} {d : ℕ}
    (h : V.Fits M d) : V.Fits M.topologicalClosure d := by
  obtain ⟨S, hdim, hmem⟩ := h
  refine ⟨S, hdim, ?_⟩
  intro f hf
  change f ∈ _root_.closure (M : Set Y.H) at hf
  obtain ⟨u, hu, huf⟩ := mem_closure_iff_seq_limit.mp hf
  have hsize : Tendsto (fun n => V.size (u n - f)) atTop (𝓝 (0 : B.H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [V.norm_size] using tendsto_iff_norm_sub_tendsto_zero.mp huf
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hsize).exists_seq_tendsto_ae
  have hdist (n : ℕ) : ∀ᵐ b ∂B.μ,
      ‖V.part b (u n) - V.part b f‖ = ‖V.size (u n - f) b‖ := by
    filter_upwards [V.part_add (u n - f) f, V.part_size (u n - f)] with b ha hs
    rw [sub_add_cancel] at ha
    rw [ha, add_sub_cancel_right, hs]
  have huS : ∀ᵐ b ∂B.μ, ∀ n, V.part b (u n) ∈ S b :=
    ae_all_iff.mpr fun n => hmem _ (hu n)
  filter_upwards [hdim, hk, Lp.coeFn_zero ℂ 2 B.μ, ae_all_iff.mpr hdist, huS]
    with b hb hkb hzero hdb hub
  have : FiniteDimensional ℂ (S b) := hb.1
  have hpart : Tendsto (fun n => V.part b (u (k n))) atTop (𝓝 (V.part b f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [hdb, hzero, Pi.zero_apply, norm_zero] using hkb.norm
  exact (S b).isClosed_of_finiteDimensional.mem_of_tendsto hpart
    (Eventually.of_forall fun n => hub (k n))

end RigidProducts
