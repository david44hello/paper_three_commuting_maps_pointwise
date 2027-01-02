-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Commuting

@[expose] public section

open Filter Topology

namespace RigidProducts

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Each projection in the list fixes the folded vector. -/
theorem folded_fixed (P : ι → E →L[ℂ] E)
    (hcomm : ∀ i j v, P i (P j v) = P j (P i v))
    (hidem : ∀ i v, P i (P i v) = P i v)
    (l : List ι) (v : E) (i : ι) (hi : i ∈ l) :
    P i (folded P l v) = folded P l v := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [folded_cons_apply]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hidem _ _
    · rw [hcomm i j, ih hi]

/-- If each projection asymptotically fixes a vector, so does any fixed finite fold. -/
theorem folded_tendsto (P : ℕ → ι → E →L[ℂ] E)
    (hP : ∀ k i v, ‖v‖ ^ 2 = ‖P k i v‖ ^ 2 + ‖v - P k i v‖ ^ 2)
    (hcomm : ∀ k i j v, P k i (P k j v) = P k j (P k i v))
    (hidem : ∀ k i v, P k i (P k i v) = P k i v)
    (l : List ι) (v : E)
    (hv : ∀ i, Tendsto (fun k => ‖v - P k i v‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => folded (P k) l v) atTop (𝓝 v) := by
  have hsum : Tendsto (fun k => (l.map fun i => ‖v - P k i v‖ ^ 2).sum) atTop (𝓝 0) := by
    induction l with
    | nil => simpa only [List.map_nil, List.sum_nil] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | cons i l ih =>
      simpa only [List.map_cons, List.sum_cons, zero_add] using (hv i).add ih
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hsum.eventually (gt_mem_nhds (pow_pos hε 2))] with k hk
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((norm_sub_folded_sq_le (P k) (hP k) (hcomm k) (hidem k) l v).trans_lt hk)

end RigidProducts
