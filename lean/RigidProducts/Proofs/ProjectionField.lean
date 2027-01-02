-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.OperatorTransport

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

variable {D : Kernels s}

/-- Translation preserves the projection properties and carries the range to
itself, so uniqueness fixes the kernel. -/
theorem ProjectionLaw.projection (G : ProjectionLaw D) (A : OperatorLaws D) :
    ∀ N, D.sec.FiniteModule N →
      ∃ k, BoundedField D.hs k ∧ Image (D.op k) = N ∧ s.total.X.U k = k := by
  rintro N ⟨hst, hfull⟩
  obtain ⟨k, ⟨hb, ha, hi, hr⟩, hu⟩ := G.existsUnique N hfull
  refine ⟨k, hb, hr, hu (s.total.X.U k) ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hb
    exact ⟨c, by simpa only [pow_one] using D.hs.tr_uniform k c 1 hc⟩
  · rw [A.adj_tr, ha]
  · simpa only [pow_one, hi] using (A.covariance.tr_mul A k k 1 hb hb).symm
  · unfold Stable at hst
    simpa only [pow_one, hr, hst] using A.covariance.tr_range k 1 hb

end RigidProducts
