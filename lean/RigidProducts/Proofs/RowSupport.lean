-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

variable {D : Kernels s}

/-- Restrict the common operator field to a single bounded kernel. -/
theorem RowComposition.pointAction (h : RowComposition D) : PointAction D := by
  obtain ⟨A, hact, -⟩ := h.operators
  exact ⟨fun P hP => ⟨fun b => A b P, hact P hP⟩⟩

/-- Countably many tests put the whole fibre range in the prescribed subspace.
The row of a right-supported kernel can then be read from its product. -/
theorem RowComposition.witness (h : RowComposition D) : D.RowWitness := by
  obtain ⟨A, hact, E, hE, e, hrow⟩ := h.operators
  obtain ⟨F, hdense⟩ := h.dense
  intro P d hP S hdim hmem
  have htest (j : ℕ) : ∀ᵐ b ∂B.μ, A b P (D.sec.part b (F j)) ∈ S b := by
    filter_upwards [hact P hP.1 (F j), hmem (D.op P (F j)) ⟨F j, rfl⟩] with b he hm
    exact he ▸ hm
  have hrange : ∀ᵐ b ∂B.μ, ∀ v, A b P v ∈ S b := by
    filter_upwards [hdim, hdense, ae_all_iff.mpr htest] with b hb hd ht
    let : FiniteDimensional ℂ (S b) := hb.1
    have hsub : Set.range (fun j => D.sec.part b (F j)) ⊆ (A b P) ⁻¹' (S b : Set _) := by
      rintro _ ⟨j, rfl⟩
      exact ht j
    exact fun v => closure_minimal hsub
      ((S b).isClosed_of_finiteDimensional.preimage (A b P).continuous) (hd v)
  refine ⟨E, hE, e, ?_⟩
  intro k hk
  filter_upwards [X.base.law.quasiMeasurePreserving.ae hrange, hrow P hP.1 hP.2.1 k]
    with x hx hcomp
  obtain ⟨hxe, v, -, hv⟩ := hcomp
  rw [hk] at hv
  exact ⟨hxe, A (X.base.π x) P v, hx v, hv⟩

end RigidProducts
