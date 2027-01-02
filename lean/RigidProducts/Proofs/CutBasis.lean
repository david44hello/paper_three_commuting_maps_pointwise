-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- A finite selection spans a closed subspace of dimension at most the
number of selected indices, even when some eigenvalues coincide. -/
theorem SpectralBasis.cut_rank {a : Axis C V} (h : SpectralBasis a) : CutRankLaw a := by
  constructor
  intro f δ hf hhom hδ hfin
  obtain ⟨e, -, -, hcut⟩ := h f hf hhom
  obtain ⟨hb, hadj, hidem, hmem⟩ := hcut δ hδ
  let J := {j | δ < C.spectrum (a.gram f) j}
  let : Fintype J := hfin.fintype
  let v (b : B.Ω) (j : J) := e b j
  let S (b : B.Ω) := Submodule.span ℂ (Set.range (v b))
  have hdim (b : B.Ω) : FiniteDimensional ℂ (S b) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range (v b))
  refine ⟨hb, hadj, hidem, S, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun b => ⟨hdim b, ?_⟩
    change Module.finrank ℂ (S b) ≤ J.ncard
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact finrank_range_le_card (R := ℂ) (v b)
  · rintro _ ⟨u, rfl⟩
    filter_upwards [hmem u] with b hu
    exact Submodule.topologicalClosure_minimal (S b) le_rfl
      (S b).isClosed_of_finiteDimensional hu

end RigidProducts
