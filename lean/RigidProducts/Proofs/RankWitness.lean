-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Conjugating the scalars still sends a basis to a spanning family of the image. -/
private theorem map_dim {E F : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (S : Submodule ℂ E)
    (f : E →ₛₗ[starRingEnd ℂ] F) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (S.map f) ∧ Module.finrank ℂ (S.map f) ≤ Module.finrank ℂ S := by
  let b := Module.finBasis ℂ S
  have hmap : S.map f = Submodule.span ℂ (Set.range (f ∘ S.subtype ∘ b)) := by
    rw [Set.range_comp, ← Submodule.map_span, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, S.range_subtype]
  rw [hmap]
  refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range _), ?_⟩
  exact (finrank_range_le_card (R := ℂ) (f ∘ S.subtype ∘ b)).trans_eq (Fintype.card_fin _)

/-- The row bound in `ModuleLaws` follows by transporting the subspaces
witnessing the fit of the projection image. -/
theorem Kernels.RowWitness.rows (h : D.RowWitness) (P : s.total.X.H) (d : ℕ)
    (hp : D.Proj P d) :
    D.rows.Fits (LinearMap.ker ((D.right P).toLinearMap - LinearMap.id)) d := by
  classical
  obtain ⟨S, hdim, hmem⟩ := hp.2.2.2
  obtain ⟨A, hA, e, he⟩ := h P d hp S hdim hmem
  let T (x : X.X.Ω) : Submodule ℂ (Lp ℂ 2 (D.rows.ν x)) :=
    if hx : x ∈ A then (S (X.base.π x)).map (e x hx).toLinearMap else ⊥
  have hT (x : X.X.Ω) (hx : x ∈ A) :
      T x = (S (X.base.π x)).map (e x hx).toLinearMap := dite_eq_left hx
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [hA, X.base.law.quasiMeasurePreserving.ae hdim] with x hx hs
    rw [hT x hx]
    let : FiniteDimensional ℂ (S (X.base.π x)) := hs.1
    obtain ⟨hfin, hle⟩ := map_dim (S (X.base.π x)) (e x hx).toLinearMap
    exact ⟨hfin, hle.trans hs.2⟩
  · intro k hk
    change D.right P k - k = 0 at hk
    filter_upwards [he k (sub_eq_zero.mp hk)] with x hx
    obtain ⟨ha, v, hv, hrow⟩ := hx
    rw [hT x ha]
    exact ⟨v, hv, hrow⟩

end RigidProducts
