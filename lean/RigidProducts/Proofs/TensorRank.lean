-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B}

/-- The images of tuples of basis vectors span the multilinear image. -/
private theorem multilinear_span_rank {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    {F : Type} [AddCommGroup F] [Module ℂ F] (T : (Π i, E i) →ₘₗ[ℂ] F) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range T)) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range T)) ≤ ∏ i, Module.finrank ℂ (E i) := by
  classical
  let e (i : ι) := Module.finBasis ℂ (E i)
  let u (a : ∀ i, Fin (Module.finrank ℂ (E i))) := T fun i => e i (a i)
  have heq : Submodule.span ℂ (Set.range T) = Submodule.span ℂ (Set.range u) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have hx : x = fun i => ∑ j, (e i).repr (x i) j • e i j :=
        funext fun i => ((e i).sum_repr (x i)).symm
      rw [hx, T.map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [T.map_smul_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨a, rfl⟩
      exact ⟨fun i => e i (a i), rfl⟩
  rw [heq]
  refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range u),
    (finrank_range_le_card (R := ℂ) u).trans ?_⟩
  simp only [Fintype.card_pi, Fintype.card_fin, le_refl]

/-- Coordinate rank bounds multiply under fiberwise tensor multiplication. -/
theorem TensorMap.rank {p : Product X} {C : ∀ i, Coordinate (X i)} {V : View B p.total.X}
    (h : TensorMap p C V)
    (hcl : ∀ {M : Submodule ℂ p.total.X.H} {d : ℕ}, V.Fits M d → V.Fits M.topologicalClosure d)
    (M : ∀ i, Submodule ℂ (X i).X.H) (d : ι → ℕ)
    (hM : ∀ i, (C i).D.sec.Fits (M i) (d i)) : V.Fits (tensor p M) (∏ i, d i) := by
  obtain ⟨T, hT⟩ := h.on_pure
  unfold View.Fits at hM
  choose S hdim hmem using hM
  let U (b : B.Ω) : (Π i, ↥(S i b)) →ₘₗ[ℂ] Lp ℂ 2 (V.ν b) :=
    (T b).compLinearMap fun i => (S i b).subtype
  let W (b : B.Ω) := Submodule.span ℂ (Set.range (U b))
  unfold tensor
  apply hcl
  refine ⟨W, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hdim] with b hb
    have hfd : ∀ i, FiniteDimensional ℂ (S i b) := fun i => (hb i).1
    obtain ⟨hfin, hrank⟩ := multilinear_span_rank (U b)
    exact ⟨hfin, hrank.trans (Finset.prod_le_prod fun i _ => (hb i).2)⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f, hf, hv⟩ := hv
      filter_upwards [hT f v hv, ae_all_iff.mpr (fun i => hmem i (f i) (hf i))] with b he hb
      rw [he]
      exact Submodule.subset_span ⟨fun i => ⟨(C i).D.sec.part b (f i), hb i⟩, rfl⟩
    | zero =>
      filter_upwards [V.part_smul (0 : ℂ) (0 : p.total.X.H)] with b hb
      simp only [zero_smul] at hb
      rw [hb]
      exact (W b).zero_mem
    | add v w _ _ hv hw =>
      filter_upwards [hv, hw, V.part_add v w] with b hvb hwb he
      rw [he]
      exact (W b).add_mem hvb hwb
    | smul z v _ hv =>
      filter_upwards [hv, V.part_smul z v] with b hvb he
      rw [he]
      exact (W b).smul_mem z hvb

end RigidProducts
