-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.WeakField
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section
noncomputable section
open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace RigidProducts.WeakField
open RigidProducts.GeneralSpectral

variable {B : System} {X : Extension B}

/-- Fibrewise Gram-Schmidt preserves weak measurability and the algebraic span.
Dependent steps give zero, so no reindexing of the sections is needed. -/
theorem orthogonalize (v : ℕ → ∀ b, Space X b) (hv : ∀ n, Reads X (v n))
    (hi : ∀ u w : ∀ b, Space X b, Reads X u → Reads X w →
      AEMeasurable (fun b => ⟪u b, w b⟫_ℂ) B.μ) :
    ∃ e : ℕ → ∀ b, Space X b, (∀ n, Reads X (e n)) ∧ ∀ b,
      Orthonormal ℂ (fun i : {i // e i b ≠ 0} => e i b) ∧
      Submodule.span ℂ (Set.range (fun i => e i b)) =
        Submodule.span ℂ (Set.range (fun i => v i b)) := by
  let f (b : B.Ω) (n : ℕ) := v n b
  let g (n : ℕ) (b : B.Ω) := gramSchmidt ℂ (f b) n
  have hg (n : ℕ) : Reads X (g n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let p (i : ↥(Finset.Iio n)) (b : B.Ω) :=
        (⟪g i b, v n b⟫_ℂ / ⟪g i b, g i b⟫_ℂ) • g i b
      have step : g n = fun b => v n b - ∑ i, p i b := by
        funext b
        change gramSchmidt ℂ (f b) n = _
        rw [gramSchmidt]
        simp only [Submodule.starProjection_singleton, RCLike.ofReal_pow,
          ← inner_self_eq_norm_sq_to_K, p, g, f]
      rw [step]
      refine (hv n).sub (Reads.sum (w := p) Finset.univ ?_)
      intro i
      have hgi := ih i (Finset.mem_Iio.mp i.property)
      exact hgi.smul ((hi _ _ hgi (hv n)).div (hi _ _ hgi hgi))
  refine ⟨fun n b => gramSchmidtNormed ℂ (f b) n, ?_, ?_⟩
  · intro n
    exact (hg n).smul (Complex.continuous_ofReal.measurable.comp_aemeasurable (hg n).norm).inv
  · intro b
    exact ⟨gramSchmidtNormed_orthonormal' (𝕜 := ℂ) (f b),
      (span_gramSchmidtNormed_range (𝕜 := ℂ) (f b)).trans (span_gramSchmidt ℂ (f b))⟩

end RigidProducts.WeakField
