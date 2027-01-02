-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.GeneralResolution

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.GeneralSpectral

/-- Reindex the orthogonal projection formula by the full frame, including kernel slots. -/
private theorem slot_parseval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Slot → Submodule ℂ H) [∀ i, (S i).HasOrthogonalProjection]
    (ho : OrthogonalFamily ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ)) (v : H) :
    HasSum (fun i => ‖(S i).starProjection v‖ ^ 2)
      (‖(⨆ i, S i).topologicalClosure.starProjection v‖ ^ 2) := by
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ Slot) := nonempty_equiv_of_countable
  apply σ.hasSum_iff.mp
  have hp := Schmidt.parseval (S := fun n => S (σ n)) (ho.comp σ.injective) v
  rw [σ.iSup_comp (g := S)] at hp
  exact hp

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    {a : Axis C V}

/-- The full family resolves the section. Its projection weights are the padded
spectrum, so removing the zero kernel slots preserves the sum. -/
theorem slot_trace (E : MeasurableFrame C.D.sec) {f : Z.X.H}
    (he : Diagonal C (a.gram f) E (padded (C.spectrum (a.gram f))))
    (hne : ∀ᵐ b ∂B.μ, ∀ j, C.spectrum (a.gram f) j ≠ 0 → E.vec b (j, true) ≠ 0)
    (S : Slot → Submodule ℂ Z.X.H) [∀ i, (S i).HasOrthogonalProjection]
    (ho : OrthogonalFamily ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ))
    (ht : ∀ i, ⟪(S i).starProjection f, f⟫_ℂ =
      ∫ b, Schmidt.entry C (a.gram f) b (E.vec b i) ∂B.μ)
    (h : (⨆ i, S i).topologicalClosure.starProjection f = f) :
    HasSum (C.spectrum (a.gram f)) (‖f‖ ^ 2) := by
  have hd : ∀ᵐ b ∂B.μ, ∀ i, Schmidt.entry C (a.gram f) b (E.vec b i) =
      (padded (C.spectrum (a.gram f)) i : ℂ) := by
    filter_upwards [he, hne, E.orthonormal] with b hb hn hon
    intro i
    change ⟪E.vec b i, field C (a.gram f) b (E.vec b i)⟫_ℂ = _
    rw [hb i, inner_smul_right]
    rcases i with ⟨j, flag⟩
    cases flag with
    | false => simp [padded]
    | true =>
      by_cases hj : C.spectrum (a.gram f) j = 0
      · simp [padded, hj]
      have hu : ‖E.vec b (j, true)‖ = 1 := hon.1 ⟨(j, true), hn j hj⟩
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
  have hp := slot_parseval S ho f
  rw [h] at hp
  have hs : HasSum (padded (C.spectrum (a.gram f))) (‖f‖ ^ 2) := by
    refine hp.congr_fun fun i => ?_
    have hw : ⟪(S i).starProjection f, f⟫_ℂ = (padded (C.spectrum (a.gram f)) i : ℂ) := by
      rw [ht i]
      exact (integral_congr_ae (hd.mono fun b hb => hb i)).trans (by simp)
    symm
    change ‖(S i).orthogonalProjectionOnto f‖ ^ 2 = _
    rw [← Submodule.re_inner_starProjection_eq_normSq, hw]
    exact Complex.ofReal_re _
  have hi : Function.Injective (fun j : ℕ => (j, true)) :=
    fun _ _ hij => congrArg Prod.fst hij
  have hz : ∀ i ∉ Set.range (fun j : ℕ => (j, true)), padded (C.spectrum (a.gram f)) i = 0 := by
    rintro ⟨j, flag⟩ hj
    cases flag with
    | false => rfl
    | true => exact (hj ⟨j, rfl⟩).elim
  exact (hi.hasSum_iff hz).mpr hs

end RigidProducts.GeneralSpectral
