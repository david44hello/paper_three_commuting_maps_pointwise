-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Pull

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {ι : Type} [Fintype ι] {X : ι → Extension B}

theorem tensor_mono (p : Product X) {M N : ∀ i, Submodule ℂ (X i).X.H}
    (h : ∀ i, M i ≤ N i) : tensor p M ≤ tensor p N := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro v ⟨f, hf, hv⟩
  exact ⟨f, fun i => h i (hf i), hv⟩

/-- A product identity holds exactly when it holds after applying the dynamics
to the vector and each of its factors. -/
private theorem tensor_prod_U_iff (p : Product X) (v : p.total.X.H) (f : ∀ i, (X i).X.H) :
    (∀ᵐ x ∂p.total.X.μ, p.total.X.U v x = ∏ i, (X i).X.U (f i) ((p.coord i).π x)) ↔
      ∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x) := by
  have hcoord (i : ι) : (X i).X.U (f i) ∘ (p.coord i).π =ᵐ[p.total.X.μ]
      f i ∘ (p.coord i).π ∘ p.total.X.T :=
    ((p.coord i).law.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (f i) (X i).X.preserves)).trans
        ((p.coord i).intertwines.symm.fun_comp (f i))
  have hU : ∀ᵐ x ∂p.total.X.μ, p.total.X.U v x = v (p.total.X.T x) :=
    Lp.coeFn_compMeasurePreserving v p.total.X.preserves
  have hT (P : p.total.X.Ω → Prop) :
      (∀ᵐ x ∂p.total.X.μ, P (p.total.X.T x)) ↔ ∀ᵐ x ∂p.total.X.μ, P x := by
    constructor
    · intro h
      simpa only [MeasurableEquiv.apply_symm_apply] using
        (p.total.X.preserves.symm p.total.X.T).quasiMeasurePreserving.ae h
    · exact fun h => p.total.X.preserves.quasiMeasurePreserving.ae h
  refine Iff.trans ?_ (hT (fun x => v x = ∏ i, f i ((p.coord i).π x)))
  apply Filter.eventually_congr
  filter_upwards [hU, ae_all_iff.mpr hcoord] with x hx hc
  exact iff_of_eq (congrArg₂ Eq hx (Finset.prod_congr rfl fun i _ => hc i))

private theorem stable_closed_span (Y : System) (s : Set Y.H) (h : Y.U '' s = s) :
    Stable Y (Submodule.span ℂ s).topologicalClosure := by
  have hspan : (Submodule.span ℂ s).map Y.U.toLinearEquiv.toLinearMap = Submodule.span ℂ s := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℂ) h
  unfold Stable
  apply SetLike.coe_injective
  change Y.U.toHomeomorph '' closure (Submodule.span ℂ s : Set Y.H) =
    closure (Submodule.span ℂ s : Set Y.H)
  rw [Homeomorph.image_closure]
  change closure (↑((Submodule.span ℂ s).map Y.U.toLinearEquiv.toLinearMap) : Set Y.H) = _
  rw [hspan]

theorem tensor_stable (p : Product X) (M : ∀ i, Submodule ℂ (X i).X.H)
    (hM : ∀ i, Stable (X i).X (M i)) : Stable p.total.X (tensor p M) := by
  unfold Stable at hM
  apply stable_closed_span
  apply Set.Subset.antisymm
  · rintro _ ⟨v, ⟨f, hf, hv⟩, rfl⟩
    refine ⟨fun i => (X i).X.U (f i), ?_, (tensor_prod_U_iff p v f).mpr hv⟩
    exact fun i => (hM i).le ⟨f i, hf i, rfl⟩
  · rintro u ⟨g, hg, hu⟩
    -- Surjectivity gives a square-integrable preimage before we identify its factors.
    obtain ⟨v, rfl⟩ := p.total.X.U.surjective u
    have hpre (i : ι) : ∃ w ∈ M i, (X i).X.U w = g i := (hM i).ge (hg i)
    choose f hf he using hpre
    refine ⟨v, ⟨f, hf, (tensor_prod_U_iff p v f).mp ?_⟩, rfl⟩
    simpa only [he] using hu

end RigidProducts
