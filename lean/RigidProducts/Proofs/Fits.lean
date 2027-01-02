-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.FiberSpan

@[expose] public section

open MeasureTheory

namespace RigidProducts

variable {X Y : System}

theorem View.Fits.mono {V : View X Y} {M N : Submodule ℂ Y.H} {d : ℕ}
    (h : V.Fits N d) (hle : M ≤ N) : V.Fits M d := by
  obtain ⟨T, hdim, hmem⟩ := h
  exact ⟨T, hdim, fun f hf => hmem f (hle hf)⟩

theorem View.fits_iSup (V : View X Y) {h d : ℕ} (S : Fin h → Submodule ℂ Y.H)
    (hs : ∀ i, V.Fits (S i) d) : V.Fits (⨆ i, S i) (h * d) := by
  unfold View.Fits at hs
  choose T hdim hmem using hs
  let W (x : X.Ω) := ⨆ i, T i x
  refine ⟨W, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hdim] with x hx
    exact finiteDimensional_finrank_iSup_le (fun i => T i x)
      (fun i => (hx i).1) (fun i => (hx i).2)
  · -- The exceptional set for membership may depend on the section.
    let P : Submodule ℂ Y.H :=
      { carrier := {f | ∀ᵐ x ∂X.μ, V.part x f ∈ W x}
        zero_mem' := by
          filter_upwards [V.part_smul (0 : ℂ) (0 : Y.H)] with x hx
          simp only [zero_smul] at hx
          rw [hx]
          exact (W x).zero_mem
        add_mem' := by
          intro f g hf hg
          filter_upwards [hf, hg, V.part_add f g] with x hfx hgx hx
          rw [hx]
          exact (W x).add_mem hfx hgx
        smul_mem' := by
          intro z f hf
          filter_upwards [hf, V.part_smul z f] with x hfx hx
          rw [hx]
          exact (W x).smul_mem z hfx }
    have hle : (⨆ i, S i) ≤ P := by
      refine iSup_le fun i f hf => ?_
      exact (hmem i f hf).mono fun x hx => (le_iSup (fun j => T j x) i : T i x ≤ W x) hx
    exact fun _ hf => hle hf

theorem View.FiniteModule.fits {V : View X Y} {M : Submodule ℂ Y.H}
    (h : V.FiniteModule M) : ∃ d, V.Fits M d := by
  obtain ⟨_, d, T, hdim, hmem⟩ := h
  exact ⟨d, T, hdim, fun f hf => (hmem f).mp hf⟩

end RigidProducts
