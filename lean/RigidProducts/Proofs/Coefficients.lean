-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

namespace DiagonalLaw

variable {a : Axis C V}

private theorem mark_bound (δ t : ℝ) : |mark δ t| ≤ 1 := by
  unfold mark
  split <;> simp

theorem trace (L : DiagonalLaw a) :
    ∀ f, BoundedField V f → C.Homogeneous (a.gram f) →
      HasSum (C.spectrum (a.gram f)) (‖f‖^2) := by
  intro f bf hf
  obtain ⟨M, hfix, _, hsum⟩ := L.diagonal f bf hf
  have weight (j : ℕ) :
      C.spectrum (a.gram f) j * (mark 0 (C.spectrum (a.gram f) j))^2 =
        C.spectrum (a.gram f) j := by
    have h : 0 ≤ C.spectrum (a.gram f) j := norm_nonneg _
    rcases h.eq_or_lt with hz | hp
    · simp [← hz]
    · simp [mark, hp]
  simpa only [weight, hfix] using hsum (mark 0) (mark_bound 0) (by simp [mark])

theorem retained (L : DiagonalLaw a) :
    ∀ f δ, BoundedField V f → C.Homogeneous (a.gram f) → 0 < δ →
      HasSum (fun j => if δ < C.spectrum (a.gram f) j then C.spectrum (a.gram f) j else 0)
        (‖a.act (a.cut δ (a.gram f)) f‖^2) := by
  intro f δ bf hf hδ
  obtain ⟨M, _, hcut, hsum⟩ := L.diagonal f bf hf
  have weight (t : ℝ) : t * (mark δ t)^2 = if δ < t then t else 0 := by
    unfold mark
    split <;> simp
  simpa only [weight, hcut δ hδ] using
    hsum (mark δ) (mark_bound δ) (by simp [mark, hδ.not_gt])

end DiagonalLaw

end RigidProducts
