-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- Parseval applied to differences gives the common weights `‖c j‖²`. -/
theorem CombinedBases.overlap {a : Axis C V} (h : CombinedBases a) : OverlapLaw a where
  expansion f g bf bg hf hg := by
    obtain ⟨l, m, hl, hm, c, Φ, hΦ, hlf, hmg, hcutf, hcutg⟩ :=
      h.entries f g bf bg hf hg
    have diff {x y : C.K} {u v : ℕ → ℝ}
        (hx : ∀ j, Φ x j = u j • c j) (hy : ∀ j, Φ y j = v j • c j) :
        HasSum (fun j => ‖c j‖^2 * (u j - v j)^2) (‖y - x‖^2) := by
      have heq : (fun j => ‖Φ (y - x) j‖^2) = (fun j => ‖c j‖^2 * (u j - v j)^2) := by
        funext j
        rw [map_sub, Pi.sub_apply, hy j, hx j, ← sub_smul, norm_smul,
          Real.norm_eq_abs, abs_sub_comm (v j) (u j), mul_pow, sq_abs, mul_comm]
      rw [← heq]
      exact hΦ (y - x)
    refine ⟨l, m, fun j => ‖c j‖^2, hl, hm, fun j => sq_nonneg _, diff hlf hmg, ?_⟩
    intro δ hδ
    exact diff (hcutf δ hδ) (hcutg δ hδ)

end RigidProducts
