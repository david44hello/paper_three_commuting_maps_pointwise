-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

/-- Parseval on the multiplied section gives the spectral weights in the diagonal law. -/
theorem EigenResolution.diagonal {a : Axis C V} (h : EigenResolution a) : DiagonalLaw a := by
  constructor
  intro f hf hg
  obtain ⟨M, E, hsupport, hcut, hparseval, hmul, hnorm⟩ := h f hf hg
  refine ⟨M, hsupport, hcut, ?_⟩
  intro φ hφ hzero
  obtain ⟨hcoord, hfix⟩ := hmul φ ⟨1, hφ⟩ hzero
  simpa only [hfix, hcoord, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm, mul_comm]
    using hparseval (M φ f)

end RigidProducts
