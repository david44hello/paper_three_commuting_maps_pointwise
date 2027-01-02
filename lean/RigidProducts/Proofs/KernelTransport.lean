-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.SectionViews
public import RigidProducts.Proofs.Transport
public import RigidProducts.Proofs.LinearOp

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X}

namespace Kernels

variable (D : Kernels s) (hprob : ∀ x, IsProbabilityMeasure (D.rows.ν x))
  (hmeas : Measurable D.rows.ν)

/-- The rows disintegrate the square over its left coordinate. -/
def rowExtension : Extension X.X where
  X := s.total.X
  base := s.left
  law := D.rows.ν
  prob := hprob
  measurable _ hA := (Measure.measurable_coe hA).comp hmeas
  disintegration := D.row_law

include hprob hmeas

/-- The almost-everywhere transfer in the kernel formula follows from disintegration. -/
theorem ae_rows {p : s.total.X.Ω → Prop} (hp : ∀ᵐ y ∂s.total.X.μ, p y) :
    ∀ᵐ x ∂X.X.μ, ∀ᵐ y ∂D.rows.ν x, p y :=
  (D.rowExtension hprob hmeas).ae_law hp

/-- The square dynamics send the row at almost every x to the row at T x. -/
theorem rows_preserving :
    ∀ᵐ x ∂X.X.μ, MeasurePreserving s.total.X.T (D.rows.ν x) (D.rows.ν (X.X.T x)) :=
  (D.rowExtension hprob hmeas).law_preserving

/-- Pulling back both factors of the integrand transports the row integral. -/
theorem row_integral_transport (k : s.total.X.H) (v : X.X.H) :
    ∀ᵐ x ∂X.X.μ,
      (∫ y, s.total.X.U k y * X.X.U v (s.right.π y) ∂D.rows.ν x) =
        ∫ y, k y * v (s.right.π y) ∂D.rows.ν (X.X.T x) := by
  have hk : ∀ᵐ y ∂s.total.X.μ, s.total.X.U k y = k (s.total.X.T y) :=
    Lp.coeFn_compMeasurePreserving k s.total.X.preserves
  have hv : ∀ᵐ y ∂s.total.X.μ, X.X.U v (s.right.π y) = v (s.right.π (s.total.X.T y)) :=
    (s.right.law.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving v X.X.preserves)).trans
        (s.right.intertwines.symm.fun_comp v)
  filter_upwards [D.rows_preserving hprob hmeas, D.ae_rows hprob hmeas (hk.and hv)]
    with x hT hrow
  refine Eq.trans ?_ (hT.integral_comp s.total.X.T.measurableEmbedding
    (fun y => k y * v (s.right.π y)))
  apply integral_congr_ae
  filter_upwards [hrow] with y hy
  exact congrArg₂ (· * ·) hy.1 hy.2

end Kernels

/-- The row integral formula intertwines simultaneous pullback of a bounded kernel
and its input with pullback of the output. -/
theorem KernelFormula.conj {D : Kernels s} (F : KernelFormula D)
    (hprob : ∀ x, IsProbabilityMeasure (D.rows.ν x)) (hmeas : Measurable D.rows.ν) :
    ∀ k, BoundedField D.hs k → ∀ v,
      D.op (s.total.X.U k) (X.X.U v) = X.X.U (D.op k v) := by
  intro k hk v
  have hk' : BoundedField D.hs (s.total.X.U k) := by
    obtain ⟨c, hc⟩ := hk
    exact ⟨c, by simpa only [pow_one] using D.hs.tr_uniform k c 1 hc⟩
  have hout : ∀ᵐ x ∂X.X.μ, X.X.U (D.op k v) x = D.op k v (X.X.T x) :=
    Lp.coeFn_compMeasurePreserving (D.op k v) X.X.preserves
  apply Lp.ext
  filter_upwards [F.op_apply _ hk' (X.X.U v), D.row_integral_transport hprob hmeas k v,
    X.X.preserves.quasiMeasurePreserving.ae (F.op_apply k hk v), hout] with x h₁ ht h₂ hu
  exact (h₁.trans ht).trans (hu.trans h₂).symm

end RigidProducts
