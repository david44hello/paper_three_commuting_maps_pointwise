-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.FieldMeas

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {n : Times}
  {P : s.total.X.H} {T : X.X.H →L[ℂ] X.X.H}

/-- The canonical view gives the intrinsic section condition and the same
countable family of generators on almost every fibre. -/
theorem intrinsic_module {M : Submodule ℂ X.X.H} (h : X.view.FiniteModule M) :
    X.FiniteModule M := by
  obtain ⟨d, S, hdim, hmem, ⟨A, hc, hA, hspan⟩, -⟩ :=
    h.measurableFiniteModule X.view_ν
  refine ⟨h.1, d, S, hdim, ?_, A, hc, hA, ?_⟩
  · intro f
    rw [hmem f]
    apply Filter.eventually_congr
    filter_upwards [X.view.represent f] with b hb
    constructor
    · exact fun hf => ⟨X.view.part b f, hf, hb⟩
    · rintro ⟨v, hv, he⟩
      have eq : X.view.part b f = v := Lp.ext (hb.trans he.symm)
      rwa [eq]
  · have hrep : ∀ᵐ b ∂B.μ, ∀ f ∈ A, X.view.part b f =ᵐ[X.law b] f :=
      (ae_ball_iff hc).mpr fun f _ => X.view.represent f
    filter_upwards [hspan, hrep] with b hs hb
    refine hs.trans (congrArg (Submodule.span ℂ) ?_)
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, hb f hf⟩
    · rintro ⟨f, hf, he⟩
      exact ⟨f, hf, Lp.ext ((hb f hf).trans he.symm)⟩

/-- A cylinder for the canonical views gives an intrinsic approximant on
the same finite window. -/
theorem intrinsic_approximant {ι : Type} {Y : ι → Extension B} (p : Product Y)
    {v : p.total.X.H} (h : p.Cylinder (fun i => (Y i).view) n v) :
    p.Approximant n v := by
  obtain ⟨hv, w, u, ⟨hu, M, hM, ht⟩, hp⟩ := h
  exact ⟨hv, w, u, hp, hu, M, fun i => intrinsic_module (hM i), ht⟩

end RigidProducts
