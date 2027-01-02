-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.HullLeast
public import RigidProducts.Proofs.BaseModule
public import RigidProducts.Proofs.OperatorTransport
public import RigidProducts.Proofs.Orthogonality

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {B Y : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- The full space of sections of a field of uniformly finite rank is closed in L². -/
theorem View.Full.isClosed {V : View B Y} {M : Submodule ℂ Y.H} {d : ℕ}
    (h : V.Full M d) : IsClosed (M : Set Y.H) := by
  obtain ⟨S, hdim, hmem⟩ := h
  have heq : M = V.fullSections S :=
    Submodule.ext fun f => (hmem f).trans View.mem_fullSections.symm
  rw [heq]
  apply V.isClosed_fullSections
  filter_upwards [hdim] with b hb
  have : FiniteDimensional ℂ (S b) := hb.1
  exact (S b).isClosed_of_finiteDimensional

/-- The kernel adjoint preserves essential boundedness of the Hilbert–Schmidt norm. -/
def BoundedAdjoints (D : Kernels s) : Prop :=
  ∀ k, BoundedField D.hs k → BoundedField D.hs (D.adj k)

/-- The usual conjugate-transpose formula suffices for bounded adjoints. Swapping the
coordinates preserves almost every conditional law of the square. -/
theorem Uniform.conj_swap
    (hadj : ∀ k : s.total.X.H, ∀ᵐ z ∂s.total.X.μ,
      D.adj k z = star (k (s.generates.choose (s.right.π z, s.left.π z)))) :
    ∀ k c, Uniform D.hs k c → Uniform D.hs (D.adj k) c := by
  let p (z : s.total.X.Ω) := (s.left.π z, s.right.π z)
  let r := s.generates.choose
  let σ := r ∘ Prod.swap ∘ p
  have hp : Measurable p := s.left.law.measurable.prodMk s.right.law.measurable
  obtain ⟨hr, hrec⟩ := s.generates.choose_spec
  have hσ : ∀ᵐ b ∂B.μ, MeasurePreserving σ (D.hs.ν b) (D.hs.ν b) := by
    rw [D.hs_law]
    filter_upwards [s.joint, s.total.ae_law hrec] with b hj hb
    refine ⟨hr.comp (measurable_swap.comp hp), ?_⟩
    change (s.total.law b).map p = _ at hj
    have hinv : r ∘ p =ᵐ[s.total.law b] id := hb
    change (s.total.law b).map (r ∘ Prod.swap ∘ p) = _
    rw [← Measure.map_map hr (measurable_swap.comp hp), ← Measure.map_map measurable_swap hp,
      hj, Measure.prod_swap, ← hj, Measure.map_map hr hp, Measure.map_congr hinv, Measure.map_id]
  intro k c hc
  have hform : ∀ᵐ b ∂B.μ, D.adj k =ᵐ[D.hs.ν b] star (k ∘ σ) := by
    rw [D.hs_law]
    exact s.total.ae_law (hadj k)
  filter_upwards [hc, hσ, hform, D.hs.represent k, D.hs.represent (D.adj k)]
    with b hb hswap he hk ha
  rw [Lp.norm_def, eLpNorm_congr_ae (ha.trans he), eLpNorm_star,
    eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable k).aestronglyMeasurable hswap,
    ← eLpNorm_congr_ae hk, ← Lp.norm_def]
  exact hb

theorem BoundedAdjoints.of_conj_swap (hadj : AdjointFormula D) :
    BoundedAdjoints D := by
  rintro k ⟨c, hc⟩
  exact ⟨c, Uniform.conj_swap hadj k c hc⟩

end RigidProducts
