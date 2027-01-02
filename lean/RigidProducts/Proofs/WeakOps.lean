-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.MeasureNumbers
public import RigidProducts.Proofs.RepresentField
public import RigidProducts.Proofs.Deflate

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

namespace RigidProducts.WeakField
open GeneralSpectral
variable {B : System} {X : Extension B} {u v : ∀ b, Space X b} {T : Operators X}

/-- Every weakly measurable field is a scalar multiple of a global section.
Dividing by one plus its norm avoids a choice on the zero set. -/
theorem Reads.scale (h : Reads X u) :
    ∃ f : X.X.H, ∃ c : B.Ω → ℂ, AEMeasurable c B.μ ∧
      ∀ᵐ b ∂B.μ, u b = c b • X.view.part b f := by
  let c (b : B.Ω) : ℂ := ↑(1 + ‖u b‖)
  have hc : AEMeasurable c B.μ :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable (aemeasurable_const.add h.norm)
  have hb (b) : ‖(c b)⁻¹ • u b‖ ≤ 1 := by
    rw [norm_smul, norm_inv, inv_mul_le_iff₀]
    · simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖u b‖)]
      linarith
    · simp only [c, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖u b‖)]
      positivity
  obtain ⟨f, hf⟩ := (h.smul hc.inv).represent (Eventually.of_forall hb)
  refine ⟨f,c,hc,?_⟩
  filter_upwards [hf] with b he
  rw [he, Pi.inv_apply, smul_inv_smul₀ (show c b ≠ 0 by unfold c; exact_mod_cast (by positivity : (1:ℝ) + ‖u b‖ ≠ 0))]

theorem Reads.pair (h : Reads X u) (g : Reads X v) :
    AEMeasurable (fun b => ⟪u b, v b⟫_ℂ) B.μ := by
  obtain ⟨f,c,hc,hf⟩ := h.scale
  refine ((Complex.continuous_conj.measurable.comp_aemeasurable hc).mul (g f)).congr ?_
  filter_upwards [hf] with b hb
  rw [hb, inner_smul_left]
  rfl

theorem Acts.apply (hT : Acts X T) (hu : Reads X u) : Reads X (fun b => T b (u b)) := by
  obtain ⟨f,c,hc,hf⟩ := hu.scale
  apply ((hT f).smul hc).congr
  filter_upwards [hf] with b hb
  rw [hb, map_smul]

theorem Acts.smul (hT : Acts X T) {c : B.Ω → ℝ} (hc : AEMeasurable c B.μ) :
    Acts X (fun b => c b • T b) := by
  intro u
  refine ((hT u).smul (Complex.continuous_ofReal.measurable.comp_aemeasurable hc)).congr ?_
  exact Eventually.of_forall fun b => Complex.coe_smul _ _

theorem Acts.complement (hT : Acts X T) : Acts X (fun b => (1 : Space X b →L[ℂ] Space X b) - T b) :=
  fun u => (part X u).sub (hT u)

theorem Acts.power (hT : Acts X T) (n : ℕ) : Acts X (fun b => T b ^ n) := by
  induction n with
  | zero => exact part X
  | succ n ih =>
    intro u
    simp_rw [pow_succ']
    exact hT.apply (ih u)

theorem Acts.limit {A : ℕ → Operators X} (hA : ∀ n, Acts X (A n))
    (hl : ∀ᵐ b ∂B.μ, ∀ x, Tendsto (fun i => A i b x) atTop (𝓝 (T b x))) : Acts X T := by
  intro u v
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hA n u v) ?_
  filter_upwards [hl] with b hb
  exact tendsto_const_nhds.inner (hb (X.view.part b u))

theorem Acts.deflate (hT : Acts X T) (hu : Reads X u) :
    Acts X (fun b => removeTop (T b) (u b)) := by
  intro f
  simp_rw [removeTop_apply]
  exact (hT f).sub ((hu.smul (hu.pair (part X f))).smul
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hT.norm))

end RigidProducts.WeakField
