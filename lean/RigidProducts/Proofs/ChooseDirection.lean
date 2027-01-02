-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.WeakField
public import RigidProducts.Proofs.Deflate

@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts.WeakField
open RigidProducts.GeneralSpectral
variable {B : System} {X : Extension B}

/-- Select the first nonzero coordinate, defaulting to zero on the zero sequence. -/
private theorem firstNonzero :
    ∃ k : (ℕ → ℝ) → ℕ, Measurable k ∧ ∀ a : ℕ → ℝ, a (k a) ≠ 0 ∨ a = 0 := by
  classical
  let p (a : ℕ → ℝ) (n : ℕ) := a n ≠ 0 ∨ a = 0
  have hp (a : ℕ → ℝ) : ∃ n, p a n := by
    by_cases ha : a = 0
    · exact ⟨0, Or.inr ha⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp ha
    exact ⟨n, Or.inl hn⟩
  refine ⟨fun a => Nat.find (hp a), measurable_find hp ?_, fun a => Nat.find_spec (hp a)⟩
  intro n
  exact ((measurable_pi_apply n (measurableSet_singleton (0 : ℝ))).compl).union
    (measurableSet_singleton (0 : ℕ → ℝ))

/-- A measurable index can be evaluated after taking each scalar test. -/
private theorem reads_select (w : ℕ → ∀ b, Space X b) (hw : ∀ n, Reads X (w n))
    {i : B.Ω → ℕ} (hi : AEMeasurable i B.μ) : Reads X (fun b => w (i b) b) := by
  intro v
  have hm : AEMeasurable (fun b n => ⟪X.view.part b v, w n b⟫_ℂ) B.μ :=
    AEMeasurable.of_eval fun n => hw n v
  have he : Measurable (fun q : (ℕ → ℂ) × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact he.comp_aemeasurable (hm.prodMk hi)

/-- Normalize the first nonzero projected dense section on each nonzero fibre. -/
theorem chooseDirection (T P : ∀ b, Space X b →L[ℂ] Space X b)
    (hr : ∀ u : X.X.H, Reads X (fun b => P b (X.view.part b u)))
    (h : ∀ᵐ b ∂B.μ, (∀ x, T b (P b x) = (‖T b‖ : ℂ) • P b x) ∧ (P b = 0 ↔ T b = 0)) :
    ∃ e : ∀ b, Space X b, Reads X e ∧ ∀ᵐ b ∂B.μ, TopDirection (T b) (e b) := by
  obtain ⟨v, hd⟩ := X.view.dense_parts (X := X) rfl
  let w (n : ℕ) (b : B.Ω) := P b (X.view.part b (v n))
  have hw (n) : Reads X (w n) := hr (v n)
  let a (b : B.Ω) (n : ℕ) := ‖w n b‖
  have ha : AEMeasurable a B.μ := AEMeasurable.of_eval fun n => (hw n).norm
  obtain ⟨k, hk, hk_spec⟩ := firstNonzero
  let i (b : B.Ω) := k (a b)
  let u (b : B.Ω) := w (i b) b
  have hu : Reads X u := reads_select w hw (hk.comp_aemeasurable ha)
  refine ⟨fun b => (‖u b‖ : ℂ)⁻¹ • u b,
    hu.smul (Complex.measurable_ofReal.comp_aemeasurable hu.norm).inv, ?_⟩
  filter_upwards [hd, h] with b hden hb
  refine ⟨?_, ?_, ?_⟩
  · unfold u w
    rw [map_smul, hb.1, smul_comm]
  · intro ht
    have hu0 : u b = 0 := by
      unfold u w
      rw [hb.2.mpr ht]
      rfl
    rw [hu0, smul_zero]
  · intro ht
    have hn : ‖u b‖ ≠ 0 := by
      rcases hk_spec (a b) with hn | hz
      · exact hn
      apply False.elim
      apply ht
      apply hb.2.mp
      apply ContinuousLinearMap.ext
      intro x
      change P b x = 0
      refine hden.induction_on x (isClosed_eq (P b).continuous continuous_const) ?_
      intro n
      exact norm_eq_zero.mp (congrFun hz n)
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]

end RigidProducts.WeakField
