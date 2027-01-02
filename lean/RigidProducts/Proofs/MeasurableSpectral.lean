-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.WeakOps
public import RigidProducts.Proofs.PowerTop
public import RigidProducts.Proofs.PeelPositive
public import RigidProducts.Proofs.ChooseDirection
public import RigidProducts.Proofs.WeakGS
public import RigidProducts.Proofs.Greedy
public import RigidProducts.Proofs.JoinFrame

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace RigidProducts
namespace WeakField
open GeneralSpectral
variable {B : System} {X : Extension B}

/-- The strong limit of normalized powers gives the top projection on every
nonzero positive fibre. Choose a measurable unit section in its range. -/
theorem top_section (T : Operators X) (hT : Acts X T)
    (hp : ∀ᵐ b ∂B.μ, PositiveCompact (T b)) :
    ∃ e : ∀ b, Space X b, Reads X e ∧ ∀ᵐ b ∂B.μ, TopDirection (T b) (e b) := by
  classical
  let P : Operators X := fun b =>
    if h : PositiveCompact (T b) then (power_top h).choose else 0
  have hl : ∀ᵐ b ∂B.μ, ∀ x,
      Tendsto (fun n : ℕ => (((‖T b‖⁻¹ : ℝ) • T b) ^ n) x) atTop (𝓝 (P b x)) := by
    filter_upwards [hp] with b hb
    simp only [P, dite_eq_left hb]
    exact (power_top hb).choose_spec.1
  have hP : Acts X P := Acts.limit (fun n => (hT.smul hT.norm.inv).power n) hl
  apply chooseDirection T P hP
  filter_upwards [hp] with b hb
  simp only [P, dite_eq_left hb]
  exact (power_top hb).choose_spec.2

/-- One common sequence of residual fields suffices, since countably many
conull sets may be intersected before applying the fibre argument. -/
theorem positive_sections (T : Operators X) (hT : Acts X T)
    (hp : ∀ᵐ b ∂B.μ, PositiveCompact (T b)) :
    ∃ e : ℕ → ∀ b, Space X b, (∀ n, Reads X (e n)) ∧ ∀ᵐ b ∂B.μ,
      (∀ j, T b (e j b) = (number (T b) j : ℂ) • e j b) ∧
      (∀ j, number (T b) j ≠ 0 → e j b ≠ 0) ∧
      (∀ j, number (T b) j = 0 → e j b = 0) ∧
      Orthonormal ℂ (fun i : {i // e i b ≠ 0} => e i b) ∧
      (∀ x, (∀ j, ⟪e j b, x⟫_ℂ = 0) → T b x = 0) := by
  let S := {U : Operators X // Acts X U ∧ ∀ᵐ b ∂B.μ, PositiveCompact (U b)}
  have top (U : S) := top_section U.val U.property.1 U.property.2
  let v (U : S) := (top U).choose
  let step (U : S) : S := ⟨fun b => removeTop (U.val b) (v U b),
    U.property.1.deflate (top U).choose_spec.1, by
      filter_upwards [U.property.2, (top U).choose_spec.2] with b hb he
      exact hb.removeTop_pos he⟩
  let R : ℕ → S := Nat.rec ⟨T,hT,hp⟩ (fun _ => step)
  refine ⟨fun n => v (R n), fun n => (top (R n)).choose_spec.1, ?_⟩
  have hd : ∀ᵐ b ∂B.μ, ∀ j, TopDirection ((R j).val b) (v (R j) b) :=
    ae_all_iff.mpr fun j => (top (R j)).choose_spec.2
  filter_upwards [hp, hd] with b hb hd'
  obtain ⟨hn, he, hne, ho, hc⟩ := greedy_spectral (T b) hb (fun n => (R n).val b)
    (fun n => v (R n) b) rfl hd' (fun _ => rfl)
  exact ⟨he, hne, fun j hj => (hd' j).2.1 (norm_eq_zero.mp ((hn j).symm.trans hj)), ho, hc⟩

/-- Complementary powers project onto the kernel. The images of a countable
dense family span it densely, and Gram–Schmidt keeps the sections measurable. -/
theorem kernel_sections (T : Operators X) (hT : Acts X T)
    (hp : ∀ᵐ b ∂B.μ, PositiveCompact (T b)) :
    ∃ f : ℕ → ∀ b, Space X b, (∀ n, Reads X (f n)) ∧ ∀ᵐ b ∂B.μ,
      Orthonormal ℂ (fun i : {i // f i b ≠ 0} => f i b) ∧
      ∃ (P : Space X b →L[ℂ] Space X b) (v : ℕ → Space X b),
        (∀ x, T b (P x) = 0) ∧ (∀ x, T b x = 0 → P x = x) ∧ DenseRange v ∧
        Submodule.span ℂ (Set.range (fun i => f i b)) =
          Submodule.span ℂ (Set.range (fun i => P (v i))) := by
  classical
  let P : Operators X := fun b =>
    if h : PositiveCompact (T b) then (kernel_power h).choose else 0
  have hl : ∀ᵐ b ∂B.μ, ∀ x, Tendsto
      (fun n : ℕ => (((1 : Space X b →L[ℂ] Space X b) - (‖T b‖⁻¹ : ℝ) • T b) ^ n) x)
        atTop (𝓝 (P b x)) := by
    filter_upwards [hp] with b hb
    simp only [P, dite_eq_left hb]
    exact (kernel_power hb).choose_spec.1
  have hP : Acts X P := Acts.limit (fun n => (hT.smul hT.norm.inv).complement.power n) hl
  obtain ⟨v, hv⟩ := X.view.dense_parts (X := X) rfl
  obtain ⟨f, hf, hspan⟩ := orthogonalize
    (fun i b => P b (X.view.part b (v i))) (fun i => hP (v i)) (fun _ _ h g => h.pair g)
  refine ⟨f,hf,?_⟩
  filter_upwards [hp, hv] with b hb hd
  refine ⟨(hspan b).1, P b, _, ?_, ?_, hd, (hspan b).2⟩
  · simp only [P, dite_eq_left hb]
    exact (kernel_power hb).choose_spec.2.1
  · simp only [P, dite_eq_left hb]
    exact (kernel_power hb).choose_spec.2.2

/-- Measurable spectral theorem for a positive compact field acting on the
sections of the disintegration. The two slots distinguish positive and kernel directions. -/
theorem spectral (X : Extension B) : SingleFieldSpectralTheorem X.view := by
  intro T ha hp
  have hT : Acts X T := by
    intro u
    obtain ⟨v, hv⟩ := ha u
    exact (part X v).congr hv
  obtain ⟨e, he, he'⟩ := positive_sections T hT hp
  obtain ⟨f, hf, hf'⟩ := kernel_sections T hT hp
  let g (b : B.Ω) (i : Slot) := if i.2 then e i.1 b else f i.1 b
  have hall : ∀ᵐ b ∂B.μ,
      (∀ i, T b (g b i) = (padded (number (T b)) i : ℂ) • g b i) ∧
      Orthonormal ℂ (fun i : {i // g b i ≠ 0} => g b i) ∧
      Dense (Submodule.span ℂ (Set.range (g b)) : Set (Space X b)) := by
    filter_upwards [hp, he', hf'] with b hb heig hker
    obtain ⟨h₁, _, hz, ho, hc⟩ := heig
    obtain ⟨ho', P, v, hp1, hp2, hd, hs⟩ := hker
    exact join_frame _ hb _ _ ho ho' h₁ hz hc P hp1 hp2 v hd hs
  have hmeas (i : Slot) : ∃ u : X.X.H, ∀ᵐ b ∂B.μ, X.view.part b u = g b i := by
    have hr : Reads X (fun b => g b i) := by
      rcases i with ⟨j,flag⟩
      cases flag
      · exact hf j
      · exact he j
    apply hr.represent
    filter_upwards [hall] with b hb
    by_cases h : g b i = 0
    · rw [h, norm_zero]
      exact zero_le_one
    · exact (hb.2.1.1 ⟨i,h⟩).le
  refine ⟨⟨g, hmeas, hall.mono fun _ h => h.2.1, hall.mono fun _ h => h.2.2⟩, ?_⟩
  filter_upwards [hall, he'] with b hb heig
  exact ⟨hb.1, heig.2.1⟩

end RigidProducts.WeakField
