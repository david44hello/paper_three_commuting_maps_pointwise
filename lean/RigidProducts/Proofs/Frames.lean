-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.FiniteRank

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

variable {X Y : System} (V : View X Y) {n : Times}

private theorem View.rigid_size {f : Y.H} (hf : Rigid Y n f) : Rigid X n (V.size f) := by
  have hL : LipschitzWith 1 V.size := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa using V.dist_size u v
  have hp (k : ℕ) : V.size ((Y.U ^ k) f) = (X.U ^ k) (V.size f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, V.equiv_size, ih]
  unfold Rigid at hf ⊢
  simpa only [Function.comp_def, hp] using (hL.continuous.tendsto f).comp hf

/-- A returning vector has its global norm in almost every fibre over a trivial base. -/
theorem View.ae_norm (ht : TrivialAt X n) {f : Y.H} (hf : Rigid Y n f) :
    ∀ᵐ x ∂X.μ, ‖V.part x f‖ = ‖f‖ := by
  obtain ⟨c, hc⟩ := ht _ (V.rigid_size hf)
  change Lp.const 2 X.μ c = V.size f at hc
  have hn := V.norm_size f
  rw [← hc, Lp.norm_const _ _ _ (by norm_num), probReal_univ, Real.one_rpow, mul_one] at hn
  have hp := V.part_size f
  rw [← hc] at hp
  filter_upwards [hp, Lp.coeFn_const 2 X.μ c] with x hx hcx
  rw [hx, hcx]
  exact hn

private theorem View.ae_inner (ht : TrivialAt X n) {f g : Y.H}
    (hf : Rigid Y n f) (hg : Rigid Y n g) :
    ∀ᵐ x ∂X.μ, ⟪V.part x f, V.part x g⟫_ℂ = ⟪f, g⟫_ℂ := by
  have h (z : ℂ) : ∀ᵐ x ∂X.μ, ‖V.part x f + z • V.part x g‖ = ‖f + z • g‖ := by
    have hr : f + z • g ∈ returning Y n :=
      (returning Y n).add_mem hf ((returning Y n).smul_mem z hg)
    filter_upwards [V.ae_norm ht hr, V.part_add f (z • g), V.part_smul z g] with x hx ha hz
    rwa [ha, hz] at hx
  filter_upwards [h 1, h (-1), h (-RCLike.I), h RCLike.I] with x h₁ h₂ h₃ h₄
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h₁ h₂ h₃
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four, h₁, h₂, h₃, h₄]

/-- A uniform fibre dimension bound also bounds the scalar dimension of returning sections. -/
theorem View.scalar_dimension (ht : TrivialAt X n) {S : Submodule ℂ Y.H} {d : ℕ}
    (hs : S ≤ returning Y n) (hd : V.Fits S d) :
    FiniteDimensional ℂ S ∧ Module.finrank ℂ S ≤ d := by
  obtain ⟨F, hdim, hmem⟩ := hd
  apply dimension_from_frames
  intro m v hv ho
  have hF : ∀ᵐ x ∂X.μ, ∀ i, V.part x (v i) ∈ F x :=
    ae_all_iff.mpr fun i => hmem _ (hv i)
  have hinner : ∀ᵐ x ∂X.μ, ∀ i j, ⟪V.part x (v i), V.part x (v j)⟫_ℂ = ⟪v i, v j⟫_ℂ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => V.ae_inner ht (hs (hv i)) (hs (hv j))
  obtain ⟨x, ⟨hfd, hle⟩, hx, hij⟩ := (hdim.and (hF.and hinner)).exists
  let w : Fin m → F x := fun i => ⟨V.part x (v i), hx i⟩
  have hw : Orthonormal ℂ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (hij i j).trans (orthonormal_iff_ite.mp ho i j)
  simpa only [Fintype.card_fin] using hw.linearIndependent.fintype_card_le_finrank.trans hle

end RigidProducts
