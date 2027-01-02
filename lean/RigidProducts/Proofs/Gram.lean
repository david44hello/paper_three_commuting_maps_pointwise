-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Return
public import RigidProducts.Proofs.Flattening
public import RigidProducts.Proofs.ActBounds

@[expose] public section

open Filter

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    {a : Axis C V} (L : SpectralLaws a) {n : Times}

include L

theorem SpectralLaws.rigid_gram (ht : TrivialAt B n) {f : Z.X.H} (hf : Rigid Z.X n f) :
    Rigid C.square.total.X n (a.gram f) := by
  have uf := uniform_return V ht f hf
  have bf : BoundedField V f := ⟨_, uf⟩
  rw [Rigid, tendsto_iff_dist_tendsto_zero] at hf ⊢
  simp only [dist_eq_norm] at hf ⊢
  have hterm := hf.mul_const ‖f‖
  have hlim := hterm.add hterm
  simp only [zero_mul, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) ?_
  intro i
  let f' := (Z.X.U ^ n i) f
  have uf' : Uniform V f' ‖f‖ := V.tr_uniform f _ (n i) uf
  have hdiff : (C.square.total.X.U ^ n i) (a.gram f) - a.gram f =
      a.cross (f' - f) f' + a.cross f (f' - f) := by
    rw [Axis.gram, ← L.flatten.cross_tr f f _ bf bf, L.sub_left f' f f' ⟨_, uf'⟩ bf ⟨_, uf'⟩,
      L.sub_right f' f f ⟨_, uf'⟩ bf bf, sub_add_sub_cancel]
  dsimp only
  rw [hdiff]
  exact (norm_add_le _ _).trans
    (add_le_add (L.estimates.left_est _ _ _ uf') (L.estimates.right_est _ _ _ uf ⟨‖f‖ + ‖f‖, by
      filter_upwards [V.part_add (f' - f) f, uf', uf] with b h h₁ h₂
      rw [sub_add_cancel] at h
      rw [eq_sub_iff_add_eq.mpr h.symm]
      exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)⟩))

theorem SpectralLaws.gram_homogeneous (ht : TrivialAt B n) {f : Z.X.H} (hf : Rigid Z.X n f) :
    C.Homogeneous (a.gram f) :=
  C.ops.singular_const ht (L.rigid_gram ht hf)

end RigidProducts
