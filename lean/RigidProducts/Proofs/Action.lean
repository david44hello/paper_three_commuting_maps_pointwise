-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Return
public import RigidProducts.Proofs.Tail
public import RigidProducts.Proofs.Reduction
public import RigidProducts.Proofs.Coefficients
public import RigidProducts.Proofs.ActBounds
public import RigidProducts.Proofs.Orthogonal
public import RigidProducts.Proofs.CutBasis
public import RigidProducts.Proofs.DiagBasis

@[expose] public section

open Filter Topology

namespace RigidProducts

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    {a : Axis C V} (L : SpectralLaws a) {n : Times}

include L

theorem SpectralLaws.rigid_act (ht : TrivialAt B n) {P : C.K} {d : ℕ}
    (hp : C.D.Proj P d)
    (transport : ∀ (v : Z.X.H) (m : ℕ), (Z.X.U ^ m) (a.act P v) =
      a.act ((C.square.total.X.U ^ m) P) ((Z.X.U ^ m) v))
    (hr : Rigid C.square.total.X n P)
    {f : Z.X.H} (hf : Rigid Z.X n f) : Rigid Z.X n (a.act P f) := by
  have uf := uniform_return V ht f hf
  obtain ⟨c, up⟩ := hp.1
  have contract (v : Z.X.H) : ‖a.act P v‖ ≤ ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [L.representation.pyth P d hp v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [Rigid, tendsto_iff_dist_tendsto_zero] at hr hf ⊢
  simp only [dist_eq_norm] at hr hf ⊢
  have hlim := (hr.mul_const ‖f‖).add hf
  simp only [zero_mul, zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) ?_
  intro j
  let g := (Z.X.U ^ n j) f
  have ug : Uniform V g ‖f‖ := V.tr_uniform f _ (n j) uf
  have bp : BoundedField C.D.hs ((C.square.total.X.U ^ n j) P) :=
    ⟨c, C.D.hs.tr_uniform P c (n j) up⟩
  dsimp only
  rw [transport f (n j), ← sub_add_sub_cancel _ (a.act P g) (a.act P f)]
  apply (norm_add_le _ _).trans
  refine add_le_add (L.estimates.act_diff _ P g _ bp hp.1 ug) ?_
  rw [← map_sub]
  exact contract (g - f)

/-- Subtract the retained spectral mass from the full trace. -/
theorem SpectralLaws.loss (f : Z.X.H) (δ : ℝ) (bf : BoundedField V f)
    (hc : C.Homogeneous (a.gram f)) (hd : 0 < δ) :
    ‖f - a.act (a.cut δ (a.gram f)) f‖^2 =
      ∑' j, if C.spectrum (a.gram f) j ≤ δ then C.spectrum (a.gram f) j else 0 := by
  obtain ⟨d, hp⟩ := L.basis.cut_rank.spectral L.resolution.diagonal.trace f δ bf hc hd
  have h := (L.resolution.diagonal.trace f bf hc).sub (L.resolution.diagonal.retained f δ bf hc hd)
  rw [L.representation.pyth _ _ hp f, add_sub_cancel_left] at h
  refine Eq.trans h.tsum_eq.symm (tsum_congr fun j => ?_)
  by_cases hj : δ < C.spectrum (a.gram f) j
  · simp [hj, not_le.mpr hj]
  · simp [hj, le_of_not_gt hj]

theorem SpectralLaws.loss_zero (ht : TrivialAt B n) {f : Z.X.H} (hf : Rigid Z.X n f)
    (hc : C.Homogeneous (a.gram f)) (δ : ℕ → ℝ) (hd : ∀ k, 0 < δ k)
    (hl : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ‖f - a.act (a.cut (δ k) (a.gram f)) f‖^2) atTop (𝓝 0) := by
  have bf : BoundedField V f := ⟨_, uniform_return V ht f hf⟩
  have hs := (L.resolution.diagonal.trace f bf hc).summable
  exact (trace_tail_zero (C.spectrum (a.gram f)) (fun _ => norm_nonneg _) hs δ hl).congr'
    (Eventually.of_forall fun k => (L.loss f (δ k) bf hc (hd k)).symm)

end RigidProducts
