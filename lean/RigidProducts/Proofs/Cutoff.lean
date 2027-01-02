-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.Return
public import RigidProducts.Proofs.Overlap
public import RigidProducts.Proofs.Coefficients
public import RigidProducts.Proofs.Flattening
public import RigidProducts.Proofs.OverlapBasis
public import RigidProducts.Proofs.DiagBasis

@[expose] public section

open Filter

namespace RigidProducts

private theorem gap_of_summable {s : ℕ → ℝ} (hs : Summable s) {δ : ℝ}
    (hd : 0 < δ) (ha : ∀ j, s j ≠ δ) : ∃ ε > 0, Gap s δ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos hd)))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.range (N + 1))
    (fun j => |s j - δ|) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  refine ⟨min (δ / 2) |s i - δ|, lt_min (half_pos hd) (abs_pos.mpr (sub_ne_zero.mpr (ha i))),
    (min_le_left _ _).trans (half_le_self hd.le), ?_⟩
  intro j
  rcases le_or_gt j N with hj | hj
  · exact (min_le_right _ _).trans (hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · exact (min_le_left _ _).trans (le_trans (by linarith [hN j hj.le]) (neg_le_abs (s j - δ)))

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X} {a : Axis C V}

private theorem spectrum_pow (C : Coordinate X) (k : C.K) (m : ℕ) :
    C.spectrum ((C.square.total.X.U ^ m) k) = C.spectrum k := by
  funext j
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change ‖C.D.singular j (C.square.total.X.U ((C.square.total.X.U ^ m) k))‖ = _
    rw [C.ops.sv_tr, LinearIsometryEquiv.norm_map]
    exact ih

theorem SpectralLaws.rigid_cut (L : SpectralLaws a) {n : Times} (ht : TrivialAt B n)
    {f : Z.X.H} (hf : Rigid Z.X n f) (hg : Rigid C.square.total.X n (a.gram f))
    (hc : C.Homogeneous (a.gram f)) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ j, C.spectrum (a.gram f) j ≠ δ) :
    Rigid C.square.total.X n (a.cut δ (a.gram f)) := by
  have uf := uniform_return V ht f hf
  have bf : BoundedField V f := ⟨_, uf⟩
  obtain ⟨ε, he, hgap⟩ := gap_of_summable (L.resolution.diagonal.trace f bf hc).summable hd ha
  have estimate (m : ℕ) :
      ‖(C.square.total.X.U ^ m) (a.cut δ (a.gram f)) - a.cut δ (a.gram f)‖ ≤
        ε⁻¹ * ‖(C.square.total.X.U ^ m) (a.gram f) - a.gram f‖ := by
    let g := (Z.X.U ^ m) f
    have bg : BoundedField V g := ⟨_, V.tr_uniform f _ m uf⟩
    have htr : a.gram g = (C.square.total.X.U ^ m) (a.gram f) := L.flatten.cross_tr f f m bf bf
    have hcg : C.Homogeneous (a.gram g) := by
      rw [htr]
      exact C.ops.singular_const ht (rigid_pow hg m)
    have hgap' : Gap (C.spectrum (a.gram g)) δ ε := by
      rw [htr, spectrum_pow]
      exact hgap
    have h := L.paired.overlap.perturb f g δ ε bf bg hc hcg he hgap hgap'
    rw [htr, L.cut_tr f δ m bf hc hd] at h
    exact h
  rw [Rigid, tendsto_iff_dist_tendsto_zero] at hg ⊢
  simp only [dist_eq_norm] at hg ⊢
  have hlim := hg.const_mul ε⁻¹
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun i => estimate (n i))

end RigidProducts
