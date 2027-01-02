-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

namespace RigidProducts

private theorem gap_of_mem {s : ℕ → ℝ} {δ ε t : ℝ} (hg : Gap s δ ε)
    (ht : t ∈ {0} ∪ Set.range s) : ε ≤ |t - δ| := by
  rcases ht with ht | ⟨j, rfl⟩
  · rw [Set.mem_singleton_iff.mp ht, zero_sub, abs_neg]
    exact hg.1.trans (le_abs_self _)
  · exact hg.2 j

private theorem mark_sq_le {δ ε x y : ℝ} (hε : 0 < ε)
    (hx : ε ≤ |x - δ|) (hy : ε ≤ |y - δ|) :
    ε^2 * (mark δ x - mark δ y)^2 ≤ (x - y)^2 := by
  have cross {u v : ℝ} (hu : ε ≤ |u - δ|) (hu' : δ < u) (hv : ¬ δ < v) :
      ε ≤ |u - v| := by
    rw [abs_of_pos (sub_pos.mpr hu')] at hu
    exact (hu.trans (sub_le_sub_left (le_of_not_gt hv) u)).trans (le_abs_self _)
  rw [← mul_pow, sq_le_sq, abs_mul, abs_of_pos hε]
  unfold mark
  split_ifs with h₁ h₂ h₂
  · simp
  · simpa using cross hx h₁ h₂
  · rw [abs_sub_comm x y]
    simpa using cross hy h₂ h₁
  · simp

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X} {a : Axis C V}

theorem OverlapLaw.perturb (L : OverlapLaw a) :
    ∀ f g δ ε, BoundedField V f → BoundedField V g →
    C.Homogeneous (a.gram f) → C.Homogeneous (a.gram g) →
    0 < ε → Gap (C.spectrum (a.gram f)) δ ε → Gap (C.spectrum (a.gram g)) δ ε →
    ‖a.cut δ (a.gram g) - a.cut δ (a.gram f)‖ ≤ ε⁻¹ * ‖a.gram g - a.gram f‖ := by
  intro f g δ ε bf bg hf hg hε gf gg
  obtain ⟨l, m, w, hl, hm, hw, hgram, hcut⟩ := L.expansion f g bf bg hf hg
  rw [le_inv_mul_iff₀ hε]
  apply (sq_le_sq₀ (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow]
  refine hasSum_le ?_ ((hcut δ (hε.trans_le gf.1)).mul_left (ε^2)) hgram
  intro j
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mark_sq_le hε (gap_of_mem gf (hl j))
    (gap_of_mem gg (hm j))) (hw j)

end RigidProducts
