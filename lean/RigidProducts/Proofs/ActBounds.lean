-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

/-- A uniform bound on the second factor turns fibrewise domination into an L² bound. -/
theorem norm_le_of_fibre_mul {B Y Z T : System} (U : View B Y) (V : View B Z)
    {W : View B T} {x : Y.H} {y : Z.H} {z : T.H} {c : ℝ} (hz : Uniform W z c)
    (h : ∀ᵐ b ∂B.μ, ‖U.part b x‖ ≤ ‖V.part b y‖ * ‖W.part b z‖) :
    ‖x‖ ≤ ‖y‖ * c := by
  unfold Uniform at hz
  have hc : 0 ≤ c := by
    obtain ⟨b, hb⟩ := hz.exists
    exact (norm_nonneg _).trans hb
  calc
    ‖x‖ = ‖U.size x‖ := (U.norm_size x).symm
    _ ≤ ‖c • V.size y‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h, hz, U.part_size x, V.part_size y, Lp.coeFn_smul c (V.size y)]
        with b hb hzb hx hy hs
      rw [hs, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_comm c, ← hx, ← hy]
      exact hb.trans (mul_le_mul_of_nonneg_left hzb (norm_nonneg _))
    _ = ‖y‖ * c := by rw [norm_smul, Real.norm_of_nonneg hc, V.norm_size, mul_comm]

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

variable {a : Axis C V} (h : FibreEstimates a)

include h

theorem FibreEstimates.left_est (f u : Z.X.H) (c : ℝ) (hu : Uniform V u c) :
    ‖a.cross f u‖ ≤ ‖f‖ * c :=
  norm_le_of_fibre_mul C.D.hs V hu (h.cross f u ⟨c, hu⟩)

theorem FibreEstimates.right_est (f u : Z.X.H) (c : ℝ) (hu : Uniform V u c) (hf : BoundedField V f) :
    ‖a.cross u f‖ ≤ ‖f‖ * c := by
  apply norm_le_of_fibre_mul C.D.hs V hu
  filter_upwards [h.cross u f hf] with b hb
  rwa [mul_comm]

theorem FibreEstimates.act_diff (P Q : C.K) (v : Z.X.H) (c : ℝ)
    (hP : BoundedField C.D.hs P) (hQ : BoundedField C.D.hs Q) (hv : Uniform V v c) :
    ‖a.act P v - a.act Q v‖ ≤ ‖P - Q‖ * c :=
  norm_le_of_fibre_mul V C.D.hs hv (h.act P Q v hP hQ)

end RigidProducts
