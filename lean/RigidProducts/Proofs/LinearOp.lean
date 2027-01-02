-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Both factors are restrictions of global L² vectors, so their product is
integrable on almost every row, even without a uniform bound on the kernel. -/
theorem KernelFormula.row_integrable (F : KernelFormula D) (k : s.total.X.H) (f : X.X.H) :
    ∀ᵐ x ∂X.X.μ, Integrable (fun y => k y * f (s.right.π y)) (D.rows.ν x) := by
  filter_upwards [D.rows.represent k, D.rows.represent (s.right.pull f),
    F.ae_rows (Lp.coeFn_compMeasurePreserving f s.right.law)] with x hk hf hp
  have hk₂ : MemLp k 2 (D.rows.ν x) :=
    (memLp_congr_ae hk).mp (Lp.memLp (D.rows.part x k))
  have hf₂ : MemLp (f ∘ s.right.π) 2 (D.rows.ν x) :=
    (memLp_congr_ae (hf.trans hp)).mp (Lp.memLp (D.rows.part x (s.right.pull f)))
  exact hk₂.integrable_mul hf₂

/-- The row integral is additive in bounded kernels. -/
theorem KernelFormula.add (F : KernelFormula D) (k l : s.total.X.H)
    (hk : BoundedField D.hs k) (hl : BoundedField D.hs l) :
    D.op (k + l) = D.op k + D.op l := by
  have hkl : BoundedField D.hs (k + l) := by
    obtain ⟨c, hc⟩ := hk
    obtain ⟨d, hd⟩ := hl
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd, D.hs.part_add k l] with b h₁ h₂ h
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  apply ContinuousLinearMap.ext
  intro f
  change D.op (k + l) f = D.op k f + D.op l f
  apply Lp.ext
  filter_upwards [F.op_apply (k + l) hkl f, F.op_apply k hk f, F.op_apply l hl f,
    Lp.coeFn_add (D.op k f) (D.op l f), F.ae_rows (Lp.coeFn_add k l),
    F.row_integrable k f, F.row_integrable l f] with x hsum h₁ h₂ hout hin ik il
  rw [hsum, hout, Pi.add_apply, h₁, h₂, ← integral_add ik il]
  apply integral_congr_ae
  filter_upwards [hin] with y hy
  rw [hy, Pi.add_apply, add_mul]

/-- The row integral is complex homogeneous in bounded kernels. -/
theorem KernelFormula.smul (F : KernelFormula D) (z : ℂ) (k : s.total.X.H)
    (hk : BoundedField D.hs k) : D.op (z • k) = z • D.op k := by
  have hzk : BoundedField D.hs (z • k) := by
    obtain ⟨c, hc⟩ := hk
    refine ⟨‖z‖ * c, ?_⟩
    filter_upwards [hc, D.hs.part_smul z k] with b hb h
    rw [h, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg z)
  apply ContinuousLinearMap.ext
  intro f
  change D.op (z • k) f = z • D.op k f
  apply Lp.ext
  filter_upwards [F.op_apply (z • k) hzk f, F.op_apply k hk f,
    Lp.coeFn_smul z (D.op k f), F.ae_rows (Lp.coeFn_smul z k)] with x hz h hout hin
  rw [hz, hout, Pi.smul_apply, h, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hin] with y hy
  rw [hy, Pi.smul_apply, smul_mul_assoc]

end RigidProducts
