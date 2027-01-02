-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.SectionViews

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

/-- A uniform bound on fibre norms is preserved by every forward iterate. -/
theorem View.tr_uniform {B Y : System} (V : View B Y) (f : Y.H) (c : ℝ) (m : ℕ)
    (hf : Uniform V f c) : Uniform V ((Y.U ^ m) f) c := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    let g := (Y.U ^ m) f
    have hsize : ∀ᵐ b ∂B.μ, ‖V.size g b‖ ≤ c := by
      filter_upwards [V.part_size g, ih] with b hp hb
      rwa [← hp]
    have hU : ∀ᵐ b ∂B.μ, B.U (V.size g) b = V.size g (B.T b) :=
      Lp.coeFn_compMeasurePreserving (V.size g) B.preserves
    filter_upwards [V.part_size (Y.U g), hU, B.preserves.quasiMeasurePreserving.ae hsize]
      with b hp hu hb
    rw [hp, V.equiv_size, hu]
    exact hb

/-- On almost every probability fibre a constant kernel has norm equal to its modulus. -/
theorem Kernels.const_bounded {B : System} {X : Extension B} {s : Pair X X}
    (D : Kernels s) (k : s.total.X.H) (hk : k ∈ s.total.X.consts) : BoundedField D.hs k := by
  obtain ⟨z, hz⟩ := hk
  have hkz : ∀ᵐ y ∂s.total.X.μ, k y = z := by
    change Lp.const 2 s.total.X.μ z = k at hz
    rw [← hz]
    exact Lp.coeFn_const 2 s.total.X.μ z
  have h := s.total.ae_law hkz
  rw [← D.hs_law] at h
  refine ⟨‖z‖, ?_⟩
  filter_upwards [D.hs.represent k, h] with b hp hb
  have : IsProbabilityMeasure (D.hs.ν b) := by
    rw [D.hs_law]
    infer_instance
  have he : D.hs.part b k = Lp.const 2 (D.hs.ν b) z :=
    Lp.ext ((hp.trans hb).trans (Lp.coeFn_const 2 (D.hs.ν b) z).symm)
  rw [he, Lp.norm_const _ _ _ (by norm_num), probReal_univ, Real.one_rpow, mul_one]

end RigidProducts
