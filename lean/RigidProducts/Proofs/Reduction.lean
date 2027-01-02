-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter

namespace RigidProducts

/-- A positive threshold selects finitely many terms, counted with multiplicity.
Their total contribution is at least the threshold times their number. -/
theorem finite_superlevel_and_ncard_mul_le {a : ℕ → ℝ} {t δ : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hsum : HasSum a t) (hd : 0 < δ) :
    {j | δ < a j}.Finite ∧ ({j | δ < a j}.ncard : ℝ) * δ ≤ t := by
  have hfin : {j | δ < a j}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hsum.summable.tendsto_atTop_zero.eventually (gt_mem_nhds hd))
    refine (Set.finite_Iio N).subset ?_
    intro j hj
    exact lt_of_not_ge fun h => lt_asymm hj (hN j h)
  refine ⟨hfin, ?_⟩
  calc
    _ = ∑ _j ∈ hfin.toFinset, δ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    _ ≤ ∑ j ∈ hfin.toFinset, a j :=
      Finset.sum_le_sum fun j hj => le_of_lt (hfin.mem_toFinset.mp hj)
    _ ≤ ∑' j, a j := hsum.summable.sum_le_tsum _ (fun j _ => ha j)
    _ = t := hsum.tsum_eq

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

variable {a : Axis C V} (S : CutRankLaw a)
    (trace : ∀ f, BoundedField V f → C.Homogeneous (a.gram f) →
      HasSum (C.spectrum (a.gram f)) (‖f‖^2))

include S trace

/-- The trace controls the rank of every positive cutoff, even at an eigenvalue. -/
theorem CutRankLaw.spectral_bound (f : Z.X.H) (δ : ℝ) (bf : BoundedField V f)
    (hc : C.Homogeneous (a.gram f)) (hd : 0 < δ) :
    ∃ d, C.D.Proj (a.cut δ (a.gram f)) d ∧ (d : ℝ) ≤ ‖f‖^2 / δ := by
  obtain ⟨hfin, hle⟩ := finite_superlevel_and_ncard_mul_le
    (fun _ => norm_nonneg _) (trace f bf hc) hd
  exact ⟨_, S.proj f δ bf hc hd hfin, (le_div_iff₀ hd).mpr hle⟩

/-- Use `S.spectral L.trace` in place of `L.spectral` for a homogeneous Gram field. -/
theorem CutRankLaw.spectral (f : Z.X.H) (δ : ℝ) (bf : BoundedField V f)
    (hc : C.Homogeneous (a.gram f)) (hd : 0 < δ) :
    ∃ d, C.D.Proj (a.cut δ (a.gram f)) d := by
  obtain ⟨d, hp, _⟩ := S.spectral_bound trace f δ bf hc hd
  exact ⟨d, hp⟩

/-- For a unit vector the cutoff has fibre rank at most `1 / δ`. -/
theorem CutRankLaw.spectral_normalized (f : Z.X.H) (δ : ℝ) (bf : BoundedField V f)
    (hc : C.Homogeneous (a.gram f)) (hd : 0 < δ) (hf : ‖f‖ = 1) :
    ∃ d, C.D.Proj (a.cut δ (a.gram f)) d ∧ (d : ℝ) ≤ 1 / δ := by
  simpa only [hf, one_pow] using S.spectral_bound trace f δ bf hc hd

end RigidProducts
