-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open MeasureTheory

namespace RigidProducts

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The zero-based approximation number is the operator norm distance to maps
of rank at most `j`. This set always contains the zero map. -/
noncomputable def approximationNumber (j : ℕ) (T : E →L[𝕜] F) : ℝ :=
  Metric.infDist T {R : E →L[𝕜] F | R.toLinearMap.rank ≤ j}

/-- Both operators are compared to the same set of lower-rank maps. -/
theorem norm_approximationNumber_sub_le (j : ℕ) (T U : E →L[𝕜] F) :
    ‖approximationNumber j T - approximationNumber j U‖ ≤ ‖T - U‖ := by
  have h : LipschitzWith 1 (approximationNumber (𝕜 := 𝕜) (E := E) (F := F) j) :=
    Metric.lipschitz_infDist_pt _
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h.dist_le_mul T U

end

variable {B : System} {X : Extension B} {s : Pair X X}

/-- The fibrewise singular-value estimate, with a null set allowed to depend
on the index and both kernels. -/
structure SingularBound (D : Kernels s) : Prop where
  bound : ∀ j k l, ∀ᵐ b ∂B.μ,
    ‖D.singular j k b - D.singular j l b‖ ≤ ‖D.hs.part b (k - l)‖

variable {D : Kernels s}

/-- Taking the base L² norm preserves the fibrewise bound. -/
theorem SingularBound.sv_lipschitz (H : SingularBound D) (j : ℕ) :
    LipschitzWith 1 (D.singular j) := by
  apply LipschitzWith.mk_one
  intro k l
  rw [dist_eq_norm, dist_eq_norm, ← D.hs.norm_size (k - l)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (D.singular j k) (D.singular j l),
    H.bound j k l, D.hs.part_size (k - l)] with b hsub hbound hsize
  rw [hsub, Pi.sub_apply, ← hsize]
  exact hbound

theorem SingularBound.sv_cont (H : SingularBound D) :
    ∀ j, Continuous (D.singular j) :=
  fun j => (H.sv_lipschitz j).continuous

/-- The perturbation estimate follows from the distance to the same rank locus. -/
theorem SingularModel.bound (H : SingularModel D) : SingularBound D := by
  obtain ⟨F, he, hs, _⟩ := H.realise
  constructor
  intro j k l
  filter_upwards [hs j k, hs j l, he k l] with b hk hl hb
  rw [hk, hl, ← Complex.ofReal_sub, Complex.norm_real]
  exact (norm_approximationNumber_sub_le j (F b k) (F b l)).trans hb

end RigidProducts
