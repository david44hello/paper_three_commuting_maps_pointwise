-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

namespace Schmidt

/-!
For each bounded section with homogeneous Gram, `Law` supplies the static
data in `Data`. Write `P j = (S j).starProjection` on the product space.
The first section constructs the subspace functional calculus by summing
`φ (l j) • P j` strongly. The trace argument then uses Parseval twice,
first for the output directions of the flattening and then for its input
basis. Finally `Law.eigenResolution` uses the resulting equality in Bessel's
inequality to recover the given section.
-/

private theorem mark_bounded (δ : ℝ) : ∃ c : ℝ, ∀ t, |mark δ t| ≤ c := by
  refine ⟨1, fun t => ?_⟩
  unfold mark
  split <;> simp

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : ℕ → Submodule ℂ H} [∀ j, (S j).HasOrthogonalProjection]
    (hS : OrthogonalFamily ℂ (fun j => S j) fun j => (S j).subtypeₗᵢ)

include hS

/-- Bessel's inequality for finite sums of the global projections. -/
theorem bessel (v : H) (s : Finset ℕ) :
    ∑ j ∈ s, ‖(S j).starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hn : ‖∑ j ∈ s, (S j).starProjection v‖ ^ 2 =
      ∑ j ∈ s, ‖(S j).starProjection v‖ ^ 2 :=
    hS.norm_sum (fun j => (S j).orthogonalProjectionOnto v) s
  have hi : RCLike.re ⟪∑ j ∈ s, (S j).starProjection v, v⟫_ℂ =
      ∑ j ∈ s, ‖(S j).starProjection v‖ ^ 2 := by
    rw [sum_inner, map_sum]
    exact Finset.sum_congr rfl fun j _ => (S j).re_inner_starProjection_eq_normSq v
  have h := sq_nonneg ‖(∑ j ∈ s, (S j).starProjection v) - v‖
  rw [norm_sub_sq (𝕜 := ℂ), hn, hi] at h
  linarith

private theorem weighted_bound {w : ℕ → ℝ} {c : ℝ} (hw : ∀ j, |w j| ≤ c)
    (v : H) (s : Finset ℕ) :
    ∑ j ∈ s, ‖w j • (S j).starProjection v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bessel hS v s) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _)

/-- Reading a single component of the strongly convergent diagonal series. -/
theorem component {v u : H} {w : ℕ → ℝ}
    (hs : HasSum (fun j => w j • (S j).starProjection v) u) (i : ℕ) :
    (S i).starProjection u = w i • (S i).starProjection v := by
  refine (hs.mapL (S i).starProjection).unique
    ((hasSum_ite_eq i (w i • (S i).starProjection v)).congr_fun fun j => ?_)
  rw [ContinuousLinearMap.map_smul_of_tower]
  split
  · subst j
    rw [Submodule.starProjection_eq_self_iff.mpr ((S i).starProjection_apply_mem v)]
  · rename_i hji
    rw [((S i).starProjection_apply_eq_zero_iff).mpr
      ((hS.isOrtho hji) ((S j).starProjection_apply_mem v)), smul_zero]

omit hS in
theorem mem_support {v u : H} {w : ℕ → ℝ}
    (hs : HasSum (fun j => w j • (S j).starProjection v) u) :
    u ∈ (⨆ j, S j).topologicalClosure := by
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
    ((S j).smul_of_tower_mem _ ((S j).starProjection_apply_mem v))

variable [CompleteSpace H]

/-- Build the bounded diagonal operator by strong summation. -/
theorem multiplier {w : ℕ → ℝ} {c : ℝ} (hw : ∀ j, |w j| ≤ c) :
    ∃ T : H →L[ℂ] H, ∀ v, HasSum (fun j => w j • (S j).starProjection v) (T v) := by
  let F (v : H) (j : ℕ) := w j • (S j).starProjection v
  have hs (v : H) : Summable (F v) := by
    refine (hS.summable_iff_norm_sq_summable
      (fun j => w j • (S j).orthogonalProjectionOnto v)).mpr ?_
    exact summable_of_sum_le (fun _ => sq_nonneg _) (weighted_bound hS hw v)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' j, F v j
      map_add' := by
        intro v u
        rw [← (hs v).tsum_add (hs u)]
        exact tsum_congr fun j => by simp [F, smul_add]
      map_smul' := by
        intro z v
        change (∑' j, F (z • v) j) = z • ∑' j, F v j
        rw [← (hs v).tsum_const_smul z]
        exact tsum_congr fun j => by simp [F, smul_comm (w j) z] }
  have hbound (v : H) : ‖L v‖ ≤ c * ‖v‖ := by
    have hc := (abs_nonneg _).trans (hw 0)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    refine le_of_tendsto ((hs v).hasSum.norm.pow 2) (Eventually.of_forall fun s => ?_)
    exact (hS.norm_sum (fun j => w j • (S j).orthogonalProjectionOnto v) s).trans_le
      (weighted_bound hS hw v s)
  exact ⟨L.mkContinuous c hbound, fun v => (hs v).hasSum⟩

/-- The unweighted sum is the orthogonal projection onto the closed span. -/
theorem sum_projection (v : H) :
    HasSum (fun j => (S j).starProjection v)
      ((⨆ j, S j).topologicalClosure.starProjection v) := by
  obtain ⟨T, hT⟩ := multiplier hS (w := fun _ => 1) (c := 1) (by simp)
  have heq : (⨆ j, S j).topologicalClosure.starProjection v = T v := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (mem_support (hT v))
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i
    rw [← (S i).starProjection_apply_eq_zero_iff, map_sub, component hS (hT v) i,
      one_smul, sub_self]
  rw [heq]
  simpa only [one_smul] using hT v

/-- Parseval on the closed span, with an arbitrary ambient input. -/
theorem parseval (v : H) :
    HasSum (fun j => ‖(S j).starProjection v‖ ^ 2)
      (‖(⨆ j, S j).topologicalClosure.starProjection v‖ ^ 2) := by
  refine ((sum_projection hS v).norm.pow 2).congr fun s => ?_
  exact hS.norm_sum (fun j => (S j).orthogonalProjectionOnto v) s

/-- Equality in Bessel's inequality recovers the whole vector. -/
theorem recover {v : H} (ht : HasSum (fun j => ‖(S j).starProjection v‖ ^ 2) (‖v‖ ^ 2)) :
    (⨆ j, S j).topologicalClosure.starProjection v = v := by
  rw [Submodule.starProjection_eq_self_iff, Submodule.mem_iff_norm_starProjection]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((parseval hS v).unique ht)

/-- Extend the bounded functional calculus arbitrarily on unbounded functions.
At the positive support indicator this gives the closed-span projection. -/
theorem calculus (l : ℕ → ℝ) (hz : ∀ j, l j ≤ 0 → S j = ⊥) :
    ∃ M : (ℝ → ℝ) → H →L[ℂ] H,
      M (mark 0) = (⨆ j, S j).topologicalClosure.starProjection ∧
      ∀ φ : ℝ → ℝ, (∃ c : ℝ, ∀ t, |φ t| ≤ c) → ∀ v,
        HasSum (fun j => φ (l j) • (S j).starProjection v) (M φ v) := by
  have hex (φ : ℝ → ℝ) : ∃ T : H →L[ℂ] H, (∃ c : ℝ, ∀ t, |φ t| ≤ c) → ∀ v,
      HasSum (fun j => φ (l j) • (S j).starProjection v) (T v) := by
    by_cases hb : ∃ c : ℝ, ∀ t, |φ t| ≤ c
    · obtain ⟨c, hc⟩ := hb
      obtain ⟨T, hT⟩ := multiplier hS (w := fun j => φ (l j)) (fun j => hc (l j))
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  choose M hM using hex
  refine ⟨M, ?_, hM⟩
  apply ContinuousLinearMap.ext
  intro v
  refine (hM (mark 0) (mark_bounded 0) v).unique ((sum_projection hS v).congr_fun fun j => ?_)
  by_cases hp : 0 < l j
  · simp [mark, hp]
  · have hj : (S j).starProjection v = 0 := by
      have hm := (S j).starProjection_apply_mem v
      exact Submodule.mem_bot ℂ |>.mp (hz j (not_lt.mp hp) ▸ hm)
    simp [hj]

end Hilbert

variable {B : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}
    {a : Axis C V} {f : Z.X.H}

/-- The positive directions have pairwise orthogonal slots. The full frame
gives the sum of their weights, and each cut acts by its scalar indicator. -/
structure Data (a : Axis C V) (f : Z.X.H) where
  e : ∀ b, ℕ → Lp ℂ 2 (C.D.sec.ν b)
  eigen : ∀ᵐ b ∂B.μ, ∀ j, C.spectrum (a.gram f) j ≠ 0 →
    Module.End.HasEigenvector (C.ops.singular.realise.choose b (a.gram f)).toLinearMap
      (C.spectrum (a.gram f) j : ℂ) (e b j) ∧ ‖e b j‖ = 1
  pad : ∀ᵐ b ∂B.μ, ∀ j, C.spectrum (a.gram f) j = 0 → e b j = 0
  trace : HasSum (C.spectrum (a.gram f)) (‖f‖ ^ 2)
  S : ℕ → Submodule ℂ Z.X.H
  [projectable : ∀ j, (S j).HasOrthogonalProjection]
  orthogonal : OrthogonalFamily ℂ (fun j => S j) fun j => (S j).subtypeₗᵢ
  zero : ∀ j, C.spectrum (a.gram f) j = 0 → S j = ⊥
  test : ∀ u, BoundedField V u → ∀ j,
    ⟪(S j).starProjection u, u⟫_ℂ = ∫ b, entry C (a.gram u) b (e b j) ∂B.μ
  cut : ∀ δ > 0, ∀ j, ∀ v ∈ S j,
    a.act (a.cut δ (a.gram f)) v = mark δ (C.spectrum (a.gram f) j) • v

attribute [instance] Data.projectable

namespace Data

variable (D : Data a f)

/-- Diagonal entries of a homogeneous Gram field, including the zero padding. -/
theorem diagonal : ∀ᵐ b ∂B.μ, ∀ j,
    entry C (a.gram f) b (D.e b j) = (C.spectrum (a.gram f) j : ℂ) := by
  filter_upwards [D.eigen, D.pad] with b he hp
  intro j
  by_cases hz : C.spectrum (a.gram f) j = 0
  · simp [entry, hp j hz, hz]
  obtain ⟨hev, hu⟩ := he j hz
  have heq := hev.apply_eq_smul
  change C.ops.singular.realise.choose b (a.gram f) (D.e b j) =
    (C.spectrum (a.gram f) j : ℂ) • D.e b j at heq
  rw [entry, heq, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

/-- The global Schmidt weight follows by evaluating the rank-one test. -/
theorem weight (hf : BoundedField V f) (j : ℕ) :
    ‖(D.S j).starProjection f‖ ^ 2 = C.spectrum (a.gram f) j := by
  have h : ⟪(D.S j).starProjection f, f⟫_ℂ = (C.spectrum (a.gram f) j : ℂ) := by
    rw [D.test f hf j]
    exact (integral_congr_ae (D.diagonal.mono fun b hb => hb j)).trans (by simp)
  change ‖(D.S j).orthogonalProjectionOnto f‖ ^ 2 = _
  rw [← Submodule.re_inner_starProjection_eq_normSq, h]
  exact Complex.ofReal_re _

/-- The trace exhausts the norm, so the closed span contains the section. -/
theorem support (hf : BoundedField V f) :
    (⨆ j, D.S j).topologicalClosure.starProjection f = f :=
  recover D.orthogonal (D.trace.congr_fun (D.weight hf))

/-- The global projection series converges to the original section. -/
theorem expansion (hf : BoundedField V f) :
    HasSum (fun j => (D.S j).starProjection f) f := by
  simpa only [D.support hf] using sum_projection D.orthogonal f

end Data

/-- Static Hilbert–Schmidt inputs only for bounded sections with homogeneous Gram. -/
def Law (a : Axis C V) : Prop :=
  ∀ f, BoundedField V f → C.Homogeneous (a.gram f) → Nonempty (Data a f)

/-- The coordinates are the global projections themselves. The recovered
expansion of the section transports the scalar cut rule to the whole section. -/
theorem Law.eigenResolution (h : Law a) : EigenResolution a := by
  intro f hf hg
  obtain ⟨D⟩ := h f hf hg
  obtain ⟨M, hM, hsum⟩ := calculus D.orthogonal (C.spectrum (a.gram f))
    (fun j hj => D.zero j (le_antisymm hj (norm_nonneg _)))
  let E := LinearMap.pi (fun j => (D.S j).starProjection.toLinearMap)
  refine ⟨M, E, ?_, ?_, ?_, ?_, D.weight hf⟩
  · rw [hM, D.support hf]
  · intro δ hδ
    have hs := (D.expansion hf).mapL (a.act (a.cut δ (a.gram f)))
    refine (hsum (mark δ) (mark_bounded δ) f).unique (hs.congr_fun fun j => ?_)
    exact (D.cut δ hδ j _ ((D.S j).starProjection_apply_mem f)).symm
  · intro v
    rw [hM]
    exact parseval D.orthogonal v
  · intro φ hb _
    have hs := hsum φ hb f
    refine ⟨component D.orthogonal hs, ?_⟩
    rw [hM, Submodule.starProjection_eq_self_iff]
    exact mem_support hs

end Schmidt
end RigidProducts
