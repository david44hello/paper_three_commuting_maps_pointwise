-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.WeakField
public import RigidProducts.Proofs.ApproxRank
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import RigidProducts.Proofs.GeneralRows

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped InnerProductSpace
namespace RigidProducts
namespace WeakField

variable {B : System} {X : Extension B} {s : Pair X X}

abbrev Operators (X : Extension B) := ∀ b, Space X b →L[ℂ] Space X b

def Acts (X : Extension B) (T : Operators X) : Prop :=
  ∀ u : X.X.H, Reads X (fun b => T b (X.view.part b u))

/-- A countable dense family computes every finite rank approximation number. -/
theorem Acts.number {T : Operators X} (h : Acts X T) (j : ℕ) :
    AEMeasurable (fun b => approximationNumber j (T b)) B.μ := by
  obtain ⟨v, hd⟩ := X.view.dense_parts (X := X) rfl
  let u (n : ℕ) (b : B.Ω) := X.view.part b (v n)
  have hm (a c : Fin j → ℕ) (n : ℕ) : AEMeasurable
      (fun b => ‖T b (u n b) - ∑ i, ⟪u (a i) b, u n b⟫_ℂ • u (c i) b‖ / ‖u n b‖) B.μ := by
    have hs : Reads X (fun b => ∑ i, ⟪u (a i) b, u n b⟫_ℂ • u (c i) b) :=
      Reads.sum (w := fun i b => ⟪u (a i) b, u n b⟫_ℂ • u (c i) b) Finset.univ fun i =>
        (part X (v (c i))).smul (part X (v n) (v (a i)))
    exact ((h (v n)).sub hs).norm.div (part X (v n)).norm
  refine (AEMeasurable.iInf fun a => AEMeasurable.iInf fun c =>
    AEMeasurable.iSup (hm a c)).congr ?_
  filter_upwards [hd] with b hb
  exact (number_dense _ _ _ hb).symm

theorem Acts.norm {T : Operators X} (h : Acts X T) :
    AEMeasurable (fun b => ‖T b‖) B.μ := by
  obtain ⟨v, hd⟩ := X.view.dense_parts (X := X) rfl
  refine (AEMeasurable.iSup fun i => (h (v i)).norm.div (part X (v i)).norm).congr ?_
  filter_upwards [hd] with b hb
  exact (norm_on_dense _ _ hb).symm

/-- The uniform continuity estimate passes measurability from bounded kernels to every kernel. -/
theorem aemeasurable_numbers
    (F : ∀ b, s.total.X.H → Space X b →L[ℂ] Space X b)
    (hF : ∀ k l, ∀ᵐ b ∂B.μ, ‖F b k - F b l‖ ≤ ‖s.total.view.part b (k-l)‖)
    (ha : ∀ k, BoundedField s.total.view k → Acts X (fun b => F b k))
    (j : ℕ) (k : s.total.X.H) :
    AEMeasurable (fun b => approximationNumber j (F b k)) B.μ := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp
    (GeneralRows.dense_bounded s.total.view (Y := s.total) rfl k)
  have hv : Tendsto (fun i => s.total.view.size (u i - k)) atTop (𝓝 (0 : B.H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [View.norm_size] using tendsto_iff_norm_sub_tendsto_zero.mp ht
  obtain ⟨n, -, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun i => (ha _ (hu (n i))).number j) ?_
  filter_upwards [hn, Lp.coeFn_zero ℂ 2 B.μ, ae_all_iff.mpr fun i => hF (u i) k,
    ae_all_iff.mpr fun i => s.total.view.part_size (u i-k)] with b hb hz hd hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [hz] at hb
  refine squeeze_zero (g := fun i => ‖s.total.view.size (u (n i) - k) b‖) (fun _ => norm_nonneg _) (fun i => ?_) ?_
  · exact (norm_approximationNumber_sub_le j _ _).trans ((hd (n i)).trans_eq (hs (n i)))
  · simpa only [Pi.zero_apply, norm_zero] using hb.norm

/-- The distance to a rank locus is dominated by the distance to zero. -/
theorem singular_sections
    (F : ∀ b, s.total.X.H → Space X b →L[ℂ] Space X b)
    (hF : ∀ k l, ∀ᵐ b ∂B.μ, ‖F b k - F b l‖ ≤ ‖s.total.view.part b (k-l)‖)
    (hz : ∀ᵐ b ∂B.μ, F b 0 = 0)
    (ha : ∀ k, BoundedField s.total.view k → Acts X (fun b => F b k)) :
    ∃ d : ℕ → s.total.X.H → B.H, ∀ j k, ∀ᵐ b ∂B.μ,
      d j k b = (approximationNumber j (F b k) : ℂ) := by
  let v (j : ℕ) (k : s.total.X.H) (b : B.Ω) : ℂ := approximationNumber j (F b k)
  have hv (j : ℕ) (k : s.total.X.H) : MemLp (v j k) 2 B.μ := by
    have hm := aemeasurable_numbers F hF ha j k
    refine (Lp.memLp (s.total.view.size k)).of_le
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hm).aestronglyMeasurable ?_
    filter_upwards [hF k 0, hz, s.total.view.part_size k] with b hb hzero hs
    rw [hzero, sub_zero, sub_zero] at hb
    change ‖(approximationNumber j (F b k) : ℂ)‖ ≤ _
    rw [Complex.norm_real, approximationNumber, Real.norm_of_nonneg Metric.infDist_nonneg]
    have hmem : (0 : Space X b →L[ℂ] Space X b) ∈
        {R : Space X b →L[ℂ] Space X b | R.toLinearMap.rank ≤ j} := by
      change (0 : Space X b →ₗ[ℂ] Space X b).rank ≤ (j : Cardinal)
      rw [LinearMap.rank_zero]
      exact bot_le
    exact (Metric.infDist_le_dist_of_mem hmem).trans ((dist_zero_right _).trans_le (hb.trans_eq hs))
  exact ⟨fun j k => (hv j k).toLp _, fun j k => (hv j k).coeFn_toLp⟩

end WeakField
end RigidProducts
