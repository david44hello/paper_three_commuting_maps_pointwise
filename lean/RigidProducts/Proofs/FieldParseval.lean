-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.HSAnalytic

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace RigidProducts

section Rows

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Tonelli for the squared norms of a countable family of L² functions. -/
private theorem l2_hasSum_sq [Countable ι] (u : ι → Lp ℂ 2 μ) (r : Ω → ℝ)
    (hr : Integrable (fun x => r x ^ 2) μ)
    (hs : ∀ᵐ x ∂μ, HasSum (fun i => ‖u i x‖ ^ 2) (r x ^ 2)) :
    HasSum (fun i => ‖u i‖ ^ 2) (∫ x, r x ^ 2 ∂μ) := by
  let f (i : ι) (x : Ω) := ENNReal.ofReal (‖u i x‖ ^ 2)
  have hm (i) : Measurable (f i) :=
    ((Lp.stronglyMeasurable (u i)).measurable.norm.pow_const _).ennreal_ofReal
  have hint (i) : (∫⁻ x, f i x ∂μ) = ENNReal.ofReal (‖u i‖ ^ 2) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (u i) (u i)
    have h := integral_re hi
    rw [← L2.inner_def, inner_self_eq_norm_sq] at h
    have hi' := hi.re
    simp only [inner_self_eq_norm_sq] at h hi'
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _), h]
  have htotal : ∑' i, ENNReal.ofReal (‖u i‖ ^ 2) = ENNReal.ofReal (∫ x, r x ^ 2 ∂μ) := by
    simp_rw [← hint]
    rw [← lintegral_tsum (fun i => (hm i).aemeasurable),
      ofReal_integral_eq_lintegral_ofReal hr (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hs] with x hx
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hx.summable).symm.trans
      (congrArg ENNReal.ofReal hx.tsum_eq)
  have h := ENNReal.hasSum_toReal (htotal.trans_ne ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), htotal,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Parseval on each row followed by Tonelli gives the Hilbert–Schmidt
norm formula in every countable orthonormal basis of the fibre. -/
theorem OperatorLaws.basisNorm_of_rows (A : OperatorLaws D)
    (h : ∀ k, BoundedField D.hs k → ∀ᵐ b ∂B.μ,
      FibreRows (A.singular.realise.choose b k) (‖D.hs.part b k‖ ^ 2)) :
    BasisNorm A := by
  intro k hk
  filter_upwards [h k hk] with b hb
  obtain ⟨R, hR, ht, hrow⟩ := hb
  intro ι _ e
  rw [← ht]
  refine l2_hasSum_sq (fun i => A.singular.realise.choose b k (e i))
    (fun x => ‖R x‖) hR ?_
  filter_upwards [ae_all_iff.mpr fun i => hrow (e i)] with x hx
  refine (e.hasSum_norm_inner_sq (R x)).congr_fun fun i => ?_
  rw [hx i, norm_inner_symm]

end Rows

section Matrix

open GeneralSpectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sum formula for Hilbert bases extends to a frame padded by zero vectors
whenever the summand vanishes at zero. -/
private theorem hasSum_frame (E : Slot → H)
    (ho : Orthonormal ℂ (fun i : {i // E i ≠ 0} => E i))
    (hd : Dense (Submodule.span ℂ (Set.range E) : Set H))
    (g : H → ℝ) (hg : g 0 = 0) {t : ℝ}
    (h : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℂ H), HasSum (fun i => g (e i)) t) :
    HasSum (fun i => g (E i)) t := by
  let v := fun i : {i // E i ≠ 0} => E i
  have hle : Submodule.span ℂ (Set.range E) ≤ Submodule.span ℂ (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : E i = 0
    · rw [hi]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure :=
    fun x _ => Submodule.topologicalClosure_mono hle (hd x)
  have hs : Function.support (fun i => g (E i)) ⊆ {i | E i ≠ 0} := by
    intro i hi hz
    exact hi ((congrArg g hz).trans hg)
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  have hb := h _ (HilbertBasis.mk ho hsp)
  rw [HilbertBasis.coe_mk] at hb
  exact hb

/-- The squared matrix entries in two independently padded frames sum to
the squared Hilbert–Schmidt norm, in any enumeration of the pairs. -/
theorem matrix_parseval (T : H →L[ℂ] H) (t : ℝ) (E F : Slot → H)
    (σ : ℕ ≃ Slot × Slot)
    (hE : Orthonormal ℂ (fun i : {i // E i ≠ 0} => E i))
    (dE : Dense (Submodule.span ℂ (Set.range E) : Set H))
    (hF : Orthonormal ℂ (fun i : {i // F i ≠ 0} => F i))
    (dF : Dense (Submodule.span ℂ (Set.range F) : Set H))
    (h : ∀ (ι : Type) [Countable ι] (e : HilbertBasis ι ℂ H),
      HasSum (fun i => ‖T (e i)‖ ^ 2) t) :
    HasSum (fun j => ‖⟪E (σ j).1, T (F (σ j).2)⟫_ℂ‖ ^ 2) t := by
  have hcols := hasSum_frame F hF dF (fun v => ‖T v‖ ^ 2) (by simp) h
  let m (p : Slot × Slot) := ‖⟪E p.2, T (F p.1)⟫_ℂ‖ ^ 2
  have hcol (i : Slot) : HasSum (fun j => m (i, j)) (‖T (F i)‖ ^ 2) :=
    hasSum_frame E hE dE (fun v => ‖⟪v, T (F i)⟫_ℂ‖ ^ 2) (by simp)
      (fun _ _ e => e.hasSum_norm_inner_sq (T (F i)))
  have hs : Summable m := by
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => (hcol i).summable, ?_⟩
    exact (hcols.congr_fun fun i => (hcol i).tsum_eq).summable
  have ht : HasSum m t := by
    rw [← (hs.hasSum.prod_fiberwise hcol).unique hcols]
    exact hs.hasSum
  exact (σ.trans (Equiv.prodComm Slot Slot)).hasSum_iff.mpr ht

end Matrix

end RigidProducts
