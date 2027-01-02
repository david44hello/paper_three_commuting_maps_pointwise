-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System} {A Y : Extension B}

/-- A global indicator is still an indicator on almost every probability fibre. -/
private theorem bounded_indicator_of_sec (V : View B A.X) (hV : V.ν = A.law)
    {s : Set A.X.Ω} (hs : MeasurableSet s) :
    BoundedField V (indicatorConstLp 2 hs (measure_ne_top A.X.μ s) (1 : ℂ)) := by
  let f := indicatorConstLp 2 hs (measure_ne_top A.X.μ s) (1 : ℂ)
  have hm : Measurable A.law := Measure.measurable_of_measurable_coe _ A.measurable
  have hμ : B.μ.bind A.law = A.X.μ := by
    ext u hu
    rw [Measure.bind_apply hu hm.aemeasurable]
    simpa using (A.disintegration u Set.univ hu MeasurableSet.univ).symm
  have hf : ∀ᵐ b ∂B.μ, f =ᵐ[V.ν b] s.indicator (fun _ => (1 : ℂ)) := by
    rw [hV]
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rw [hμ]
    exact indicatorConstLp_coeFn
  refine ⟨1, ?_⟩
  filter_upwards [V.represent f, hf] with b hb hfb
  have : IsProbabilityMeasure (V.ν b) := by rw [hV]; infer_instance
  have he : V.part b f = indicatorConstLp 2 hs (measure_ne_top (V.ν b) s) (1 : ℂ) :=
    Lp.ext ((hb.trans hfb).trans indicatorConstLp_coeFn.symm)
  rw [he, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
  exact Real.rpow_le_one (by positivity) measureReal_le_one (by positivity)

/-- Rectangle pullbacks are total whenever the two coordinates recover the sample a.e. -/
private theorem dense_of_rectangles {α β Ω : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (q : Ω → α × β) (hq : Measurable q)
    (hgen : ∃ r : α × β → Ω, Measurable r ∧ ∀ᵐ x ∂μ, r (q x) = x)
    (M : Submodule ℂ (Lp ℂ 2 μ))
    (hrect : ∀ (s : Set α) (t : Set β) (hs : MeasurableSet s) (ht : MeasurableSet t),
      indicatorConstLp 2 (hq (hs.prod ht)) (measure_ne_top μ _) (1 : ℂ) ∈ M) :
    Dense (M : Set (Lp ℂ 2 μ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro f hf
  have hfi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hbox (s : Set α) (t : Set β) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ x in q ⁻¹' (s ×ˢ t), f x ∂μ = 0 := by
    rw [← L2.inner_indicatorConstLp_one (hq (hs.prod ht)) (measure_ne_top μ _) f]
    exact Submodule.inner_right_of_mem_orthogonal (hrect s t hs ht) hf
  have htotal : ∫ x, f x ∂μ = 0 := by
    simpa using hbox Set.univ Set.univ .univ .univ
  have hall (u : Set (α × β)) (hu : MeasurableSet u) : ∫ x in q ⁻¹' u, f x ∂μ = 0 := by
    induction u, hu using MeasurableSpace.induction_on_inter generateFrom_prod.symm
        isPiSystem_prod with
    | empty => simp
    | basic u hu =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hu
      exact hbox s t hs ht
    | compl u hu ih =>
      rw [Set.preimage_compl, setIntegral_compl (hq hu) hfi, htotal, ih, sub_zero]
    | iUnion u hd hu ih =>
      rw [Set.preimage_iUnion, integral_iUnion (fun i => hq (hu i))
        (hd.mono fun _ _ h => h.preimage q) hfi.integrableOn]
      simp only [ih, tsum_zero]
  obtain ⟨r, hr, hrec⟩ := hgen
  apply Lp.ext
  refine EventuallyEq.trans (hfi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_)
    (Lp.coeFn_zero _ _ _).symm
  intro s hs _
  have he : s =ᵐ[μ] q ⁻¹' (r ⁻¹' s) := by
    filter_upwards [hrec] with x hx
    simp only [Set.mem_preimage, hx]
  rw [setIntegral_congr_set he]
  exact hall _ (hr hs)

/-- Only the conditional measures of the left view are needed for density. -/
theorem Pair.dense_tensors_of_sec (p : Pair A Y) (V : View B A.X) (hV : V.ν = A.law) :
    Dense (Submodule.span ℂ {v : p.total.X.H | ∃ f : A.X.H,
      BoundedField V f ∧ ∃ g : Y.X.H,
      ∀ᵐ x ∂p.total.X.μ, v x = f (p.left.π x) * g (p.right.π x)} : Set p.total.X.H) := by
  refine dense_of_rectangles (fun x => (p.left.π x, p.right.π x))
    (p.left.law.measurable.prodMk p.right.law.measurable) p.generates _ ?_
  intro s t hs ht
  let f := indicatorConstLp 2 hs (measure_ne_top A.X.μ s) (1 : ℂ)
  let g := indicatorConstLp 2 ht (measure_ne_top Y.X.μ t) (1 : ℂ)
  have hf : f =ᵐ[A.X.μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hg : g =ᵐ[Y.X.μ] t.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  refine Submodule.subset_span ⟨f, bounded_indicator_of_sec V hV hs, g, ?_⟩
  refine indicatorConstLp_coeFn.trans ?_
  filter_upwards [p.left.law.quasiMeasurePreserving.ae hf,
    p.right.law.quasiMeasurePreserving.ae hg] with x hx hy
  rw [hx, hy]
  exact Set.indicator_prod_one

/-- The density field of `PairAction` for an arbitrary pair. -/
theorem Pair.dense_tensors (p : Pair A Y) (C : Coordinate A) :
    Dense (Submodule.span ℂ {v : p.total.X.H | ∃ f : A.X.H,
      BoundedField C.D.sec f ∧ ∃ g : Y.X.H,
      ∀ᵐ x ∂p.total.X.μ, v x = f (p.left.π x) * g (p.right.π x)} : Set p.total.X.H) :=
  p.dense_tensors_of_sec C.D.sec C.D.sec_law

end RigidProducts
