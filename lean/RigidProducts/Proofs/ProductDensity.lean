-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

open Filter MeasureTheory

namespace RigidProducts

variable {B : System}

/-- A coordinate indicator has conditional L² norm at most one. -/
private theorem boundedField_indicator {A : Extension B} (V : View B A.X)
    (hV : V.ν = A.law) {s : Set A.X.Ω} (hs : MeasurableSet s) :
    BoundedField V (indicatorConstLp 2 hs (measure_ne_top A.X.μ s) (1 : ℂ)) := by
  let u := indicatorConstLp 2 hs (measure_ne_top A.X.μ s) (1 : ℂ)
  have hu : ∀ᵐ b ∂B.μ, u =ᵐ[V.ν b] s.indicator (fun _ => (1 : ℂ)) := by
    rw [hV]
    have hm : Measurable A.law := Measure.measurable_of_measurable_coe _ A.measurable
    have hbind : B.μ.bind A.law = A.X.μ := by
      ext t ht
      rw [Measure.bind_apply ht hm.aemeasurable]
      simpa using (A.disintegration t Set.univ ht MeasurableSet.univ).symm
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rw [hbind]
    exact indicatorConstLp_coeFn
  refine ⟨1, ?_⟩
  filter_upwards [V.represent u, hu] with b hb he
  let : IsProbabilityMeasure (V.ν b) := by rw [hV]; infer_instance
  have hle : ∀ᵐ x ∂V.ν b, ‖V.part b u x‖ ≤ 1 := by
    filter_upwards [hb.trans he] with x hx
    rw [hx]
    exact (norm_indicator_le_norm_self (fun _ => (1 : ℂ)) x).trans norm_one.le
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hle

variable {ι : Type} [Fintype ι]

/-- Test an integrable function on boxes in the coordinate space. The recovery
map lets us pull the resulting uniqueness statement back to the original space. -/
private theorem ae_zero_of_box_integrals {α : Type} [MeasurableSpace α] {μ : Measure α}
    {Y : ι → Type} [∀ i, MeasurableSpace (Y i)] (q : α → ∀ i, Y i) (hq : Measurable q)
    (hgen : ∃ r : (∀ i, Y i) → α, Measurable r ∧ ∀ᵐ x ∂μ, r (q x) = x)
    {f : α → ℂ} (hf : Integrable f μ)
    (hbox : ∀ s : ∀ i, Set (Y i), (∀ i, MeasurableSet (s i)) →
      ∫ x in q ⁻¹' (Set.pi Set.univ s), f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  have htotal : ∫ x, f x ∂μ = 0 := by
    simpa using hbox (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have hall : ∀ t, MeasurableSet t → ∫ x in q ⁻¹' t, f x ∂μ = 0 := by
    intro t ht
    induction t, ht using MeasurableSpace.induction_on_inter
        (generateFrom_pi (α := Y)).symm isPiSystem_pi with
    | empty => simp
    | basic t ht =>
      obtain ⟨s, hs, rfl⟩ := ht
      exact hbox s (fun i => hs i (Set.mem_univ i))
    | compl t ht ih =>
      rw [Set.preimage_compl, setIntegral_compl (hq ht) hf, ih, htotal, sub_zero]
    | iUnion t hd ht ih =>
      rw [Set.preimage_iUnion, integral_iUnion (fun i => hq (ht i))
        (fun _ _ hij => (hd hij).preimage q) hf.integrableOn]
      simp [ih]
  obtain ⟨r, hr, hrecover⟩ := hgen
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro t ht _
  have he : q ⁻¹' (r ⁻¹' t) =ᵐ[μ] t := by
    filter_upwards [hrecover] with x hx
    simp only [Set.mem_preimage, hx]
  rw [← setIntegral_congr_set he]
  exact hall _ (hr ht)

variable {X : ι → Extension B}

/-- Elementary tensors of sections with bounded fibre norms span a dense
subspace of the finite product. Only the coordinate views and their laws enter. -/
theorem Product.dense_bounded_tensors (p : Product X) (V : ∀ i, View B (X i).X)
    (hV : ∀ i, (V i).ν = (X i).law) :
    Dense (Submodule.span ℂ {v : p.total.X.H | ∃ f : ∀ i, (X i).X.H,
      (∀ i, BoundedField (V i) (f i)) ∧
      ∀ᵐ x ∂p.total.X.μ, v x = ∏ i, f i ((p.coord i).π x)} : Set p.total.X.H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro g hg
  let q (x : p.total.X.Ω) (i : ι) := (p.coord i).π x
  have hq : Measurable q := Measurable.of_eval (fun i => (p.coord i).law.measurable)
  have hgint : Integrable g p.total.X.μ := (Lp.memLp g).integrable (by norm_num)
  refine Lp.ext ((ae_zero_of_box_integrals q hq p.generates hgint ?_).trans
    (Lp.coeFn_zero ℂ 2 p.total.X.μ).symm)
  intro s hs
  have hm := hq (MeasurableSet.univ_pi hs)
  rw [← L2.inner_indicatorConstLp_one hm (measure_ne_top _ _) g]
  apply hg
  apply Submodule.subset_span
  let f (i : ι) := indicatorConstLp 2 (hs i) (measure_ne_top (X i).X.μ _) (1 : ℂ)
  refine ⟨f, fun i => boundedField_indicator (A := X i) (V i) (hV i) (hs i), ?_⟩
  have hcoord (i : ι) : ∀ᵐ x ∂p.total.X.μ,
      f i (q x i) = (s i).indicator (fun _ => (1 : ℂ)) (q x i) :=
    (p.coord i).law.quasiMeasurePreserving.ae
      (indicatorConstLp_coeFn (hs := hs i) (hμs := measure_ne_top (X i).X.μ _) (p := 2))
  filter_upwards [indicatorConstLp_coeFn (hs := hm) (hμs := measure_ne_top p.total.X.μ _)
    (p := 2) (c := (1 : ℂ)), ae_all_iff.mpr hcoord] with x hx h
  rw [hx]
  change (q ⁻¹' Set.pi Set.univ s).indicator (fun _ => (1 : ℂ)) x = ∏ i, f i (q x i)
  simp_rw [h]
  classical
  simp [Set.indicator, Finset.prod_boole]

end RigidProducts
