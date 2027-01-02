-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralFlatten
public import RigidProducts.Proofs.Complement

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RigidProducts

namespace GeneralSpectral

/-- Vanishing on pulled-back rectangles extends to the product σ-algebra.
The recovery map then gives vanishing on every measurable set upstairs. -/
private theorem eq_zero_of_rectangle_integrals {α β Ω : Type}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (q : Ω → α × β) (hq : Measurable q)
    (gen : ∃ r : α × β → Ω, Measurable r ∧ ∀ᵐ x ∂μ, r (q x) = x)
    (f : Lp ℂ 2 μ)
    (hbox : ∀ (s : Set α) (t : Set β), MeasurableSet s → MeasurableSet t →
      ∫ x in q ⁻¹' (s ×ˢ t), f x ∂μ = 0) : f = 0 := by
  have hfi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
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
  obtain ⟨r, hr, hrec⟩ := gen
  apply Lp.ext
  refine EventuallyEq.trans (hfi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_)
    (Lp.coeFn_zero _ _ _).symm
  intro s hs _
  have he : s =ᵐ[μ] q ⁻¹' (r ⁻¹' s) := by
    filter_upwards [hrec] with x hx
    simp only [Set.mem_preimage, hx]
  rw [setIntegral_congr_set he]
  exact hall _ (hr hs)

private theorem pull_indicator {Y T : System} (p : Factor Y T)
    {s : Set T.Ω} (hs : MeasurableSet s) :
    ∀ᵐ z ∂Y.μ, p.pull (indicatorConstLp 2 hs (measure_ne_top T.μ s) (1 : ℂ)) z =
      s.indicator (fun _ => (1 : ℂ)) (p.π z) := by
  let h := indicatorConstLp 2 hs (measure_ne_top T.μ s) (1 : ℂ)
  have he : h =ᵐ[T.μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  exact (Lp.coeFn_compMeasurePreserving h p.law).trans (p.law.quasiMeasurePreserving.ae_eq_comp he)

variable {B : System} {X Z : Extension B} {C : Coordinate X}
  {V : View B Z.X} {a : Axis C V}

/-- For a generating pair of conditionally independent factors, testing the
flattening against the two coordinate indicators detects every bounded field. -/
theorem flatten_detect {W : System} (p : Factor Z.X X.X) (q : Factor Z.X W)
    (gen : ∃ r : X.X.Ω × W.Ω → Z.X.Ω, Measurable r ∧
      ∀ᵐ z ∂Z.X.μ, r (p.π z, q.π z) = z)
    (hν : V.ν = Z.law) (hi : ∀ᵐ b ∂B.μ, IndepFun p.π q.π (Z.law b))
    (f : Z.X.H) (hf : BoundedField V f) (hz : Flattening.operator p q f = 0) : f = 0 := by
  obtain ⟨c, hb⟩ := Flattening.exists_integralBound_of_indepFun p q hν hi hf
  have hm := p.law.measurable.prodMk q.law.measurable
  refine eq_zero_of_rectangle_integrals (fun z => (p.π z, q.π z)) hm gen f ?_
  intro s t hs ht
  let h := indicatorConstLp 2 hs (measure_ne_top X.X.μ s) (1 : ℂ)
  let u := indicatorConstLp 2 ht (measure_ne_top W.μ t) (1 : ℂ)
  rw [← integral_indicator (hm (hs.prod ht))]
  refine Eq.trans ?_ ((hb.inner_operator h u).symm.trans (by simp [hz]))
  apply integral_congr_ae
  filter_upwards [pull_indicator p hs, pull_indicator q ht] with z hp hq
  by_cases h₁ : p.π z ∈ s <;> by_cases h₂ : q.π z ∈ t <;>
    simp [h, u, hp, hq, Set.mem_prod, h₁, h₂]

end GeneralSpectral

/-- Reinsert the selected coordinate into the complementary tuple and apply
the product recovery map. This also works when the tuple is empty. -/
theorem Product.complement_generates {B : System} {ι : Type} [Fintype ι]
    {X : ι → Extension B} (p : Product X) (i : ι) :
    ∃ r : (X i).X.Ω × (p.complementWithBase i).Ω → p.total.X.Ω, Measurable r ∧
      ∀ᵐ z ∂p.total.X.μ, r ((p.coord i).π z, (p.complementWithBaseFactor i).π z) = z := by
  classical
  obtain ⟨r, hr, hrec⟩ := p.generates
  let : Unique {j // j = i} := ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.property⟩
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun j => (X j).X.Ω) (fun j => j = i)).trans
    ((MeasurableEquiv.piUnique (fun j : {j // j = i} => (X j.val).X.Ω)).prodCongr
      (MeasurableEquiv.refl _))
  refine ⟨fun y => r (e.symm (y.1, y.2.2)), hr.comp (e.symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))), ?_⟩
  filter_upwards [hrec] with z hz
  change r (e.symm (e (fun j => (p.coord j).π z))) = z
  rwa [e.symm_apply_apply]

end RigidProducts
