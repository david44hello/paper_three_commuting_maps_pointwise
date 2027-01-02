-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.GeneralSpectral
public import RigidProducts.Proofs.PairDensity

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace RigidProducts
open GeneralSpectral

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- Restricting just the second argument localizes the scalar product. -/
private theorem square_inner_restrict {S : Set B.Ω} (hS : MeasurableSet S)
    (f : X.X.H) {h w : X.X.H} (hw : Restricts D.sec S h w) :
    (∫ b in S, ⟪D.sec.part b f, D.sec.part b h⟫_ℂ ∂B.μ) = ⟪f, w⟫_ℂ := by
  rw [← integral_indicator hS, (view_inner_integral D.sec D.sec_law f w).2]
  apply integral_congr_ae
  filter_upwards [hw] with b hb
  by_cases hs : b ∈ S
  · rw [Set.indicator_of_mem hs, hb.1 hs]
  · rw [Set.indicator_of_notMem hs, hb.2 hs, inner_zero_right]

/-- The action commutes with restriction of its input. Thus its global adjoint
already gives the conditional adjoint pairing on any two fixed sections. -/
private theorem square_adj_pairing (M : SingularModel D) {k : s.total.X.H}
    (hk : BoundedField D.hs k) (f h : X.X.H) :
    ∀ᵐ b ∂B.μ, ⟪D.sec.part b ((D.op k).adjoint f), D.sec.part b h⟫_ℂ =
      ⟪D.sec.part b f, D.sec.part b (D.op k h)⟫_ℂ := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := fun b => ⟪D.sec.part b ((D.op k).adjoint f), D.sec.part b h⟫_ℂ)
    (g := fun b => ⟪D.sec.part b f, D.sec.part b (D.op k h)⟫_ℂ)
    (fun _ _ _ => (view_inner_integral D.sec D.sec_law _ _).1.integrableOn)
    (fun _ _ _ => (view_inner_integral D.sec D.sec_law _ _).1.integrableOn) ?_
  intro S hS _
  obtain ⟨w, hw⟩ := exists_view_restriction D.sec D.sec_law hS h
  have act := M.realise.choose_spec.2.2 k hk
  have hop : Restricts D.sec S (D.op k h) (D.op k w) := by
    filter_upwards [hw, act h, act w] with b hb hh hw'
    exact ⟨fun hs => by rw [hw', hh, hb.1 hs], fun hs => by rw [hw', hb.2 hs, map_zero]⟩
  rw [square_inner_restrict hS _ hw, square_inner_restrict hS _ hop,
    ContinuousLinearMap.adjoint_inner_left]

/-- For pure tensors the joint law splits the scalar product on each fibre. -/
private theorem square_pure_inner (D : Kernels s) {u v : s.total.X.H} {f h g w : X.X.H}
    (hu : ∀ᵐ z ∂s.total.X.μ, u z = f (s.left.π z) * g (s.right.π z))
    (hv : ∀ᵐ z ∂s.total.X.μ, v z = h (s.left.π z) * w (s.right.π z)) :
    ⟪u, v⟫_ℂ = ∫ b, ⟪D.sec.part b f, D.sec.part b h⟫_ℂ *
      (∫ y, ⟪g y, w y⟫_ℂ ∂X.law b) ∂B.μ := by
  have hx : ∀ᵐ b ∂B.μ, ⟪D.sec.part b f, D.sec.part b h⟫_ℂ =
      ∫ x, ⟪f x, h x⟫_ℂ ∂X.law b := by
    rw [← D.sec_law]
    filter_upwards [D.sec.represent f, D.sec.represent h] with b hf hh
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf, hh] with x h₁ h₂
    rw [h₁, h₂]
  have hm : StronglyMeasurable (fun t : X.X.Ω × X.X.Ω =>
      ⟪f t.1, h t.1⟫_ℂ * ⟪g t.2, w t.2⟫_ℂ) :=
    (((Lp.stronglyMeasurable f).inner (𝕜 := ℂ) (Lp.stronglyMeasurable h)).comp_measurable
      measurable_fst).mul
      (((Lp.stronglyMeasurable g).inner (𝕜 := ℂ) (Lp.stronglyMeasurable w)).comp_measurable
        measurable_snd)
  rw [(view_inner_integral D.hs D.hs_law u v).2]
  have hu' := s.total.ae_law hu
  have hv' := s.total.ae_law hv
  rw [← D.hs_law] at hu' hv'
  have hj := s.joint
  rw [← D.hs_law] at hj
  apply integral_congr_ae
  filter_upwards [hx, hj, D.hs.represent u, D.hs.represent v, hu', hv']
    with b hb hj' h₁ h₂ h₃ h₄
  rw [L2.inner_def, hb, ← integral_prod_mul, ← hj',
    integral_map_of_stronglyMeasurable (s.left.law.measurable.prodMk s.right.law.measurable) hm]
  apply integral_congr_ae
  filter_upwards [h₁, h₂, h₃, h₄] with z h₁' h₂' h₃' h₄'
  simp only [h₁', h₂', h₃', h₄', RCLike.inner_apply', map_mul]
  ring

section

variable (M : SingularModel D) (A : s.total.X.H →L[ℂ] s.total.X.H)
    (k : s.total.X.H) (hk : BoundedField D.hs k)
    (ha : ∀ f : X.X.H, BoundedField D.sec f → ∀ (g : X.X.H) (v : s.total.X.H),
      (∀ᵐ z ∂s.total.X.μ, v z = f (s.left.π z) * g (s.right.π z)) →
      ∀ᵐ z ∂s.total.X.μ, A v z = D.op k f (s.left.π z) * g (s.right.π z))

include M hk ha

/-- Test the proposed adjoint on a single tensor against a dense span. -/
private theorem square_adj_on_tensor {f g : X.X.H} {u u' : s.total.X.H}
    (hu : ∀ᵐ z ∂s.total.X.μ, u z = f (s.left.π z) * g (s.right.π z))
    (hu' : ∀ᵐ z ∂s.total.X.μ, u' z = (D.op k).adjoint f (s.left.π z) * g (s.right.π z)) :
    u' = A.adjoint u := by
  suffices he : innerSL ℂ u' = innerSL ℂ (A.adjoint u) from
    ext_inner_right ℂ (fun v => DFunLike.congr_fun he v)
  apply ContinuousLinearMap.ext_on (s.dense_tensors_of_sec D.sec D.sec_law)
  rintro v ⟨h, hh, w, hv⟩
  rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    square_pure_inner D hu' hv, square_pure_inner D hu (ha h hh w v hv)]
  apply integral_congr_ae
  filter_upwards [square_adj_pairing M hk f h] with b hb
  rw [hb]

/-- An action of the adjoint kernel on the relative square is the Hilbert
space adjoint of the original action. Only the original kernel needs a bound. -/
theorem square_act_adj_eq (hadj : D.op (D.adj k) = (D.op k).adjoint)
    (A' : s.total.X.H →L[ℂ] s.total.X.H)
    (ha' : ∀ f : X.X.H, BoundedField D.sec f → ∀ (g : X.X.H) (v : s.total.X.H),
      (∀ᵐ z ∂s.total.X.μ, v z = f (s.left.π z) * g (s.right.π z)) →
      ∀ᵐ z ∂s.total.X.μ, A' v z = D.op (D.adj k) f (s.left.π z) * g (s.right.π z)) :
    A' = A.adjoint := by
  apply ContinuousLinearMap.ext_on (s.dense_tensors_of_sec D.sec D.sec_law)
  rintro u ⟨f, hf, g, hu⟩
  rw [hadj] at ha'
  exact square_adj_on_tensor M A k hk ha hu (ha' f hf g u hu)

/-- Truncate the right factor to make both tensors square integrable.
Continuity and an almost everywhere convergent subsequence remove the cutoff. -/
theorem square_act_adj :
    ∀ h : X.X.H, BoundedField D.sec h → ∀ (g : X.X.H) (v : s.total.X.H),
      (∀ᵐ z ∂s.total.X.μ, v z = h (s.left.π z) * g (s.right.π z)) →
      ∀ᵐ z ∂s.total.X.μ, A.adjoint v z = (D.op k).adjoint h (s.left.π z) * g (s.right.π z) := by
  intro h _ g v hv
  let S (n : ℕ) : Set X.X.Ω := {y | ‖g y‖ ≤ (n : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le (Lp.stronglyMeasurable g).measurable.norm measurable_const
  let G (n : ℕ) : X.X.H := ((Lp.memLp g).indicator (hS n).nullMeasurableSet).toLp _
  have hG (n : ℕ) : ∀ᵐ z ∂s.total.X.μ, G n (s.right.π z) = (S n).indicator g (s.right.π z) :=
    s.right.law.quasiMeasurePreserving.ae
      ((Lp.memLp g).indicator (hS n).nullMeasurableSet).coeFn_toLp
  have hlim (z : s.total.X.Ω) : ∀ᶠ n in atTop, s.right.π z ∈ S n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖g (s.right.π z)‖)
  let T (n : ℕ) := s.right.π ⁻¹' S n
  have hT (n : ℕ) := s.right.law.measurable (hS n)
  let V (n : ℕ) : s.total.X.H := ((Lp.memLp v).indicator (hT n).nullMeasurableSet).toLp _
  have hV (n : ℕ) : V n =ᵐ[s.total.X.μ] (T n).indicator v :=
    ((Lp.memLp v).indicator (hT n).nullMeasurableSet).coeFn_toLp
  have hact (n : ℕ) : ∀ᵐ z ∂s.total.X.μ,
      A.adjoint (V n) z = (D.op k).adjoint h (s.left.π z) * G n (s.right.π z) := by
    have hin : ∀ᵐ z ∂s.total.X.μ, V n z = h (s.left.π z) * G n (s.right.π z) := by
      filter_upwards [hV n, hG n, hv] with z hz hg he
      by_cases hs : s.right.π z ∈ S n
      · rw [hz, hg, Set.indicator_of_mem (show z ∈ T n from hs), Set.indicator_of_mem hs, he]
      · rw [hz, hg, Set.indicator_of_notMem (show z ∉ T n from hs), Set.indicator_of_notMem hs,
          mul_zero]
    let f := (D.op k).adjoint h
    have hout : MemLp (fun z => f (s.left.π z) * G n (s.right.π z)) 2 s.total.X.μ := by
      refine ((Lp.memLp f).comp_measurePreserving s.left.law).of_le_mul (c := (n : ℝ))
        (((Lp.stronglyMeasurable f).comp_measurable s.left.law.measurable).mul
          ((Lp.stronglyMeasurable (G n)).comp_measurable s.right.law.measurable)).aestronglyMeasurable ?_
      filter_upwards [hG n] with z hz
      rw [norm_mul, hz, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hs : s.right.π z ∈ S n
      · rw [Set.indicator_of_mem hs]
        exact hs
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact Nat.cast_nonneg _
    rw [← square_adj_on_tensor M A k hk ha hin hout.coeFn_toLp]
    exact hout.coeFn_toLp
  have ht : Tendsto V atTop (𝓝 v) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hm (n : ℕ) := Lp.aestronglyMeasurable (V n)
    refine tendsto_Lp_finite_of_tendsto_ae (by norm_num) ENNReal.ofNat_ne_top hm (Lp.memLp v)
      ((unifIntegrable_const (by norm_num) ENNReal.ofNat_ne_top (Lp.memLp v)).ae_mono hm ?_) ?_
    · intro n
      filter_upwards [hV n] with z hz
      rw [hz]
      exact eNorm_le_iff_norm_le.mpr (norm_indicator_le_norm_self _ _)
    · filter_upwards [ae_all_iff.mpr hV] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim z] with n hn
      rw [hz n, Set.indicator_of_mem (show z ∈ T n from hn)]
  have ht' := (A.adjoint.continuous.tendsto v).comp ht
  obtain ⟨m, hm, he⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  filter_upwards [he, ae_all_iff.mpr hact, ae_all_iff.mpr hG] with z hz ha' hg
  apply tendsto_nhds_unique_of_eventuallyEq hz tendsto_const_nhds
  filter_upwards [hm.tendsto_atTop.eventually (hlim z)] with j hj
  rw [Function.comp_apply, ha' (m j), hg (m j), Set.indicator_of_mem hj]

end

end RigidProducts
