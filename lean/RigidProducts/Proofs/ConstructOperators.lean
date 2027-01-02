-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.HSAnalytic
public import RigidProducts.Proofs.BaseModule
public import RigidProducts.Proofs.KernelTransport

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace

namespace RigidProducts

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

namespace GeneralRows

private theorem part_sq_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The squared norm of a section on a base set is the integral of its
pointwise squared norm over the preimage. -/
private theorem setIntegral_part_sq (Y : Extension B) (V : View B Y.X)
    (hV : V.ν = Y.law) (f : Y.X.H) {U : Set B.Ω} (hU : MeasurableSet U) :
    IntegrableOn (fun b => ‖V.part b f‖ ^ 2) U B.μ ∧
    (∫ b in U, ‖V.part b f‖ ^ 2 ∂B.μ) = ∫ y in Y.base.π ⁻¹' U, ‖f y‖ ^ 2 ∂Y.X.μ := by
  let κ : Kernel B.Ω Y.X.Ω := ⟨Y.law, Y.measurable_law⟩
  let ρ := Kernel.const Unit (B.μ.restrict U)
  have hdis : (κ ∘ₖ ρ) () = Y.X.μ.restrict (Y.base.π ⁻¹' U) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    ext A hA
    rw [Measure.bind_apply hA κ.aemeasurable, Measure.restrict_apply hA]
    exact (Y.disintegration A U hA hU).symm
  have hi : Integrable (fun y => ‖f y‖ ^ 2) ((κ ∘ₖ ρ) ()) := by
    rw [hdis]
    exact (Lp.memLp f).norm.integrable_sq.integrableOn
  have he : (fun b => ‖V.part b f‖ ^ 2) =ᵐ[B.μ.restrict U]
      fun b => ∫ y, ‖f y‖ ^ 2 ∂κ b := by
    apply ae_restrict_of_ae
    filter_upwards [V.represent f] with b hb
    have hν : κ b = V.ν b := (congrFun hV b).symm
    rw [part_sq_integral, hν]
    exact integral_congr_ae (hb.fun_comp (fun z => ‖z‖ ^ 2))
  refine ⟨hi.integral_comp.congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← hdis]
  exact (Kernel.integral_comp hi).symm

/-- Disintegrating along the left coordinate and then the base gives
the same conditional squared norm as disintegrating over the base directly. -/
private theorem row_size_sq (D : Kernels s) (k : s.total.X.H) :
    ∀ᵐ b ∂B.μ, ‖D.sec.part b (D.rows.size k)‖ ^ 2 = ‖D.hs.part b k‖ ^ 2 := by
  have hsec {U : Set B.Ω} (hU : MeasurableSet U) :=
    setIntegral_part_sq X D.sec D.sec_law (D.rows.size k) hU
  have hhs {U : Set B.Ω} (hU : MeasurableSet U) :=
    setIntegral_part_sq s.total D.hs D.hs_law k hU
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := fun b => ‖D.sec.part b (D.rows.size k)‖ ^ 2)
    (g := fun b => ‖D.hs.part b k‖ ^ 2)
    (fun _ hU _ => (hsec hU).1) (fun _ hU _ => (hhs hU).1) ?_
  intro U hU _
  have hr := setIntegral_part_sq (D.rowExtension D.row_prob D.row_meas) D.rows rfl k
    (X.base.law.measurable hU)
  have hset : s.left.π ⁻¹' (X.base.π ⁻¹' U) =ᵐ[s.total.X.μ] s.total.base.π ⁻¹' U := by
    filter_upwards [s.left_base] with y hy
    change X.base.π (s.left.π y) = s.total.base.π y at hy
    simp only [Set.mem_preimage, hy]
  rw [(hsec hU).2, (hhs hU).2, ← setIntegral_congr_set hset]
  refine Eq.trans (integral_congr_ae ?_) hr.2
  filter_upwards [ae_restrict_of_ae (D.rows.part_size k)] with x hx
  exact congrArg (fun t : ℝ => t ^ 2) hx.symm

/-- Transport a predicate on the fibre of each point to almost every base fibre. -/
private theorem ae_on_fibres (D : Kernels s) (P : B.Ω → X.X.Ω → Prop)
    (hP : ∀ᵐ x ∂X.X.μ, P (X.base.π x) x) :
    ∀ᵐ b ∂B.μ, ∀ᵐ x ∂D.sec.ν b, P b x := by
  rw [D.sec_law]
  filter_upwards [X.ae_law hP, X.ae_base_fibre] with b hp hb
  filter_upwards [hp, hb] with x hx he
  rwa [← he]

/-- For each input, take a subsequence on which the outputs converge pointwise.
The row pairings converge along the same subsequence by continuity. -/
private theorem pairing_of_dense {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (R : Ω → Lp ℂ 2 μ)
    {F : ℕ → Lp ℂ 2 μ} (hd : DenseRange F)
    (hp : ∀ n, ∀ᵐ x ∂μ, T (F n) x = ⟪R x, F n⟫_ℂ) :
    ∀ v : Lp ℂ 2 μ, ∀ᵐ x ∂μ, T v x = ⟪R x, v⟫_ℂ := by
  intro v
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd v)
  have he (j : ℕ) : ∀ᵐ x ∂μ, T (u j) x = ⟪R x, u j⟫_ℂ := by
    obtain ⟨i, hi⟩ := hu j
    rw [← hi]
    exact hp i
  have hT : Tendsto (fun j => T (u j)) atTop (𝓝 (T v)) := (T.continuous.tendsto v).comp ht
  obtain ⟨n, hn, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr he] with x hx heq
  exact tendsto_nhds_unique_of_eventuallyEq hx
    (tendsto_const_nhds.inner (ht.comp hn.tendsto_atTop))
    (Eventually.of_forall fun j => heq (n j))

end GeneralRows

open GeneralRows in
/-- The chosen operator field is represented by square-integrable rows whose
total squared norm on each fibre is the squared norm of the kernel there. -/
theorem OperatorLaws.fibreRows (A : OperatorLaws D) (k : s.total.X.H)
    (hk : BoundedField D.hs k) :
    ∀ᵐ b ∂B.μ, FibreRows (A.singular.realise.choose b k) (‖D.hs.part b k‖ ^ 2) := by
  obtain ⟨F, hd⟩ := D.sec.dense_parts D.sec_law
  let P (b : B.Ω) (x : X.X.Ω) (v : Lp ℂ 2 (D.sec.ν b)) : Prop :=
    ‖v‖ = ‖D.rows.size k x‖ ∧ ∀ j, D.op k (F j) x = ⟪v, D.sec.part b (F j)⟫_ℂ
  have hp : ∀ᵐ b ∂B.μ, ∀ᵐ x ∂D.sec.ν b, ∃ v, P b x v := by
    apply ae_on_fibres D (fun b x => ∃ v, P b x v)
    filter_upwards [represented A.formula k, D.rows.part_size k,
      ae_all_iff.mpr fun j => op_pairing A.formula k hk (F j)] with x hr hs he
    obtain ⟨hx, v, hv⟩ := hr
    refine ⟨v, ?_, fun j => (he j hx v hv).symm⟩
    rw [← (e D x hx).norm_map v, hv, hs]
  have hT := A.singular.realise.choose_spec.2.2 k hk
  filter_upwards [hp, hd, row_size_sq D k, D.sec.represent (D.rows.size k),
    ae_all_iff.mpr fun j => hT (F j),
    ae_all_iff.mpr fun j => D.sec.represent (D.op k (F j))] with b hb hden hs hf ht ho
  let R (x : X.X.Ω) := Classical.epsilon (P b x)
  have hR : ∀ᵐ x ∂D.sec.ν b, P b x (R x) :=
    hb.mono fun _ hx => Classical.epsilon_spec hx
  let f := D.sec.part b (D.rows.size k)
  have hn : (fun x => ‖R x‖ ^ 2) =ᵐ[D.sec.ν b] fun x => ‖f x‖ ^ 2 := by
    filter_upwards [hR, hf] with x hx hfx
    change f x = D.rows.size k x at hfx
    rw [hx.1, hfx]
  refine ⟨R, (Lp.memLp f).norm.integrable_sq.congr hn.symm, ?_, pairing_of_dense _ R hden ?_⟩
  · rw [integral_congr_ae hn, ← part_sq_integral f]
    exact hs
  · intro j
    rw [← ht j]
    filter_upwards [ho j, hR] with x hx hr
    exact hx.trans (hr.2 j)

end RigidProducts
