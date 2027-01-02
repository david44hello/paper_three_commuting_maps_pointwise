-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Proofs.Lift

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RigidProducts

/-- To construct the action only the row formula of the square is needed. -/
structure SquareData {B : System} (X : Extension B) where
  square : Pair X X
  D : Kernels square
  formula : KernelFormula D

abbrev SquareData.K {B : System} {X : Extension B} (C : SquareData X) :=
  C.square.total.X.H

variable {B : System} {X Y : Extension B} {p : Pair X Y} {C : SquareData X}

namespace BuildLift

section Product

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Write the squared extended norm without needing any finiteness hypothesis. -/
private theorem norm_sq {f : α → ℂ} (hf : Measurable f) (μ : Measure α) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]

private theorem integral_bound {f g : α → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ‖∫ t, f t * g t ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (hf.aestronglyMeasurable (μ := μ)) hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hg).aestronglyMeasurable] at h
  exact (eNorm_integral_le_lintegral_eNorm _).trans h

variable {k : α × α → ℂ} {u : α × β → ℂ}

private def contract (μ : Measure α) (k : α × α → ℂ) (u : α × β → ℂ)
    (z : α × β) : ℂ := ∫ t, k (z.1, t) * u (t, z.2) ∂μ

private theorem measurable_integrand (hk : Measurable k) (hu : Measurable u) :
    Measurable (fun w : (α × β) × α => k (w.1.1, w.2) * u (w.2, w.1.2)) :=
  (hk.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hu.comp (measurable_snd.prodMk measurable_fst.snd))

variable [SFinite μ] [SFinite ν]

private theorem measurable_contract (hk : Measurable k) (hu : Measurable u) :
    Measurable (contract μ k u) :=
  ((measurable_integrand hk hu).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Cauchy-Schwarz in the shared variable, followed by Tonelli in the two
independent variables. This estimate is valid even for infinite norms. -/
private theorem contract_le (hk : Measurable k) (hu : Measurable u) :
    eLpNorm (contract μ k u) 2 (μ.prod ν) ≤
      eLpNorm k 2 (μ.prod μ) * eLpNorm u 2 (μ.prod ν) := by
  have hK := hk.eNorm.pow_const (2 : ℝ)
  have hU := hu.eNorm.pow_const (2 : ℝ)
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 from zero_lt_two),
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq (measurable_contract hk hu),
    norm_sq hk, norm_sq hu, lintegral_prod _ hK.aemeasurable,
    lintegral_prod_symm _ hU.aemeasurable, ← lintegral_prod_mul
      (hK.lintegral_prod_right' (ν := μ)).aemeasurable
      (hU.lintegral_prod_left' (μ := μ)).aemeasurable]
  apply lintegral_mono
  rintro ⟨x,y⟩
  have hx : Measurable (fun t => k (x, t)) := hk.comp measurable_prodMk_left
  have hy : Measurable (fun t => u (t, y)) := hu.comp measurable_prodMk_right
  have h := ENNReal.rpow_le_rpow (integral_bound (μ := μ) hx hy)
    (show (0 : ℝ) ≤ 2 from zero_le_two)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq hx, norm_sq hy] at h
  exact h

omit [SFinite μ] in
private theorem memLp_rows (hu : Measurable u) (h : MemLp u 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => u (x, y)) 2 ν := by
  have hm := hu.eNorm.pow_const (2 : ℝ≥0∞).toReal
  have ht := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top h.eLpNorm_lt_top
  rw [lintegral_prod _ hm.aemeasurable] at ht
  filter_upwards [ae_lt_top hm.lintegral_prod_right' ht.ne] with x hx
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (hu.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx

private theorem memLp_cols (hu : Measurable u) (h : MemLp u 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => u (x, y)) 2 μ := by
  have hm := hu.eNorm.pow_const (2 : ℝ≥0∞).toReal
  have ht := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top h.eLpNorm_lt_top
  rw [lintegral_prod_symm _ hm.aemeasurable] at ht
  filter_upwards [ae_lt_top hm.lintegral_prod_left' ht.ne] with y hy
  exact (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (hu.comp measurable_prodMk_right).aestronglyMeasurable).mpr hy

end Product

/-- Integrate a uniform comparison of fibre norms over the base. -/
private theorem global_le (Z : Extension B) {f g : Z.X.Ω → ℂ} {c : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ b ∂B.μ, eLpNorm f 2 (Z.law b) ≤ c * eLpNorm g 2 (Z.law b)) :
    eLpNorm f 2 Z.X.μ ≤ c * eLpNorm g 2 Z.X.μ := by
  have gm : Measurable (fun b => ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂Z.law b) :=
    (Measure.measurable_lintegral (hg.eNorm.pow_const (2 : ℝ))).comp Z.measurable_law
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 from zero_lt_two),
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq hf, norm_sq hg,
    ← Z.lintegral_law (hf.eNorm.pow_const _), ← Z.lintegral_law (hg.eNorm.pow_const _),
    ← lintegral_const_mul _ gm]
  apply lintegral_mono_ae
  filter_upwards [h] with b hb
  have hs := ENNReal.rpow_le_rpow hb (show (0 : ℝ) ≤ 2 from zero_le_two)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, norm_sq hf, norm_sq hg] at hs
  exact hs

private def coords (p : Pair X Y) (z : p.total.X.Ω) : X.X.Ω × Y.X.Ω :=
  (p.left.π z, p.right.π z)

private theorem measurable_coords (p : Pair X Y) : Measurable (coords p) :=
  p.left.law.measurable.prodMk p.right.law.measurable

private theorem coords_law (p : Pair X Y) :
    ∀ᵐ b ∂B.μ, MeasurePreserving (coords p) (p.total.law b) ((X.law b).prod (Y.law b)) :=
  p.joint.mono fun _ hb => ⟨measurable_coords p, hb⟩

/-- Coordinate recovery transports the product law back to the original fibre. -/
private theorem inverse_law (p : Pair X Y) :
    ∀ᵐ b ∂B.μ, MeasurePreserving p.generates.choose ((X.law b).prod (Y.law b))
      (p.total.law b) := by
  filter_upwards [coords_law p, p.total.ae_law p.generates.choose_spec.2] with b hp hr
  refine ⟨p.generates.choose_spec.1, ?_⟩
  rw [← hp.map_eq, Measure.map_map p.generates.choose_spec.1 hp.measurable]
  exact (Measure.map_congr (show p.generates.choose ∘ coords p =ᵐ[p.total.law b] id
    from hr)).trans Measure.map_id

def rep (p : Pair X Y) (u : p.total.X.H) : X.X.Ω × Y.X.Ω → ℂ :=
  u ∘ p.generates.choose

private theorem measurable_rep (p : Pair X Y) (u : p.total.X.H) : Measurable (rep p u) :=
  (Lp.stronglyMeasurable u).measurable.comp p.generates.choose_spec.1

private theorem rep_mem (p : Pair X Y) (u : p.total.X.H) :
    ∀ᵐ b ∂B.μ, MemLp (rep p u) 2 ((X.law b).prod (Y.law b)) := by
  filter_upwards [inverse_law p, p.total.ae_memLp_law u] with b hr hu
  exact hu.comp_measurePreserving hr

private theorem rep_norm (p : Pair X Y) (u : p.total.X.H) :
    ∀ᵐ b ∂B.μ, eLpNorm (rep p u) 2 ((X.law b).prod (Y.law b)) =
      eLpNorm u 2 (p.total.law b) := by
  filter_upwards [inverse_law p] with b hr
  exact eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable u).aestronglyMeasurable hr

/-- Integrate against the left variable only, retaining the right coordinate. -/
private def applyFn (p : Pair X Y) (C : SquareData X) (k : C.K) (u : p.total.X.H)
    (z : p.total.X.Ω) : ℂ :=
  contract (X.law (p.total.base.π z)) (rep C.square k) (rep p u) (coords p z)

private theorem measurable_applyFn (p : Pair X Y) (C : SquareData X) (k : C.K)
    (u : p.total.X.H) : Measurable (applyFn p C k u) := by
  let κ : Kernel p.total.X.Ω X.X.Ω :=
    ⟨X.law ∘ p.total.base.π, X.measurable_law.comp p.total.base.law.measurable⟩
  let : IsMarkovKernel κ := ⟨fun z => X.prob (p.total.base.π z)⟩
  have hm := (measurable_integrand (measurable_rep C.square k) (measurable_rep p u)).comp
    (((measurable_coords p).comp (measurable_fst (β := X.X.Ω))).prodMk measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private theorem fibre_le (p : Pair X Y) (C : SquareData X) (k : C.K) (u : p.total.X.H) :
    ∀ᵐ b ∂B.μ, eLpNorm (applyFn p C k u) 2 (p.total.law b) ≤
      eLpNorm k 2 (C.square.total.law b) * eLpNorm u 2 (p.total.law b) := by
  filter_upwards [coords_law p, p.total.ae_base_fibre, rep_norm C.square k, rep_norm p u]
    with b hp hb hk hu
  have he : applyFn p C k u =ᵐ[p.total.law b]
      contract (X.law b) (rep C.square k) (rep p u) ∘ coords p := by
    filter_upwards [hb] with z hz
    rw [applyFn, hz, Function.comp_apply]
  have hm := measurable_contract (μ := X.law b) (measurable_rep C.square k) (measurable_rep p u)
  rw [eLpNorm_congr_ae he, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp,
    ← hk, ← hu]
  exact contract_le (measurable_rep C.square k) (measurable_rep p u)

private theorem part_norm (Z : Extension B) (V : View B Z.X) (hV : V.ν = Z.law)
    (u : Z.X.H) :
    ∀ᵐ b ∂B.μ, eLpNorm u 2 (Z.law b) = ‖V.part b u‖ₑ := by
  rw [← hV]
  filter_upwards [V.represent u] with b hb
  rw [← eLpNorm_congr_ae hb, Lp.eNorm_def]

private theorem applyFn_le (p : Pair X Y) (C : SquareData X) (k : C.K) {c : ℝ}
    (hk : Uniform C.D.hs k c) (u : p.total.X.H) :
    eLpNorm (applyFn p C k u) 2 p.total.X.μ ≤ ENNReal.ofReal c * ‖u‖ₑ := by
  rw [Lp.eNorm_def]
  apply global_le p.total (measurable_applyFn p C k u) (Lp.stronglyMeasurable u).measurable
  filter_upwards [fibre_le p C k u, part_norm C.square.total C.D.hs C.D.hs_law k, hk]
    with b hb he hc
  rw [he, ← ofReal_norm] at hb
  exact hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

private theorem applyFn_mem (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) (u : p.total.X.H) :
    MemLp (applyFn p C k u) 2 p.total.X.μ := by
  obtain ⟨c, hc⟩ := hk
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  exact (applyFn_le p C k hc u).trans_lt (by finiteness)

private theorem global_eq (Z : Extension B) {f g : Z.X.Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ b ∂B.μ, f =ᵐ[Z.law b] g) : f =ᵐ[Z.X.μ] g := by
  have hn : MeasurableSet {x | ¬f x = g x} := (measurableSet_eq_fun hf hg).compl
  rw [EventuallyEq, ae_iff, ← Z.bind_law, Measure.bind_apply hn Z.measurable_law.aemeasurable]
  exact (lintegral_eq_zero_iff (Z.measurable _ hn)).mpr (h.mono fun _ hb => ae_iff.mp hb)

/-- A representative in product coordinates agrees on almost every column.
The exceptional column set may depend on the representative. -/
private theorem column_eq (p : Pair X Y) (u : p.total.X.H)
    {F : X.X.Ω × Y.X.Ω → ℂ} (hF : Measurable F)
    (h : ∀ᵐ z ∂p.total.X.μ, u z = F (coords p z)) :
    ∀ᵐ b ∂B.μ, ∀ᵐ z ∂p.total.law b, ∀ᵐ t ∂X.law (p.total.base.π z),
      rep p u (t, p.right.π z) = F (t, p.right.π z) := by
  filter_upwards [coords_law p, p.total.ae_law h, p.total.ae_law p.generates.choose_spec.2,
    p.total.ae_base_fibre] with b hp he hr hb
  have hprod : rep p u =ᵐ[(X.law b).prod (Y.law b)] F := by
    rw [EventuallyEq, ← hp.map_eq, ae_map_iff hp.aemeasurable
      (measurableSet_eq_fun (measurable_rep p u) hF)]
    filter_upwards [he, hr] with z hz hrec
    exact (congrArg (⇑u) hrec).trans hz
  have hswap : ∀ᵐ w ∂(Y.law b).prod (X.law b), rep p u w.swap = F w.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
  have hy : MeasurePreserving p.right.π (p.total.law b) (Y.law b) :=
    measurePreserving_snd.comp hp
  filter_upwards [hb, hy.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hswap)]
    with z hz hcol
  rw [hz]
  exact hcol

private theorem slice_integrable (p : Pair X Y) (C : SquareData X) (k : C.K)
    (u : p.total.X.H) :
    ∀ᵐ b ∂B.μ, ∀ᵐ z ∂p.total.law b, Integrable
      (fun t => rep C.square k (p.left.π z, t) * rep p u (t, p.right.π z))
      (X.law (p.total.base.π z)) := by
  filter_upwards [coords_law p, p.total.ae_base_fibre, rep_mem C.square k, rep_mem p u]
    with b hp hb hk hu
  have hx : MeasurePreserving p.left.π (p.total.law b) (X.law b) := measurePreserving_fst.comp hp
  have hy : MeasurePreserving p.right.π (p.total.law b) (Y.law b) := measurePreserving_snd.comp hp
  filter_upwards [hb,
    hx.quasiMeasurePreserving.ae (memLp_rows (measurable_rep C.square k) hk),
    hy.quasiMeasurePreserving.ae (memLp_cols (measurable_rep p u) hu)] with z hz hr hc
  rw [hz]
  exact hr.integrable_mul hc

private theorem rep_rec (p : Pair X Y) (u : p.total.X.H) :
    ∀ᵐ z ∂p.total.X.μ, rep p u (coords p z) = u z :=
  p.generates.choose_spec.2.mono fun _ h => congrArg (⇑u) h

private theorem applyFn_add (p : Pair X Y) (C : SquareData X) (k : C.K)
    (u v : p.total.X.H) :
    applyFn p C k (u + v) =ᵐ[p.total.X.μ] applyFn p C k u + applyFn p C k v := by
  have h := column_eq p (u + v) ((measurable_rep p u).fun_add (measurable_rep p v)) (by
    filter_upwards [Lp.coeFn_add u v, rep_rec p u, rep_rec p v] with z hz hu hv
    rw [hz, Pi.add_apply, hu, hv])
  apply global_eq p.total (measurable_applyFn p C k _)
    ((measurable_applyFn p C k u).add (measurable_applyFn p C k v))
  filter_upwards [h, slice_integrable p C k u, slice_integrable p C k v] with b he hu hv
  filter_upwards [he, hu, hv] with z hz h₁ h₂
  simp only [applyFn, contract, coords, Pi.add_apply]
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [ht, mul_add]

private theorem applyFn_smul (p : Pair X Y) (C : SquareData X) (k : C.K)
    (a : ℂ) (u : p.total.X.H) :
    applyFn p C k (a • u) =ᵐ[p.total.X.μ] a • applyFn p C k u := by
  have h := column_eq p (a • u) ((measurable_const (a := a)).fun_smul (measurable_rep p u)) (by
      filter_upwards [Lp.coeFn_smul a u, rep_rec p u] with z hz hu
      rw [hz, Pi.smul_apply, hu])
  refine global_eq p.total (measurable_applyFn p C k (a • u))
    ((measurable_const (a := a)).fun_smul (measurable_applyFn p C k u)) ?_
  filter_upwards [h] with b he
  filter_upwards [he] with z hz
  simp only [Pi.smul_apply, applyFn, contract, coords]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [ht, mul_smul_comm]

private def linear (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) : p.total.X.H →ₗ[ℂ] p.total.X.H where
  toFun u := (applyFn_mem p C k hk u).toLp (applyFn p C k u)
  map_add' u v := by
    apply Lp.ext
    exact (((applyFn_mem p C k hk (u + v)).coeFn_toLp.trans
      (applyFn_add p C k u v)).trans
      ((applyFn_mem p C k hk u).coeFn_toLp.add
        (applyFn_mem p C k hk v).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm
  map_smul' a u := by
    apply Lp.ext
    exact (((applyFn_mem p C k hk (a • u)).coeFn_toLp.trans
      (applyFn_smul p C k a u)).trans
      ((applyFn_mem p C k hk u).coeFn_toLp.fun_comp (a • ·)).symm).trans
        (Lp.coeFn_smul a _).symm

private theorem linear_bound (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) (u : p.total.X.H) :
    ‖linear p C k hk u‖ ≤ hk.choose * ‖u‖ := by
  have h := applyFn_le p C k hk.choose_spec u
  have hc : 0 ≤ hk.choose := by
    obtain ⟨b, hb⟩ := hk.choose_spec.exists
    exact (norm_nonneg _).trans hb
  change ‖(applyFn_mem p C k hk u).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness) h

/-- The action is required only on kernels with essentially bounded fibre norm. -/
private def act (p : Pair X Y) (C : SquareData X) (k : C.K) :
    p.total.X.H →L[ℂ] p.total.X.H :=
  open Classical in
  if hk : BoundedField C.D.hs k then
    (linear p C k hk).mkContinuous hk.choose (linear_bound p C k hk)
  else 0

private theorem act_ae (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) (u : p.total.X.H) :
    act p C k u =ᵐ[p.total.X.μ] applyFn p C k u := by
  rw [act, dite_eq_left hk]
  exact (applyFn_mem p C k hk u).coeFn_toLp

private theorem act_bound (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) (u : p.total.X.H) :
    ∀ᵐ b ∂B.μ, ‖p.total.view.part b (act p C k u)‖ ≤
      ‖C.D.hs.part b k‖ * ‖p.total.view.part b u‖ := by
  filter_upwards [fibre_le p C k u, p.total.ae_law (act_ae p C k hk u),
    part_norm C.square.total C.D.hs C.D.hs_law k,
    part_norm p.total p.total.view rfl u,
    part_norm p.total p.total.view rfl (act p C k u)] with b hb he hK hU hA
  rw [← eLpNorm_congr_ae (show act p C k u =ᵐ[p.total.law b] applyFn p C k u from he),
    hA, hK, hU] at hb
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using ENNReal.toReal_mono (by finiteness) hb

/-- The given row formula written in the product coordinates of the square. -/
theorem op_rep (C : SquareData X) (k : C.K) (hk : BoundedField C.D.hs k)
    (f : X.X.H) :
    ∀ᵐ x ∂X.X.μ, C.D.op k f x =
      ∫ t, rep C.square k (x, t) * f t ∂X.law (X.base.π x) := by
  have F := C.formula
  filter_upwards [F.op_apply k hk f, F.right_map, GeneralRows.left_ae F,
    F.ae_rows (rep_rec C.square k)] with x hop hm hl hr
  have hsm : StronglyMeasurable (fun t => rep C.square k (x, t) * f t) :=
    ((measurable_rep C.square k).comp measurable_prodMk_left).stronglyMeasurable.mul
      (Lp.stronglyMeasurable f)
  rw [hop, ← hm, integral_map_of_stronglyMeasurable C.square.right.law.measurable hsm]
  apply integral_congr_ae
  filter_upwards [hl, hr] with z hz he
  rw [← hz, ← he]
  rfl

private theorem act_pure (p : Pair X Y) (C : SquareData X) (k : C.K)
    (hk : BoundedField C.D.hs k) (f : X.X.H) (g : Y.X.H) (v : p.total.X.H)
    (hv : ∀ᵐ z ∂p.total.X.μ, v z = f (p.left.π z) * g (p.right.π z)) :
    ∀ᵐ z ∂p.total.X.μ, act p C k v z = C.D.op k f (p.left.π z) * g (p.right.π z) := by
  have hF : Measurable (fun w : X.X.Ω × Y.X.Ω => f w.1 * g w.2) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).fun_mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hG : Measurable (fun z => C.D.op k f (p.left.π z) * g (p.right.π z)) :=
    ((Lp.stronglyMeasurable (C.D.op k f)).measurable.comp p.left.law.measurable).fun_mul
      ((Lp.stronglyMeasurable g).measurable.comp p.right.law.measurable)
  refine (act_ae p C k hk v).trans (global_eq p.total (measurable_applyFn p C k v) hG ?_)
  filter_upwards [column_eq p v hF hv, p.total.ae_law p.left_base,
    p.total.ae_law (p.left.law.quasiMeasurePreserving.ae (op_rep C k hk f))]
    with b hc hb hop
  filter_upwards [hc, hb, hop] with z hz hbase hx
  change X.base.π (p.left.π z) = p.total.base.π z at hbase
  simp only [applyFn, contract, coords, hx, hbase]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hz] with t ht
  rw [ht, mul_assoc]

/-- The same integral acts on its own relative square during construction. -/
theorem exists_action (p : Pair X Y) (C : SquareData X) :
    ∃ A : C.K → p.total.X.H →L[ℂ] p.total.X.H,
      (∀ k, BoundedField C.D.hs k → ∀ v, ∀ᵐ b ∂B.μ,
        ‖p.total.view.part b (A k v)‖ ≤ ‖C.D.hs.part b k‖ * ‖p.total.view.part b v‖) ∧
      ∀ k, BoundedField C.D.hs k → ∀ f : X.X.H, ∀ g : Y.X.H, ∀ v : p.total.X.H,
        (∀ᵐ z ∂p.total.X.μ, v z = f (p.left.π z) * g (p.right.π z)) →
        ∀ᵐ z ∂p.total.X.μ, A k v z = C.D.op k f (p.left.π z) * g (p.right.π z) :=
  ⟨act p C, act_bound p C, act_pure p C⟩

end BuildLift

/-- A bounded square kernel acts on the first coordinate of every relative pair. -/
theorem Pair.exists_lift (p : Pair X Y) (C : Coordinate X) : Nonempty (Lift p C) := by
  obtain ⟨A, hb, hp⟩ := BuildLift.exists_action p ⟨C.square, C.D, C.ops.formula⟩
  exact ⟨⟨A, hb, fun k hk f _ => hp k hk f⟩⟩

end RigidProducts
