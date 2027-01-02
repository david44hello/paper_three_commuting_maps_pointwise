-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace RigidProducts

namespace GeneralRows

section Pullback

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → β}

/-- Complex conjugation on equivalence classes in L². -/
def conjugate (μ : Measure α) : Lp ℂ 2 μ →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 μ where
  toFun f := star f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g]
      with a h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₃, Pi.star_apply, h₂, Pi.add_apply, h₄, h₅, star_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (z • f), Lp.coeFn_smul z f,
      Lp.coeFn_smul (starRingEnd ℂ z) (star f), Lp.coeFn_star f] with a h₁ h₂ h₃ h₄
    rw [h₁, h₃, Pi.star_apply, h₂, Pi.smul_apply, Pi.smul_apply, h₄,
      Pi.star_apply, star_smul]
    rfl
  norm_map' f := by
    change ‖star f‖ = ‖f‖
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [Lp.coeFn_star f] with a ha
    rw [ha, Pi.star_apply, norm_star]

/-- Pull back along the right marginal and conjugate. -/
def pull (hp : MeasurePreserving p μ ν) : Lp ℂ 2 ν →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 μ :=
  (conjugate μ).comp (Lp.compMeasurePreservingₗᵢ ℂ p hp)

theorem pull_ae (hp : MeasurePreserving p μ ν) (v : Lp ℂ 2 ν) :
    ∀ᵐ a ∂μ, pull hp v a = star (v (p a)) := by
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving p hp v),
    Lp.coeFn_compMeasurePreserving v hp] with a hs hv
  exact hs.trans (congrArg star hv)

/-- A measurable left inverse modulo null sets suffices for surjectivity.
The left inverse identity is required only almost everywhere for the given measure. -/
theorem pull_surjective (hp : MeasurePreserving p μ ν) {r : β → α} (hr : Measurable r)
    (h : ∀ᵐ a ∂μ, r (p a) = a) : Function.Surjective (pull hp) := by
  have hi : MeasurePreserving r ν μ := by
    refine ⟨hr, ?_⟩
    rw [← hp.map_eq, Measure.map_map hr hp.measurable]
    exact (Measure.map_congr (show r ∘ p =ᵐ[μ] id from h)).trans Measure.map_id
  intro w
  let v := Lp.compMeasurePreserving r hi w
  refine ⟨star v, Lp.ext ?_⟩
  filter_upwards [pull_ae hp (star v), hp.quasiMeasurePreserving.ae (Lp.coeFn_star v),
    hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving w hi), h]
    with a he hs hv ha
  change v (p a) = w (r (p a)) at hv
  rw [he, hs, Pi.star_apply, star_star, hv, ha]

/-- The row pairing is the ordinary inner product with the unconjugated vector. -/
theorem inner_eq_integral (hp : MeasurePreserving p μ ν) (v u : Lp ℂ 2 ν)
    {k : α → ℂ} {f : β → ℂ} (hk : pull hp v =ᵐ[μ] k) (hf : u =ᵐ[ν] f) :
    ⟪v, u⟫_ℂ = ∫ a, k a * f (p a) ∂μ := by
  rw [L2.inner_def]
  have hm := (Lp.stronglyMeasurable v).inner (𝕜 := ℂ) (Lp.stronglyMeasurable u)
  have hmap := integral_map_of_stronglyMeasurable (μ := μ) hp.measurable hm
  rw [hp.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards [pull_ae hp v, hk, hp.quasiMeasurePreserving.ae hf] with a he h₁ h₂
  rw [RCLike.inner_apply', ← h₁, he, h₂]
  rfl

end Pullback

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- A single domain for all kernels, using the actual section measures of the view. -/
def domain (D : Kernels s) : Set X.X.Ω :=
  {x | MeasurePreserving s.right.π (D.rows.ν x) (D.sec.ν (X.base.π x))}

theorem domain_mem (F : KernelFormula D) : domain D ∈ ae X.X.μ := by
  filter_upwards [F.right_map] with x hx
  exact ⟨s.right.law.measurable, hx.trans (congrFun D.sec_law (X.base.π x)).symm⟩

def e (D : Kernels s) (x : X.X.Ω) (hx : x ∈ domain D) :
    Lp ℂ 2 (D.sec.ν (X.base.π x)) →ₛₗᵢ[starRingEnd ℂ] Lp ℂ 2 (D.rows.ν x) :=
  pull hx

/-- The row isometry acts on representatives by conjugated pullback. -/
theorem e_ae (D : Kernels s) (x : X.X.Ω) (hx : x ∈ domain D)
    (v : Lp ℂ 2 (D.sec.ν (X.base.π x))) :
    ∀ᵐ y ∂D.rows.ν x, e D x hx v y = star (v (s.right.π y)) :=
  pull_ae (p := s.right.π) hx v

private theorem prob_rows (F : KernelFormula D) :
    ∀ᵐ x ∂X.X.μ, IsProbabilityMeasure (D.rows.ν x) := by
  filter_upwards [F.right_map] with x hx
  constructor
  simpa only [Measure.map_apply s.right.law.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ] using congrArg (fun m => m Set.univ) hx

/-- On a measurable set of left coordinates, the rows give its preimage full mass.
Only the upper bound in the integral comparison needs to be measurable. -/
private theorem left_mem (F : KernelFormula D) {U : Set X.X.Ω} (hU : MeasurableSet U) :
    ∀ᵐ x ∂X.X.μ, x ∈ U → ∀ᵐ y ∂D.rows.ν x, s.left.π y ∈ U := by
  have hm := s.left.law.measurable hU
  have heq : (∫⁻ x in U, D.rows.ν x (s.left.π ⁻¹' U) ∂X.X.μ) = X.X.μ U := by
    rw [← D.row_law _ _ hm hU, Set.inter_self]
    exact s.left.law.measure_preimage hU.nullMeasurableSet
  have hle : (fun x => D.rows.ν x (s.left.π ⁻¹' U)) ≤ᵐ[X.X.μ.restrict U] fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae (prob_rows F)] with x hx
    exact prob_le_one
  have hone := ae_eq_of_ae_le_of_lintegral_le hle (by rw [heq]; exact measure_ne_top _ _)
    aemeasurable_const (by simp [heq])
  apply (ae_restrict_iff' hU).mp
  filter_upwards [hone, ae_restrict_of_ae (prob_rows F)] with x hx hp
  exact (mem_ae_iff_prob_eq_one hm).mpr hx

/-- Disintegration forces the left coordinate to be fixed on almost every row. -/
theorem left_ae (F : KernelFormula D) :
    ∀ᵐ x ∂X.X.μ, ∀ᵐ y ∂D.rows.ν x, s.left.π y = x := by
  obtain ⟨U, hm, hsep⟩ := exists_seq_separating X.X.Ω (p := MeasurableSet)
    MeasurableSet.univ Set.univ
  have test (n : ℕ) :
      ∀ᵐ x ∂X.X.μ, ∀ᵐ y ∂D.rows.ν x, s.left.π y ∈ U n ↔ x ∈ U n := by
    filter_upwards [left_mem F (hm n), left_mem F (hm n).compl] with x h₁ h₂
    by_cases hx : x ∈ U n
    · exact (h₁ hx).mono fun _ hy => iff_of_true hy hx
    · exact (h₂ hx).mono fun _ hy => iff_of_false hy hx
  filter_upwards [ae_all_iff.mpr test] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  exact hsep _ (Set.mem_univ _) _ (Set.mem_univ _) hy

/-- The inverse coordinate map from generation works simultaneously for all L² rows. -/
theorem e_surjective (F : KernelFormula D) :
    ∀ᵐ x ∂X.X.μ, ∃ hx : x ∈ domain D, Function.Surjective (e D x hx) := by
  obtain ⟨r, hr, hgen⟩ := s.generates
  filter_upwards [domain_mem F, left_ae F, F.ae_rows hgen] with x hx hl hg
  refine ⟨hx, pull_surjective (p := s.right.π) hx
    (r := fun z => r (x, z)) (hr.comp (measurable_const.prodMk measurable_id)) ?_⟩
  filter_upwards [hl, hg] with y hy he
  rwa [← hy]

theorem represented (F : KernelFormula D) (k : s.total.X.H) :
    ∀ᵐ x ∂X.X.μ, ∃ hx : x ∈ domain D, ∃ v, e D x hx v = D.rows.part x k := by
  filter_upwards [e_surjective F] with x hx
  obtain ⟨h, hs⟩ := hx
  exact ⟨h, hs _⟩

/-- For a fixed test section, evaluate the operator using any vector representing the row.
The exceptional set is independent of that vector. -/
theorem op_pairing (F : KernelFormula D) (k : s.total.X.H) (hk : BoundedField D.hs k)
    (f : X.X.H) :
    ∀ᵐ x ∂X.X.μ, ∀ (hx : x ∈ domain D) v, e D x hx v = D.rows.part x k →
      ⟪v, D.sec.part (X.base.π x) f⟫_ℂ = D.op k f x := by
  filter_upwards [F.op_apply k hk f, D.rows.represent k,
    X.base.law.quasiMeasurePreserving.ae (D.sec.represent f)] with x hop hr hf
  intro hx v hv
  rw [hop]
  exact inner_eq_integral (p := s.right.π) hx v _ (hv.symm ▸ hr) hf

/-- Testing on a countable dense family determines the vector representing the product row.
Right multiplication gives the adjoint on vectors before conjugation. -/
theorem bounded_composition (L : OperatorLaws D) (P : s.total.X.H)
    (hP : BoundedField D.hs P)
    (T : ∀ b, Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b))
    (hT : ∀ f, ∀ᵐ b ∂B.μ, D.sec.part b (D.op P f) = T b (D.sec.part b f))
    (F : ℕ → X.X.H) (hd : ∀ᵐ b ∂B.μ, DenseRange fun j => D.sec.part b (F j))
    (k : s.total.X.H) (hk : BoundedField D.hs k) :
    ∀ᵐ x ∂X.X.μ, ∃ hx : x ∈ domain D, ∃ v, e D x hx v = D.rows.part x k ∧
      e D x hx ((T (X.base.π x)).adjoint v) = D.rows.part x (D.right P k) := by
  have hb := L.prod_bound k P hk hP
  have hm (f : X.X.H) : D.op (D.right P k) f = D.op k (D.op P f) := by
    rw [(L.mul k P hk hP).2]
    rfl
  filter_upwards [represented L.formula k, represented L.formula (D.right P k),
    X.base.law.quasiMeasurePreserving.ae hd,
    X.base.law.quasiMeasurePreserving.ae (ae_all_iff.mpr fun j => hT (F j)),
    ae_all_iff.mpr fun j => op_pairing L.formula k hk (D.op P (F j)),
    ae_all_iff.mpr fun j => op_pairing L.formula (D.right P k) hb (F j)]
    with x hv hw hden ht h₁ h₂
  obtain ⟨hx, v, hv⟩ := hv
  obtain ⟨_, w, hw⟩ := hw
  refine ⟨hx, v, hv, ?_⟩
  suffices (T (X.base.π x)).adjoint v = w by rwa [this]
  apply ext_inner_right ℂ
  intro u
  refine hden.induction_on u (isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro j
  rw [ContinuousLinearMap.adjoint_inner_left, ← ht j, h₁ j hx v hv, h₂ j hx w hw, hm]

section Adjoint

open ProbabilityTheory

/-- Disintegrate an inner product over any measurable part of the base. -/
private theorem restricted_inner (D : Kernels s) (f g : X.X.H) {U : Set B.Ω}
    (hU : MeasurableSet U) :
    IntegrableOn (fun b => ⟪D.sec.part b f, D.sec.part b g⟫_ℂ) U B.μ ∧
    (∫ b in U, ⟪D.sec.part b f, D.sec.part b g⟫_ℂ ∂B.μ) =
      ∫ x in X.base.π ⁻¹' U, ⟪f x, g x⟫_ℂ ∂X.X.μ := by
  let κ : Kernel B.Ω X.X.Ω := ⟨X.law, Measure.measurable_of_measurable_coe _ X.measurable⟩
  let ρ := Kernel.const Unit (B.μ.restrict U)
  have hdis : (κ ∘ₖ ρ) () = X.X.μ.restrict (X.base.π ⁻¹' U) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    ext V hV
    rw [Measure.bind_apply hV κ.aemeasurable, Measure.restrict_apply hV]
    exact (X.disintegration V U hV hU).symm
  have hi : Integrable (fun x => ⟪f x, g x⟫_ℂ) ((κ ∘ₖ ρ) ()) := by
    rw [hdis]
    exact (L2.integrable_inner (𝕜 := ℂ) f g).integrableOn
  have he : (fun b => ⟪D.sec.part b f, D.sec.part b g⟫_ℂ) =ᵐ[B.μ.restrict U]
      fun b => ∫ x, ⟪f x, g x⟫_ℂ ∂κ b := by
    apply ae_restrict_of_ae
    filter_upwards [D.sec.represent f, D.sec.represent g] with b hf hg
    have hb : κ b = D.sec.ν b := (congrFun D.sec_law b).symm
    rw [L2.inner_def, hb]
    apply integral_congr_ae
    filter_upwards [hf, hg] with x hx hy
    rw [hx, hy]
  refine ⟨hi.integral_comp.congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← hdis]
  exact (Kernel.integral_comp hi).symm

/-- Restricting the input to a base set restricts the output to the same set.
This uses the common base of the two coordinates on almost every row. -/
private theorem local_action (F : KernelFormula D) (P : s.total.X.H)
    (hP : BoundedField D.hs P) (f : X.X.H) {U : Set B.Ω} (hU : MeasurableSet U) :
    ∃ u : X.X.H, u =ᵐ[X.X.μ] (X.base.π ⁻¹' U).indicator f ∧
      D.op P u =ᵐ[X.X.μ] (X.base.π ⁻¹' U).indicator (D.op P f) := by
  let V := X.base.π ⁻¹' U
  have hi := (Lp.memLp f).indicator (X.base.law.measurable hU).nullMeasurableSet
  let u := hi.toLp (V.indicator f)
  have hu : u =ᵐ[X.X.μ] V.indicator f := hi.coeFn_toLp
  refine ⟨u, hu, ?_⟩
  have hbase := s.right_base.trans s.left_base.symm
  filter_upwards [F.op_apply P hP u, F.op_apply P hP f, left_ae F, F.ae_rows hbase,
    F.ae_rows (s.right.law.quasiMeasurePreserving.ae_eq_comp hu)] with x h₁ h₂ hl hb hr
  have hm : ∀ᵐ y ∂D.rows.ν x, s.right.π y ∈ V ↔ x ∈ V := by
    filter_upwards [hl, hb] with y hy he
    change X.base.π (s.right.π y) = X.base.π (s.left.π y) at he
    simp only [V, Set.mem_preimage, he, hy]
  change D.op P u x = V.indicator (D.op P f) x
  by_cases hx : x ∈ V
  · rw [h₁, Set.indicator_of_mem hx, h₂]
    apply integral_congr_ae
    filter_upwards [hm, hr] with y hy hu'
    change u (s.right.π y) = V.indicator f (s.right.π y) at hu'
    rw [hu', Set.indicator_of_mem (hy.mpr hx)]
  · rw [h₁, Set.indicator_of_notMem hx]
    have hz : (fun y => P y * u (s.right.π y)) =ᵐ[D.rows.ν x] fun _ => 0 := by
      filter_upwards [hm, hr] with y hy hu'
      change u (s.right.π y) = V.indicator f (s.right.π y) at hu'
      rw [hu', Set.indicator_of_notMem (mt hy.mp hx), mul_zero]
    rw [integral_congr_ae hz, integral_zero]

private theorem inner_restrict {Y : System} {f u : Y.H} (g : Y.H) {V : Set Y.Ω}
    (hV : MeasurableSet V) (hu : u =ᵐ[Y.μ] V.indicator f) :
    (∫ x in V, ⟪f x, g x⟫_ℂ ∂Y.μ) = ⟪u, g⟫_ℂ := by
  rw [← integral_indicator hV, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  by_cases h : x ∈ V <;> simp [hx, h]

/-- Localize global self-adjointness before passing to the individual fibres. -/
theorem symmetric_pairing (L : OperatorLaws D) (P : s.total.X.H) (hP : BoundedField D.hs P)
    (hsa : D.adj P = P) (f g : X.X.H) :
    ∀ᵐ b ∂B.μ, ⟪D.sec.part b (D.op P f), D.sec.part b g⟫_ℂ =
      ⟪D.sec.part b f, D.sec.part b (D.op P g)⟫_ℂ := by
  have hop : (D.op P).adjoint = D.op P := (L.adj_op P hP).symm.trans (congrArg D.op hsa)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := fun b => ⟪D.sec.part b (D.op P f), D.sec.part b g⟫_ℂ)
    (g := fun b => ⟪D.sec.part b f, D.sec.part b (D.op P g)⟫_ℂ)
    (fun _ hU _ => (restricted_inner D _ _ hU).1)
    (fun _ hU _ => (restricted_inner D _ _ hU).1) ?_
  intro U hU _
  obtain ⟨u, hu, hv⟩ := local_action L.formula P hP f hU
  have hm := X.base.law.measurable hU
  rw [(restricted_inner D _ _ hU).2, (restricted_inner D _ _ hU).2,
    inner_restrict g hm hv, inner_restrict (D.op P g) hm hu]
  exact (congrArg (fun A : X.X.H →L[ℂ] X.X.H => ⟪A u, g⟫_ℂ) hop.symm).trans
    ((D.op P).adjoint_inner_left g u)

/-- The operator on a fibre is self-adjoint by the countable matrix entries. -/
theorem fibre_selfAdjoint (L : OperatorLaws D) (P : s.total.X.H) (hP : BoundedField D.hs P)
    (hsa : D.adj P = P) (T : ∀ b, Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b))
    (hT : ∀ f, ∀ᵐ b ∂B.μ, D.sec.part b (D.op P f) = T b (D.sec.part b f))
    (F : ℕ → X.X.H) (hd : ∀ᵐ b ∂B.μ, DenseRange fun j => D.sec.part b (F j)) :
    ∀ᵐ b ∂B.μ, (T b).adjoint = T b := by
  filter_upwards [hd, ae_all_iff.mpr fun i => hT (F i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => symmetric_pairing L P hP hsa (F i) (F j)]
    with b hden ht he
  apply ContinuousLinearMap.ext
  intro v
  refine hden.induction_on v (isClosed_eq (T b).adjoint.continuous (T b).continuous) ?_
  intro i
  apply ext_inner_right ℂ
  intro u
  refine hden.induction_on u
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro j
  rw [ContinuousLinearMap.adjoint_inner_left, ← ht j, ← ht i, he i j]

end Adjoint

end GeneralRows

variable {B : System} {X : Extension B} {s : Pair X X} {D : Kernels s}

/-- The bounded case, with the specific operator field from the singular model.
The two equations use a single representing vector and the same fixed row isometry.
Idempotence of the self-adjoint multiplier is unnecessary. -/
theorem OperatorLaws.bounded_rowComposition (L : OperatorLaws D)
    (dense : ∃ F : ℕ → X.X.H, ∀ᵐ b ∂B.μ, DenseRange (fun j => D.sec.part b (F j)))
    (P : s.total.X.H) (hP : BoundedField D.hs P) (hsa : D.adj P = P)
    (k : s.total.X.H) (hk : BoundedField D.hs k) :
    ∀ᵐ x ∂X.X.μ, ∃ hx : x ∈ GeneralRows.domain D, ∃ v,
      GeneralRows.e D x hx v = D.rows.part x k ∧
      GeneralRows.e D x hx (L.singular.realise.choose (X.base.π x) P v) =
        D.rows.part x (D.right P k) := by
  obtain ⟨F, hd⟩ := dense
  let T := fun b => L.singular.realise.choose b P
  have hT := L.singular.realise.choose_spec.2.2 P hP
  have hs := GeneralRows.fibre_selfAdjoint L P hP hsa T hT F hd
  filter_upwards [X.base.law.quasiMeasurePreserving.ae hs,
    GeneralRows.bounded_composition L P hP T hT F hd k hk] with x hx he
  obtain ⟨h, v, hv, hw⟩ := he
  rw [hx] at hw
  exact ⟨h, v, hv, hw⟩

/-! ### Extension from bounded kernels to all of L² -/

namespace GeneralRows

/-- Pass global L² convergence to fibrewise convergence on a subsequence. -/
theorem subseq_part {Y Z : System} (V : View Y Z) {f : Z.H} {u : ℕ → Z.H}
    (h : Tendsto u atTop (𝓝 f)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ᵐ x ∂Y.μ, Tendsto (fun j => V.part x (u (n j))) atTop (𝓝 (V.part x f)) := by
  have hs : Tendsto (fun i => V.size (u i - f)) atTop (𝓝 (0 : Y.H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [V.norm_size] using tendsto_iff_norm_sub_tendsto_zero.mp h
  obtain ⟨n, hn, hn'⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  refine ⟨n, hn, ?_⟩
  have hdist (i : ℕ) :
      ∀ᵐ x ∂Y.μ, ‖V.part x (u i) - V.part x f‖ = ‖V.size (u i - f) x‖ := by
    filter_upwards [V.part_add (u i - f) f, V.part_size (u i - f)] with x ha he
    rw [sub_add_cancel] at ha
    rw [ha, add_sub_cancel_right, he]
  filter_upwards [hn', Lp.coeFn_zero ℂ 2 Y.μ, ae_all_iff.mpr hdist] with x hx hz he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he, hz, Pi.zero_apply, norm_zero] using hx.norm

private theorem ae_view {Y : Extension B} {V : View B Y.X} (hV : V.ν = Y.law)
    {p : Y.X.Ω → Prop} (h : ∀ᵐ y ∂Y.X.μ, p y) :
    ∀ᵐ b ∂B.μ, ∀ᵐ y ∂V.ν b, p y := by
  have hm := Measure.measurable_of_measurable_coe _ Y.measurable
  have hb : B.μ.bind Y.law = Y.X.μ := by
    ext A hA
    rw [Measure.bind_apply hA hm.aemeasurable]
    simpa using (Y.disintegration A Set.univ hA MeasurableSet.univ).symm
  rw [hV]
  apply Measure.ae_ae_of_ae_bind hm.aemeasurable
  rwa [hb]

/-- Simple representatives give a dense set of fields with bounded fibre norms. -/
theorem dense_bounded {Y : Extension B} (V : View B Y.X) (hV : V.ν = Y.law) :
    Dense {f : Y.X.H | BoundedField V f} := by
  refine (Lp.simpleFunc.dense (E := ℂ) (μ := Y.X.μ) (p := 2) ENNReal.ofNat_ne_top).mono ?_
  intro f hf
  let u : Lp.simpleFunc ℂ 2 Y.X.μ := ⟨f, hf⟩
  let g := Lp.simpleFunc.toSimpleFunc u
  obtain ⟨c, hc⟩ := (g.finite_range.image (fun z => ‖z‖)).bddAbove
  have hg : ∀ᵐ b ∂B.μ, ∀ᵐ y ∂V.ν b, g y = f y :=
    ae_view hV (Lp.simpleFunc.toSimpleFunc_eq_toFun u)
  refine ⟨‖c‖, ?_⟩
  filter_upwards [V.represent f, hg] with b hrep hfg
  have : IsProbabilityMeasure (V.ν b) := by rw [hV]; infer_instance
  calc
    ‖V.part b f‖ ≤ ‖Lp.const 2 (V.ν b) c‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hrep, hfg, Lp.coeFn_const 2 (V.ν b) c] with y hy hgy hcy
      rw [hy, ← hgy, hcy]
      exact (hc (Set.mem_image_of_mem _ (Set.mem_range_self y))).trans (Real.le_norm_self _)
    _ = ‖c‖ := by
      rw [Lp.norm_const _ _ _ (by norm_num), probReal_univ, Real.one_rpow, mul_one]

/-- No boundedness of the input row field is needed. Both sides converge along
a common subsequence because right multiplication is continuous on global L². -/
theorem composition (L : OperatorLaws D) (P : s.total.X.H) (hP : BoundedField D.hs P)
    (T : ∀ b, Lp ℂ 2 (D.sec.ν b) →L[ℂ] Lp ℂ 2 (D.sec.ν b))
    (hT : ∀ f, ∀ᵐ b ∂B.μ, D.sec.part b (D.op P f) = T b (D.sec.part b f))
    (F : ℕ → X.X.H) (hd : ∀ᵐ b ∂B.μ, DenseRange fun j => D.sec.part b (F j))
    (k : s.total.X.H) :
    ∀ᵐ x ∂X.X.μ, ∃ hx : x ∈ domain D, ∃ v, e D x hx v = D.rows.part x k ∧
      e D x hx ((T (X.base.π x)).adjoint v) = D.rows.part x (D.right P k) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (dense_bounded D.hs D.hs_law k)
  obtain ⟨n, hn, hn'⟩ := subseq_part D.rows ht
  have ht' : Tendsto (fun j => D.right P (u (n j))) atTop (𝓝 (D.right P k)) :=
    ((D.right P).continuous.tendsto k).comp (ht.comp hn.tendsto_atTop)
  obtain ⟨m, hm, hm'⟩ := subseq_part D.rows ht'
  filter_upwards [represented L.formula k, hn', hm',
    ae_all_iff.mpr fun i => bounded_composition L P hP T hT F hd (u i) (hu i)]
    with x hv h₁ h₂ he
  obtain ⟨hx, v, hv⟩ := hv
  refine ⟨hx, v, hv, ?_⟩
  have hseq (i : ℕ) : ∃ w, e D x hx w = D.rows.part x (u i) ∧
      e D x hx ((T (X.base.π x)).adjoint w) = D.rows.part x (D.right P (u i)) :=
    (he i).choose_spec
  choose w hw hw' using hseq
  have htend : Tendsto (fun j => w (n j)) atTop (𝓝 v) := by
    rw [(e D x hx).isometry.tendsto_nhds_iff, hv]
    simpa only [Function.comp_def, hw] using h₁
  have hlim := ((e D x hx).continuous.tendsto _).comp
    (((T (X.base.π x)).adjoint.continuous.tendsto v).comp (htend.comp hm.tendsto_atTop))
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hw'] using hlim) h₂

end GeneralRows

/-- Assemble the common operator field and row isometries. The only additional input
to the operator laws is a countable family dense on almost every section fibre. -/
theorem OperatorLaws.rowComposition (L : OperatorLaws D)
    (dense : ∃ F : ℕ → X.X.H, ∀ᵐ b ∂B.μ, DenseRange (fun j => D.sec.part b (F j))) :
    RowComposition D := by
  obtain ⟨A, _, _, hact⟩ := L.singular.realise
  refine ⟨⟨A, hact, GeneralRows.domain D, GeneralRows.domain_mem L.formula,
    GeneralRows.e D, ?_⟩, dense⟩
  obtain ⟨F, hd⟩ := dense
  intro P hP hsa k
  let T := fun b => A b P
  have hs := GeneralRows.fibre_selfAdjoint L P hP hsa T (hact P hP) F hd
  filter_upwards [X.base.law.quasiMeasurePreserving.ae hs,
    GeneralRows.composition L P hP T (hact P hP) F hd k] with x hx he
  obtain ⟨h, v, hv, hw⟩ := he
  rw [hx] at hw
  exact ⟨h, v, hv, hw⟩

end RigidProducts
