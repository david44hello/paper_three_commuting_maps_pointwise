-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Defs.Core
public import RigidProducts.Proofs.DenseFibres

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace RigidProducts

namespace GeneralSpectral

variable {B Y : System} {X Z : Extension B} {C : Coordinate X} {V : View B Z.X}

theorem padded_mem (d : ℕ → ℝ) (i : Slot) : padded d i ∈ {0} ∪ Set.range d := by
  unfold padded
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- Homogeneity identifies the ordered approximation numbers simultaneously
at almost every base point, with no sign or phase ambiguity. -/
theorem numbers_eq_spectrum {k : C.K} (hk : C.Homogeneous k) :
    ∀ᵐ b ∂B.μ, ∀ j, number (field C k b) j = C.spectrum k j := by
  apply ae_all_iff.mpr
  intro j
  obtain ⟨z, hz⟩ := hk j
  change Lp.const 2 B.μ z = C.D.singular j k at hz
  have hnorm : C.spectrum k j = ‖z‖ := by
    rw [Coordinate.spectrum, ← hz, Lp.norm_const _ _ _ (by norm_num),
      probReal_univ, Real.one_rpow, mul_one]
  have hval : ∀ᵐ b ∂B.μ, C.D.singular j k b = z := by
    rw [← hz]
    exact Lp.coeFn_const 2 B.μ z
  filter_upwards [hval, C.ops.singular.realise.choose_spec.2.1 j k] with b hb h
  change C.D.singular j k b = (number (field C k b) j : ℂ) at h
  rw [hnorm, ← hb, h, Complex.norm_real, number, Real.norm_of_nonneg Metric.infDist_nonneg]

/-- The elementary property of a bounded flattening times its adjoint. -/
def GramFields (a : Axis C V) : Prop :=
  ∀ f, BoundedField V f → PositiveField C (a.gram f)

/-- Scalar products of measurable frame vectors are base L² functions. -/
def FrameOverlaps (W : View B Y) : Prop :=
  ∀ (E F : MeasurableFrame W) (i j : Slot),
    ∃ c : B.H, ∀ᵐ b ∂B.μ, c b = ⟪E.vec b i, F.vec b j⟫_ℂ

/-- Diagonal action on the same countable family in almost every fibre. -/
def Diagonal (C : Coordinate X) (k : C.K) (E : MeasurableFrame C.D.sec)
    (d : Slot → ℝ) : Prop :=
  ∀ᵐ b ∂B.μ, ∀ i, field C k b (E.vec b i) = (d i : ℂ) • E.vec b i

theorem SingleFieldSpectralTheorem.diagonalize
    (h : SingleFieldSpectralTheorem C.D.sec) {k : C.K}
    (hk : PositiveField C k) (hom : C.Homogeneous k) :
    ∃ E : MeasurableFrame C.D.sec,
      Diagonal C k E (padded (C.spectrum k)) ∧
      ∀ᵐ b ∂B.μ, ∀ j, C.spectrum k j ≠ 0 → E.vec b (j, true) ≠ 0 := by
  obtain ⟨E, hE⟩ := h (field C k)
    (fun u => ⟨C.D.op k u, C.ops.singular.realise.choose_spec.2.2 k hk.1 u⟩) hk.2
  have hnum := numbers_eq_spectrum hom
  refine ⟨E, ?_, ?_⟩
  · filter_upwards [hE, hnum] with b he hn
    rw [funext hn] at he
    exact he.1
  · filter_upwards [hE, hnum] with b he hn
    rw [funext hn] at he
    exact he.2

theorem Diagonal.cut {k : C.K} {E : MeasurableFrame C.D.sec} {d : Slot → ℝ}
    (h : Diagonal C k E d) {cut : ℝ → C.K → C.K} (hc : CutAction C cut)
    (hk : PositiveField C k) (hom : C.Homogeneous k) {δ : ℝ} (hδ : 0 < δ) :
    Diagonal C (cut δ k) E (fun i => mark δ (d i)) := by
  filter_upwards [h, hc k hk hom δ hδ] with b he hp
  exact fun i => hp (d i) (E.vec b i) (he i)

/-- A real diagonal operator on a total orthonormal family is self-adjoint.
Zeros in the family do not affect the argument. -/
theorem selfAdjoint_of_diagonal {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {e : Slot → H} {d : Slot → ℝ}
    {T : H →L[ℂ] H}
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (ht : ∀ i, T (e i) = (d i : ℂ) • e i) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨i, rfl⟩
  suffices h : innerSL ℂ (T.adjoint (e i)) = innerSL ℂ (T (e i)) from
    ext_inner_right ℂ (fun v => DFunLike.congr_fun h v)
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨j, rfl⟩
  rw [innerSL_apply_apply, innerSL_apply_apply, T.adjoint_inner_left,
    ht i, ht j, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  by_cases hij : i = j
  · rw [hij]
  have hz : ⟪e i, e j⟫_ℂ = 0 := by
    by_cases hi : e i = 0
    · rw [hi, inner_zero_left]
    by_cases hj : e j = 0
    · rw [hj, inner_zero_right]
    exact ho.inner_eq_zero (show (⟨i, hi⟩ : {i // e i ≠ 0}) ≠ ⟨j, hj⟩ from
      fun h => hij (congrArg Subtype.val h))
  rw [hz, mul_zero, mul_zero]

theorem Diagonal.selfAdjoint {k : C.K} {E : MeasurableFrame C.D.sec} {d : Slot → ℝ}
    (h : Diagonal C k E d) : ∀ᵐ b ∂B.μ, IsSelfAdjoint (field C k b) := by
  filter_upwards [E.orthonormal, E.total, h] with b ho hd ht
  exact selfAdjoint_of_diagonal ho hd ht

section Entries

variable {E F : MeasurableFrame C.D.sec} {k : C.K} {d : Slot → ℝ}
    {i j : Slot} {c x : B.H}

/-- The left eigenvalue moves through the inner product by self-adjointness.
Its complex conjugate equals itself. -/
theorem Diagonal.left_entry (h : Diagonal C k E d)
    (hc : ∀ᵐ b ∂B.μ, c b = ⟪E.vec b i, F.vec b j⟫_ℂ)
    (hx : ∀ᵐ b ∂B.μ, x b = ⟪E.vec b i, field C k b (F.vec b j)⟫_ℂ) :
    x = d i • c := by
  apply Lp.ext
  filter_upwards [h.selfAdjoint, h, hc, hx, Lp.coeFn_smul (d i) c] with b hs he hcb hxb hr
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  rw [hr, Pi.smul_apply, hcb, hxb, ← hsym.apply_clm, he i,
    inner_smul_left, Complex.conj_ofReal, Complex.real_smul]

/-- On the right the operator acts directly on the second frame vector. -/
theorem Diagonal.right_entry (h : Diagonal C k F d)
    (hc : ∀ᵐ b ∂B.μ, c b = ⟪E.vec b i, F.vec b j⟫_ℂ)
    (hx : ∀ᵐ b ∂B.μ, x b = ⟪E.vec b i, field C k b (F.vec b j)⟫_ℂ) :
    x = d j • c := by
  apply Lp.ext
  filter_upwards [h, hc, hx, Lp.coeFn_smul (d j) c] with b he hcb hxb hr
  rw [hr, Pi.smul_apply, hcb, hxb, he j, inner_smul_right, Complex.real_smul]

end Entries

/-- Diagonalize the two fields independently. Both kernels and every cut
then use exactly the same matrix-entry map and overlap functions. -/
theorem combinedBases_of_overlaps {a : Axis C V} (hgram : GramFields a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hmat : HilbertSchmidtEntries C) (hover : FrameOverlaps C.D.sec) :
    CombinedBases a where
  entries f g hf hg hF hG := by
    have pf := hgram f hf
    have pg := hgram g hg
    obtain ⟨E, he, -⟩ := hs.diagonalize pf hF
    obtain ⟨F, hq, -⟩ := hs.diagonalize pg hG
    obtain ⟨σ⟩ : Nonempty (ℕ ≃ Slot × Slot) := nonempty_equiv_of_countable
    obtain ⟨Φ, parseval, hΦ⟩ := hmat E F σ
    choose c hc using fun j => hover E F (σ j).1 (σ j).2
    refine ⟨fun j => padded (C.spectrum (a.gram f)) (σ j).1,
      fun j => padded (C.spectrum (a.gram g)) (σ j).2,
      fun j => padded_mem _ _, fun j => padded_mem _ _, c, Φ, parseval, ?_, ?_, ?_, ?_⟩
    · exact fun j => he.left_entry (hc j) (hΦ _ j)
    · exact fun j => hq.right_entry (hc j) (hΦ _ j)
    · exact fun δ hδ j => (he.cut hcut pf hF hδ).left_entry (hc j) (hΦ _ j)
    · exact fun δ hδ j => (hq.cut hcut pg hG hδ).right_entry (hc j) (hΦ _ j)

/-- Discard the kernel slots and set the remaining zero spectral slots to
zero everywhere, even on exceptional fibres. -/
def positivePart {H : Type} [Zero H] (d : ℕ → ℝ) (e : Slot → H) (j : ℕ) : H :=
  if d j = 0 then 0 else e (j, true)

/-- On the full frame a cut either fixes a selected positive vector or
vanishes. Continuity gives the range inclusion on the entire fibre. -/
theorem cut_mem_closedSpan {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {e : Slot → H} {d : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    {P : H →L[ℂ] H} (hP : ∀ i, P (e i) = (mark δ (padded d i) : ℂ) • e i) (v : H) :
    P v ∈ (Submodule.span ℂ (Set.range fun j : {j // δ < d j} =>
      positivePart d e j)).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range fun j : {j // δ < d j} => positivePart d e j)
  have hspan : Submodule.span ℂ (Set.range e) ≤ S.comap P.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, flag⟩, rfl⟩
    change P (e (j, flag)) ∈ S
    rw [hP]
    cases flag with
    | false => simp [padded, mark, not_lt.mpr hδ.le]
    | true =>
      by_cases hj : δ < d j
      · simp only [padded, ite_true, mark, hj, Complex.ofReal_one, one_smul]
        exact Submodule.subset_span ⟨⟨j, hj⟩, ite_eq_right (hδ.trans hj).ne'⟩
      · simp [padded, mark, hj]
  have hc : IsClosed (P ⁻¹' closure (S : Set H)) := isClosed_closure.preimage P.continuous
  refine closure_minimal ?_ hc (hd v)
  exact fun _ hx => subset_closure (hspan hx)

theorem MeasurableFrame.norm_le_one {W : View B Y} (E : MeasurableFrame W) (i : Slot) :
    ∀ᵐ b ∂B.μ, ‖E.vec b i‖ ≤ 1 := by
  filter_upwards [E.orthonormal] with b hb
  by_cases h : E.vec b i = 0
  · simp [h]
  exact (hb.1 ⟨i, h⟩).le

/-- Polarization expresses the overlap as a base function of four measurable
section norms. The unit bound gives square integrability. -/
theorem frameOverlaps (W : View B Y) : FrameOverlaps W := by
  intro E F i j
  obtain ⟨u, hu⟩ := E.measurable i
  obtain ⟨v, hv⟩ := F.measurable j
  let r (z : ℂ) (b : B.Ω) : ℂ := (‖W.size (u + z • v) b‖ : ℂ) ^ 2
  have hr (z : ℂ) : Measurable (r z) :=
    (Complex.measurable_ofReal.comp (Lp.stronglyMeasurable (W.size (u + z • v))).measurable.norm).pow_const _
  let q (b : B.Ω) : ℂ :=
    (r 1 b - r (-1) b + (r (-RCLike.I) b - r RCLike.I b) * RCLike.I) / 4
  have hm : Measurable q :=
    (((hr 1).sub (hr (-1))).add
      (((hr (-RCLike.I)).sub (hr RCLike.I)).mul_const _)).div_const _
  have hz (z : ℂ) : ∀ᵐ b ∂B.μ, r z b = (‖E.vec b i + z • F.vec b j‖ : ℂ)^2 := by
    filter_upwards [hu, hv, W.part_add u (z • v), W.part_smul z v, W.part_size (u + z • v)]
      with b h₁ h₂ ha hs hn
    unfold r
    rw [← hn, ha, hs, h₁, h₂]
  have heq : ∀ᵐ b ∂B.μ, q b = ⟪E.vec b i, F.vec b j⟫_ℂ := by
    filter_upwards [hz 1, hz (-1), hz (-RCLike.I), hz RCLike.I] with b h₁ h₂ h₃ h₄
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h₁ h₂ h₃
    unfold q
    rw [h₁, h₂, h₃, h₄, inner_eq_sum_norm_sq_div_four]
    rfl
  have hq : MemLp q 2 B.μ := by
    refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [heq, E.norm_le_one i, F.norm_le_one j] with b he h₁ h₂
    rw [he]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₂)
  exact ⟨hq.toLp q, hq.coeFn_toLp.trans heq⟩

open ProbabilityTheory

/-- The scalar product of two sections disintegrates over the base. -/
theorem view_inner_integral (V : View B X.X) (hν : V.ν = X.law) (u v : X.X.H) :
    Integrable (fun b => ⟪V.part b u, V.part b v⟫_ℂ) B.μ ∧
      ⟪u, v⟫_ℂ = ∫ b, ⟪V.part b u, V.part b v⟫_ℂ ∂B.μ := by
  let κ : Kernel B.Ω X.X.Ω :=
    ⟨V.ν, by rw [hν]; exact Measure.measurable_of_measurable_coe _ X.measurable⟩
  have hx : (κ ∘ₖ Kernel.const Unit B.μ) () = X.X.μ := by
    change B.μ.bind V.ν = X.X.μ
    rw [hν]
    ext A hA
    rw [Measure.bind_apply hA (Measure.measurable_of_measurable_coe _ X.measurable).aemeasurable]
    simpa using (X.disintegration A Set.univ hA MeasurableSet.univ).symm
  have hi : Integrable (fun x => ⟪u x, v x⟫_ℂ) ((κ ∘ₖ Kernel.const Unit B.μ) ()) := by
    rw [hx]
    exact L2.integrable_inner u v
  have he : (fun b => ∫ x, ⟪u x, v x⟫_ℂ ∂κ b) =ᵐ[B.μ]
      fun b => ⟪V.part b u, V.part b v⟫_ℂ := by
    filter_upwards [V.represent u, V.represent v] with b hu hv
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu, hv] with x h₁ h₂
    rw [h₁, h₂]
  refine ⟨hi.integral_comp.congr he, ?_⟩
  rw [L2.inner_def, ← integral_congr_ae he]
  have h := Kernel.integral_comp hi
  rw [hx] at h
  exact h

theorem inner_integral (C : Coordinate X) (u v : X.X.H) :
    Integrable (fun b => ⟪C.D.sec.part b u, C.D.sec.part b v⟫_ℂ) B.μ ∧
      ⟪u, v⟫_ℂ = ∫ b, ⟪C.D.sec.part b u, C.D.sec.part b v⟫_ℂ ∂B.μ :=
  view_inner_integral C.D.sec C.D.sec_law u v

/-- A kernel with a zero-one diagonal is a projection. The two boundedness
assumptions let us use faithfulness of the global representation. -/
theorem Diagonal.projection {P : C.K} {E : MeasurableFrame C.D.sec}
    {d : Slot → ℝ} {δ : ℝ} (h : Diagonal C P E (fun i => mark δ (d i)))
    (hp : BoundedField C.D.hs P) (ha : BoundedField C.D.hs (C.D.adj P)) :
    C.D.adj P = P ∧ C.D.right P P = P := by
  have act := C.ops.singular.realise.choose_spec.2.2 P hp
  constructor
  · apply C.ops.faith _ _ ha hp
    rw [C.ops.adj_op _ hp]
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (inner_integral C u (C.D.op P v)).2,
      (inner_integral C (C.D.op P u) v).2]
    apply integral_congr_ae
    filter_upwards [act u, act v, h.selfAdjoint] with b hu hv hs
    rw [hu, hv, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm]
  · apply C.ops.faith _ _ (C.ops.prod_bound P P hp hp) hp
    rw [(C.ops.mul _ _ hp hp).2]
    apply ContinuousLinearMap.ext
    intro u
    change C.D.op P (C.D.op P u) = C.D.op P u
    apply ext_inner_right ℂ
    intro v
    rw [(inner_integral C _ v).2, (inner_integral C (C.D.op P u) v).2]
    apply integral_congr_ae
    filter_upwards [act u, act (C.D.op P u), E.total, h] with b hu hv hd he
    let T := field C P b
    have hid : T.comp T = T := by
      apply ContinuousLinearMap.ext_on hd
      rintro _ ⟨i, rfl⟩
      change field C P b (field C P b (E.vec b i)) = field C P b (E.vec b i)
      rw [he i, map_smul, he i]
      by_cases hi : δ < d i <;> simp [mark, hi]
    rw [hv, hu]
    exact congrArg (fun A : Fibre C.D.sec b →L[ℂ] Fibre C.D.sec b =>
      ⟪A (C.D.sec.part b u), C.D.sec.part b v⟫_ℂ) hid

/-- One diagonalization suffices for all cut ranges. This does not use the
Hilbert–Schmidt entry map or the scalar products of two frames. -/
theorem spectralBasis_of_gramFields {a : Axis C V} (hgram : GramFields a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hb : BoundedCuts C a.cut) :
    SpectralBasis a := by
  intro f hf hom
  have pf := hgram f hf
  obtain ⟨E, he, hn⟩ := hs.diagonalize pf hom
  let d := C.spectrum (a.gram f)
  refine ⟨fun b => positivePart d (E.vec b), ?_, ?_, ?_⟩
  · exact fun _ _ hz => ite_eq_left hz
  · filter_upwards [he, hn] with b hb hne
    intro j hj
    rw [positivePart, ite_eq_right hj]
    exact ⟨Module.End.mem_eigenspace_iff.mpr (hb (j, true)), hne j hj⟩
  · intro δ hδ
    obtain ⟨bp, ba⟩ := hb _ pf hom δ hδ
    obtain ⟨ap, ip⟩ := (he.cut hcut pf hom hδ).projection bp ba
    refine ⟨bp, ap, ip, ?_⟩
    intro u
    filter_upwards [E.total, he.cut hcut pf hom hδ,
      C.ops.singular.realise.choose_spec.2.2 _ bp u] with b hd hp hu
    rw [hu]
    exact cut_mem_closedSpan hδ hd hp (C.D.sec.part b u)

theorem combinedBases_of_gramFields {a : Axis C V} (hgram : GramFields a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hmat : HilbertSchmidtEntries C) : CombinedBases a :=
  combinedBases_of_overlaps hgram hs hcut hmat (frameOverlaps _)

section Localization

/-- Fibrewise restriction to a measurable base set. -/
def Restricts (W : View B Y) (S : Set B.Ω) (u w : Y.H) : Prop :=
  ∀ᵐ b ∂B.μ, (b ∈ S → W.part b w = W.part b u) ∧ (b ∉ S → W.part b w = 0)

private theorem parts_on_set (V : View B X.X) (hν : V.ν = X.law) {S : Set B.Ω} (hS : MeasurableSet S)
    {u v : X.X.H} (h : u =ᵐ[X.X.μ.restrict (X.base.π ⁻¹' S)] v) :
    ∀ᵐ b ∂B.μ, b ∈ S → V.part b u = V.part b v := by
  have hm : Measurable V.ν := by
    rw [hν]
    exact Measure.measurable_of_measurable_coe _ X.measurable
  have hx : (B.μ.restrict S).bind V.ν = X.X.μ.restrict (X.base.π ⁻¹' S) := by
    ext A hA
    rw [Measure.bind_apply hA hm.aemeasurable, Measure.restrict_apply hA,
      X.disintegration A S hA hS, hν]
  rw [← hx] at h
  apply (ae_restrict_iff' hS).mp
  filter_upwards [ae_restrict_of_ae (V.represent u),
    ae_restrict_of_ae (V.represent v),
    Measure.ae_ae_of_ae_bind hm.aemeasurable h] with b hu hv he
  exact Lp.ext ((hu.trans he).trans hv.symm)

/-- Restrict a global section by the pullback of the base indicator.
The rectangle identity suffices to identify both pieces. -/
theorem exists_view_restriction (V : View B X.X) (hν : V.ν = X.law) {S : Set B.Ω} (hS : MeasurableSet S)
    (u : X.X.H) : ∃ w, Restricts V S u w := by
  have hm := X.base.law.measurable hS
  have hi := (Lp.memLp u).indicator hm.nullMeasurableSet
  let w : X.X.H := hi.toLp _
  have hon : w =ᵐ[X.X.μ.restrict (X.base.π ⁻¹' S)] u := by
    filter_upwards [ae_restrict_of_ae hi.coeFn_toLp, ae_restrict_mem hm] with x hx hs
    exact hx.trans (Set.indicator_of_mem hs _)
  have hoff : w =ᵐ[X.X.μ.restrict (X.base.π ⁻¹' Sᶜ)] (0 : X.X.H) := by
    filter_upwards [ae_restrict_of_ae hi.coeFn_toLp, ae_restrict_mem hm.compl,
      ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 X.X.μ)] with x hx hs h0
    exact (hx.trans (Set.indicator_of_notMem (show x ∉ X.base.π ⁻¹' S from hs) _)).trans h0.symm
  refine ⟨w, ?_⟩
  filter_upwards [parts_on_set V hν hS hon, parts_on_set V hν hS.compl hoff,
    V.part_smul 0 u] with b h₁ h₂ hz
  exact ⟨h₁, fun hb => (h₂ hb).trans (by simpa using hz)⟩

theorem exists_restriction (C : Coordinate X) {S : Set B.Ω} (hS : MeasurableSet S)
    (u : X.X.H) : ∃ w, Restricts C.D.sec S u w :=
  exists_view_restriction C.D.sec C.D.sec_law hS u

variable {S : Set B.Ω} {u v w z : X.X.H} {k : C.K}

theorem Restricts.op (hu : Restricts C.D.sec S u w) (hk : BoundedField C.D.hs k) :
    Restricts C.D.sec S (C.D.op k u) (C.D.op k w) := by
  have ha := C.ops.singular.realise.choose_spec.2.2 k hk
  filter_upwards [hu, ha u, ha w] with b hb h₁ h₂
  exact ⟨fun hs => by rw [h₂, h₁, hb.1 hs], fun hs => by rw [h₂, hb.2 hs, map_zero]⟩

theorem Restricts.inner (hu : Restricts C.D.sec S u w) (hv : Restricts C.D.sec S v z)
    (hS : MeasurableSet S) :
    (∫ b in S, ⟪C.D.sec.part b u, C.D.sec.part b v⟫_ℂ ∂B.μ) = ⟪w, z⟫_ℂ := by
  rw [← integral_indicator hS, (inner_integral C w z).2]
  apply integral_congr_ae
  filter_upwards [hu, hv] with b h₁ h₂
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb, h₁.1 hb, h₂.1 hb]
  · rw [Set.indicator_of_notMem hb, h₁.2 hb, inner_zero_left]

/-- Symmetry on the direct integral gives the same identity on each test
pair of sections in almost every fibre. -/
theorem symmetry_on_sections (hk : BoundedField C.D.hs k)
    (hs : (C.D.op k).toLinearMap.IsSymmetric) (u v : X.X.H) :
    ∀ᵐ b ∂B.μ, ⟪field C k b (C.D.sec.part b u), C.D.sec.part b v⟫_ℂ =
      ⟪C.D.sec.part b u, field C k b (C.D.sec.part b v)⟫_ℂ := by
  have he : (fun b => ⟪C.D.sec.part b (C.D.op k u), C.D.sec.part b v⟫_ℂ) =ᵐ[B.μ]
      fun b => ⟪C.D.sec.part b u, C.D.sec.part b (C.D.op k v)⟫_ℂ := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (inner_integral C (C.D.op k u) v).1.integrableOn)
      (fun _ _ _ => (inner_integral C u (C.D.op k v)).1.integrableOn)
    intro s hS _
    obtain ⟨w, hw⟩ := exists_restriction C hS u
    obtain ⟨z, hz⟩ := exists_restriction C hS v
    rw [(hw.op hk).inner hz hS, hw.inner (hz.op hk) hS, hs.apply_clm]
  have ha := C.ops.singular.realise.choose_spec.2.2 k hk
  filter_upwards [he, ha u, ha v] with b hb hu hv
  rwa [hu, hv] at hb

/-- Localize the nonnegative quadratic form on each section. -/
theorem positivity_on_sections (hk : BoundedField C.D.hs k)
    (hp : ∀ u, 0 ≤ RCLike.re ⟪u, C.D.op k u⟫_ℂ) (u : X.X.H) :
    ∀ᵐ b ∂B.μ, 0 ≤ RCLike.re ⟪C.D.sec.part b u, field C k b (C.D.sec.part b u)⟫_ℂ := by
  have hi := (inner_integral C u (C.D.op k u)).1
  have he : ∀ᵐ b ∂B.μ,
      0 ≤ RCLike.re ⟪C.D.sec.part b u, C.D.sec.part b (C.D.op k u)⟫_ℂ := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hi.re
    intro s hS _
    obtain ⟨w, hw⟩ := exists_restriction C hS u
    rw [integral_re hi.integrableOn, hw.inner (hw.op hk) hS]
    exact hp w
  filter_upwards [he, C.ops.singular.realise.choose_spec.2.2 k hk u] with b hb hu
  rwa [hu] at hb

end Localization

/-- Compactness of the Hilbert–Schmidt operator of a bounded kernel. -/
def CompactFields (C : Coordinate X) : Prop :=
  ∀ k, BoundedField C.D.hs k → ∀ᵐ b ∂B.μ, IsCompactOperator (field C k b)

/-- Countably many section tests suffice for positivity and symmetry on
the whole fibre. No pointwise identity for uncountably many sections is used. -/
theorem positiveField_of_global {k : C.K} (hk : BoundedField C.D.hs k)
    (hc : ∀ᵐ b ∂B.μ, IsCompactOperator (field C k b))
    (hs : (C.D.op k).toLinearMap.IsSymmetric)
    (hp : ∀ u, 0 ≤ RCLike.re ⟪u, C.D.op k u⟫_ℂ) : PositiveField C k := by
  obtain ⟨f, hd⟩ := C.D.sec.dense_parts C.D.sec_law
  have htest := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    symmetry_on_sections hk hs (f i) (f j)
  have htest' := ae_all_iff.mpr fun i => positivity_on_sections hk hp (f i)
  refine ⟨hk, ?_⟩
  filter_upwards [hc, hd, htest, htest'] with b hb hden hsym hpos
  let T := field C k b
  refine ⟨?_, ?_, hb⟩
  · intro x y
    refine hden.induction_on₂ (p := fun x y => ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) ?_ hsym x y
    exact isClosed_eq ((T.continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner (T.continuous.comp continuous_snd))
  · intro x
    refine hden.induction_on (p := fun v => 0 ≤ (⟪v, T v⟫_ℂ).re) x ?_ hpos
    exact isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner T.continuous))

/-- The global flattening identity already implies fibrewise positivity. -/
theorem gramFields {a : Axis C V} (hf : Flattening a) (hc : CompactFields C) :
    GramFields a := by
  intro f h
  obtain ⟨E, _, _, _, _, F, hcross, -⟩ := hf
  obtain ⟨hk, hop⟩ := hcross f f h h
  unfold Axis.gram
  apply positiveField_of_global hk (hc _ hk)
  · rw [hop, ← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
      ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · intro u
    rw [hop, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- The two-basis formula from a single-field theorem and the usual
Hilbert–Schmidt coordinates. Only the eigenvector rule is needed for cuts. -/
theorem combinedBases_of_compact {a : Axis C V} (hf : Flattening a) (hc : CompactFields C)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hmat : HilbertSchmidtEntries C) : CombinedBases a :=
  combinedBases_of_gramFields (gramFields hf hc) hs hcut hmat

/-- The one-basis result does not require Hilbert–Schmidt coordinates. -/
theorem spectralBasis_of_compact {a : Axis C V} (hf : Flattening a) (hc : CompactFields C)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hb : BoundedCuts C a.cut) : SpectralBasis a :=
  spectralBasis_of_gramFields (gramFields hf hc) hs hcut hb

section Compactness

/-- Square summability on an orthonormal basis makes the operator an
operator-norm limit of finite sums of rank-one operators. -/
theorem compact_of_summable_columns {H I : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis I ℂ H)
    (T : H →L[ℂ] H) (ht : Summable (fun i => ‖T (e i)‖ ^ 2)) :
    IsCompactOperator T := by
  classical
  let R (i : I) := (innerSL ℂ (e i)).smulRight (T (e i))
  have hb (s : Finset I) : ‖∑ i ∈ s, R i‖ ≤ Real.sqrt (∑ i ∈ s, ‖T (e i)‖^2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hsum : (∑ i ∈ s, R i) x = ∑ i ∈ s, R i x :=
      map_sum (ContinuousLinearMap.apply ℂ H x) R s
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    simp only [R, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖⟪e i, x⟫_ℂ‖)
      (fun i => ‖T (e i)‖)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (e.orthonormal.sum_inner_products_le x)).trans_eq
        (Real.sqrt_sq (norm_nonneg x))) (Real.sqrt_nonneg _)
  have hR : Summable R := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp ht (ε^2) (by positivity)
    refine ⟨s, fun t hts => (hb t).trans_lt ((Real.sqrt_lt' hε).mpr ?_)⟩
    exact (le_abs_self _).trans_lt (hs t hts)
  have hsum : HasSum R T := by
    convert hR.hasSum using 1
    apply ContinuousLinearMap.ext
    intro x
    have he : HasSum (fun i => R i x) (T x) := by
      have h := T.hasSum (e.hasSum_repr x)
      simpa only [HilbertBasis.repr_apply_apply, map_smul, R, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply] using h
    exact he.unique ((ContinuousLinearMap.apply ℂ H x).hasSum hR.hasSum)
  have hfinite (s : Finset I) : IsCompactOperator (∑ i ∈ s, R i : H →L[ℂ] H) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hr : IsCompactOperator (R i) :=
        (isCompactOperator_id.comp_clm (innerSL ℂ (e i))).clm_comp
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (T (e i)))
      exact hr.add ih
  have closed : IsClosed {A : H →L[ℂ] H | IsCompactOperator A} :=
    isClosed_setOfPred_isCompactOperator
  exact closed.mem_of_tendsto hsum (Eventually.of_forall hfinite)

open scoped ENNReal in
/-- A square summable sequence of base L² functions is square summable
pointwise off a single null set. -/
theorem ae_summable_entries {x : ℕ → B.H}
    (hx : Summable (fun j => ‖x j‖ ^ 2)) :
    ∀ᵐ b ∂B.μ, Summable (fun j => ‖x j b‖^2) := by
  let f (j : ℕ) (b : B.Ω) := ENNReal.ofReal (‖x j b‖^2)
  have hm (j) : Measurable (f j) :=
    ((Lp.stronglyMeasurable (x j)).measurable.norm.pow_const _).ennreal_ofReal
  have hint (j) : (∫⁻ b, f j b ∂B.μ) = ENNReal.ofReal (‖x j‖^2) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (x j) (x j)
    have h := integral_re hi
    rw [← L2.inner_def, inner_self_eq_norm_sq] at h
    have hi' := hi.re
    simp only [inner_self_eq_norm_sq] at h hi'
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _), h]
  have hfin : (∫⁻ b, ∑' j, f j b ∂B.μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    simp_rw [hint]
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' j, ‖x j‖^2)))
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hx.sum_le_tsum s (fun i _ => sq_nonneg _))
  have htm : Measurable (fun b => ∑' j, f j b) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun i _ => hm i
  filter_upwards [ae_lt_top htm hfin] with b hb
  simpa only [f, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hb.ne

/-- Remove the padding before applying Hilbert basis Parseval to the columns. -/
theorem compact_of_entries {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {e : Slot → H}
    (ho : Orthonormal ℂ (fun i : {i // e i ≠ 0} => e i))
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H)) (T : H →L[ℂ] H)
    (σ : ℕ ≃ Slot × Slot)
    (ht : Summable (fun n => ‖⟪e (σ n).1, T (e (σ n).2)⟫_ℂ‖^2)) :
    IsCompactOperator T := by
  let I := {i // e i ≠ 0}
  let v : I → H := fun i => e i
  have hle : Submodule.span ℂ (Set.range e) ≤ Submodule.span ℂ (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : e i = 0
    · rw [hi]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure :=
    fun x _ => Submodule.topologicalClosure_mono hle (hd x)
  let basis := HilbertBasis.mk ho hsp
  have he : (basis : I → H) = v := HilbertBasis.coe_mk ho hsp
  let g : I × I → ℕ := fun p => σ.symm (p.2.val, p.1.val)
  have hg : Function.Injective g := by
    intro p q h
    have h' := σ.symm.injective h
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h')) (Subtype.ext (congrArg Prod.fst h'))
  have hm : Summable (fun p : I × I => ‖⟪basis p.2, T (basis p.1)⟫_ℂ‖^2) := by
    simpa only [Function.comp_def, g, σ.apply_symm_apply, he, v] using ht.comp_injective hg
  apply compact_of_summable_columns basis
  exact hm.prod.congr fun i => basis.tsum_norm_inner_sq (T (basis i))

/-- Applying the single-field theorem to the zero operator supplies a fixed
measurable frame without knowing compactness of any other field. -/
theorem SingleFieldSpectralTheorem.frame {W : View B Y}
    (h : SingleFieldSpectralTheorem W) : Nonempty (MeasurableFrame W) := by
  have hzero (u : Y.H) : ∃ v : Y.H, ∀ᵐ b ∂B.μ, W.part b v =
      (0 : Fibre W b →L[ℂ] Fibre W b) (W.part b u) := by
    refine ⟨0, ?_⟩
    simpa using W.part_smul 0 u
  have hp (b : B.Ω) : PositiveCompact (0 : Fibre W b →L[ℂ] Fibre W b) := by
    refine ⟨?_, ?_, isCompactOperator_zero⟩
    · intro x y
      simp
    · intro x
      simp
  obtain ⟨E, -⟩ := h (fun _ => 0) hzero (Eventually.of_forall hp)
  exact ⟨E⟩

/-- Matrix Parseval for one frame already implies almost-everywhere
compactness for every square-integrable kernel. -/
theorem HilbertSchmidtEntries.compact (h : HilbertSchmidtEntries C)
    (E : MeasurableFrame C.D.sec) (k : C.K) :
    ∀ᵐ b ∂B.μ, IsCompactOperator (field C k b) := by
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ Slot × Slot) := nonempty_equiv_of_countable
  obtain ⟨Φ, parseval, hΦ⟩ := h E E σ
  filter_upwards [E.orthonormal, E.total, ae_all_iff.mpr (hΦ k),
    ae_summable_entries (parseval k).summable] with b ho hd he hb
  apply compact_of_entries ho hd (field C k b) σ
  simpa only [he] using hb

theorem HilbertSchmidtEntries.compactFields (h : HilbertSchmidtEntries C)
    (hs : SingleFieldSpectralTheorem C.D.sec) : CompactFields C := by
  obtain ⟨E⟩ := hs.frame
  exact fun k _ => h.compact E k

end Compactness

/-- Independent diagonalizations in the same first-coordinate fibres.
The spectral theorem is applied to one field at a time. All overlap
functions and the compactness of kernel fields follow from the inputs. -/
theorem combinedBases {a : Axis C V} (hf : Flattening a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hmat : HilbertSchmidtEntries C) : CombinedBases a :=
  combinedBases_of_compact hf (hmat.compactFields hs) hs hcut hmat

/-- The same inputs give the positive spectral basis once the cut kernel
and its adjoint are known to be bounded fields. -/
theorem spectralBasis {a : Axis C V} (hf : Flattening a)
    (hs : SingleFieldSpectralTheorem C.D.sec) (hcut : CutAction C a.cut)
    (hmat : HilbertSchmidtEntries C) (hb : BoundedCuts C a.cut) :
    SpectralBasis a :=
  spectralBasis_of_compact hf (hmat.compactFields hs) hs hcut hb

end GeneralSpectral

end RigidProducts
