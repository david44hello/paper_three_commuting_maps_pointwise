-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Proofs.Theorem1_1
public import ThreeCommuting.Proofs.BirkhoffApprox
public import ThreeCommuting.Proofs.Section3Separate
public import ThreeCommuting.Proofs.Section4Rigid
public import ThreeCommuting.Proofs.Section4Main
public import ThreeCommuting.Proofs.Section4Upgrade
public import ThreeCommuting.Proofs.Section5Weights
public import ThreeCommuting.Proofs.Section6Iterate
public import ThreeCommuting.Proofs.Section8Sparse
public import ThreeCommuting.Proofs.Section8Integral
public import ThreeCommuting.Proofs.Section9NoiseHit
public import ThreeCommuting.Proofs.Section30Assemble
public import ThreeCommuting.Proofs.Section30Schedule
public import ThreeCommuting.Paper.Examples

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace

namespace ThreeCommuting.Paper

/-! ### Paper 332-EE (v1, edition 1637) — Formalized Statements & Theorem Index

Every declaration below corresponds to a numbered theorem, lemma, or corollary in
*The Linear Furstenberg–Bergelson–Leibman (2002) Conjecture Holds for Three Commuting
Maps with One Structured Function* (Dave Goel, Zenodo 25867325, commit `b0f3fb2f`).

All proofs depend strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` — ZERO custom `axiom`s and ZERO `sorry`s.
Published external results of other authors are passed as explicit typed hypotheses
(`Section3PublishedInputs`, `Section5PublishedInputs`). Internal Part B combinatorial
milestones of Sections 8–29 (Inputs 1–4 of Section 30, Lemma 8.1, and the selected-law
compactness bridge) are likewise passed as explicit typed hypotheses and documented
transparently as open internal steps in `WHAT_TO_READ.md` and `AUDIT.md`. -/

/-- **Theorem 1.1 (`sc:ergodic`, p. 2)**: Pointwise a.e. convergence of triple ergodic
averages for three commuting invertible measure-preserving maps on an arbitrary
probability space when `h ∘ A = h ∘ B` and `h ∘ C = h ∘ A ∘ B` almost everywhere,
proved unconditionally from Theorem 1.2 (`FiniteJumpEstimate`). -/
theorem theorem_1_1 (T : CommutingTriple) (hfin : FiniteJumpEstimate)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hAB_eq : ∀ᵐ x ∂T.μ, h (T.A x) = h (T.B x))
    (hC_eq : ∀ᵐ x ∂T.μ, h (T.C x) = h (T.A (T.B x))) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T f g h N x) :=
  theorem_1_1_from_finite T hfin hf hg hh hAB_eq hC_eq

/-- **Theorem 1.2 (`sc:finite`, p. 3) via Section 30 (`sc:assemble`, pp. 74–76)**:
Uniform truncated jump estimate `lim_{m → ∞} sup_{H, Q, U, V, b} (m |Q|)⁻¹ ∑ min(m, J_δ) = 0`,
proved from the four internal Part B inputs (`AssembleInputs`) and the stage approximation
tail bound. -/
theorem theorem_1_2 (inp : AssembleInputs)
    (hstage_approx : ∀ δ : ℝ, 0 < δ →
      ∃ (q : ℕ → ℝ) (B L : ℕ → ℝ),
        Tendsto q atTop (𝓝 0) ∧
        ∀ (J : ℕ) (H : ℕ), 0 < H →
          ∀ (x₀ y₀ : ℤ) (U V : ℤ → ℤ → ℂ) (b : ℤ → ℂ),
            UnitBounded2 U → UnitBounded2 V → UnitBounded1 b →
            ∃ (p : ℤ → ℂ) (Exc : Finset (ℤ × ℤ)),
              inp.IsPredictor (B J) (L J) p ∧
              Exc ⊆ IntSquare H x₀ y₀ ∧
              ((Exc.card : ℝ) / ((IntSquare H x₀ y₀).card : ℝ) ≤ q J) ∧
              ∀ pt ∈ IntSquare H x₀ y₀, pt ∉ Exc →
                ∀ N : ℕ, 1 ≤ N → N ≤ H →
                  ‖triAvg U V b N pt.1 pt.2 - triAvg U V p N pt.1 pt.2‖ ≤ δ / 4) :
    FiniteJumpEstimate :=
  section30_limit_from_stage_approx inp hstage_approx

/-- **Theorem 1.3 (`in:separate`, p. 4)**: Simultaneous nilsequence pointwise convergence
for three commuting maps on a standard probability space when `h` is measurable for the
maximal `C`-distal extension `ℳ` of `𝒴 ∨ ⋁_{r ≥ 1} 𝒵_{AC⁻¹, BC⁻¹, C^{[r]}}`. -/
theorem theorem_1_3 (hfin : FiniteJumpEstimate) (hpub : Section3PublishedInputs)
    (T : CommutingStandardTriple) {f g h : T.X → ℂ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hh : BoundedMeasurable h)
    (hh_meas : Measurable[maxDistalExt T.μ T.C
      (jointPurePointFactor T.μ T.mapD T.mapE ⊔
        directionalBoxFactor T.μ T.A T.B T.C)] h) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.toTriple w f g h N x) :=
  ThreeCommuting.theorem_1_3 hfin hpub T hf hg hh hh_meas

/-- **Theorem 1.4 (`in:rigid`, p. 4)**: Simultaneous nilsequence pointwise convergence
when `A` is mildly mixing and `h` is bounded and rigid for `C`, deduced from Theorem 5.1
(`wr:main`) on the one-point factor. -/
theorem theorem_1_4 (hpub5 : Section5PublishedInputs)
    (T : CommutingStandardTriple)
    (hmild : RigidProducts.Mild T.sysA)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) (hrig : IsRigidFn T.μ T.C h)
    (hdecomp_D : ∃ f_D f₀ : T.X → ℂ,
      BoundedMeasurable f_D ∧ BoundedMeasurable f₀ ∧
      Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] f_D ∧
      (∀ u : T.X → ℂ, BoundedMeasurable u →
        Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] u →
        ∫ x, f₀ x * star (u x) ∂T.μ = 0) ∧
      (∀ᵐ x ∂T.μ, f x = f_D x + f₀ x))
    (hsel : SelectedLawCubeVanishing T Unit (Measure.dirac ())
      (fun _ => ()) (MeasurableEquiv.refl Unit) (fun _ => T.μ) h) :
    ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) :=
  ThreeCommuting.theorem_1_4 hpub5 T hmild hf hg hh hrig hdecomp_D hsel

/-- **Theorem 3.1 (`sb:main`, p. 7)**: Simultaneous nilsequence pointwise convergence
for arbitrary bounded `f, g` and `q ≥ 1` further commuting maps `S_1, ..., S_q` with
each `h_i` in its own maximal `S_i`-distal extension `ℳ_i` of `𝒴_i ∨ 𝒞_i`. -/
theorem theorem_3_1 (hfin : FiniteJumpEstimate) (hpub : Section3PublishedInputs)
    {q : ℕ} (M : CommutingMultiSystem q) (f g : M.X → ℂ) (h : Fin q → M.X → ℂ)
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : ∀ i, BoundedMeasurable (h i) ∧
      Measurable[maxDistalExt M.μ (M.S i)
        (jointPurePointFactor M.μ M.mapD (M.mapE i) ⊔
          directionalBoxFactor M.μ M.A M.B (M.S i))] (h i)) :
    ∀ᵐ x ∂M.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedMultiAvg M.A M.B M.S w f g h N x) :=
  ThreeCommuting.theorem_3_1 hfin hpub M f g h hf hg hh

/-- **Lemma 3.2 (`sb:weighted`, p. 7)**: Simultaneous nilsequence pointwise convergence
at third map `T = AB` for bounded `h` in the `L¹`-closure of bounded `D`-eigenfunctions. -/
theorem lemma_3_2 (T : CommutingStandardTriple) (hfin : FiniteJumpEstimate)
    (hpub : Section3PublishedInputs)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hspan : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → T.X → ℂ) (a : Fin m → ℂ),
      (∀ i, BoundedMeasurable (u i) ∧ ‖a i‖ = 1 ∧ ∀ x, u i (T.mapD x) = a i * u i x) ∧
      ∫ x, ‖h x - ∑ i, c i * u i x‖ ∂T.μ ≤ ε) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h N x) :=
  ThreeCommuting.lemma_3_2 T hfin hpub hf hg hh hspan

/-- **Theorem 4.1 (`rf:main`, p. 10)**: Pointwise convergence for returns above a joint
pure point factor when `A` is mildly mixing (paired with 332-P Lemma 4 via
`theorem_4_1_returning_projection_of_332P` and the commuting unitary lift
`unitaryMatrixLift_comm`). -/
theorem theorem_4_1 (T : CommutingStandardTriple)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : T.X → Y) (S : Y ≃ᵐ Y) (μ_y : Y → Measure T.X)
    (hmild : RigidProducts.Mild T.sysA)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hret : ConditionalReturnData T Y ν π S μ_y h)
    (hdecomp_K : ∃ f_K f₀ : T.X → ℂ,
      BoundedMeasurable f_K ∧ BoundedMeasurable f₀ ∧
      (∀ᵐ x ∂T.μ, f x = f_K x + f₀ x) ∧
      (∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f_K g h N x)) ∧
      (∀ᵐ x ∂T.μ, Tendsto (fun N => tripleAvg T.toTriple f₀ g h N x) atTop (𝓝 0))) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x) :=
  ThreeCommuting.theorem_4_1 T Y ν π S μ_y hmild hf hg hh hret hdecomp_K

/-- **Lemma 4.3 (`rf:rigid`, p. 11)**: Almost every conditional projection `F_y` lies in
the closed linear span of rigid vectors of `U` on a separable Hilbert space `H`
(100% pure Mathlib tightness + compactness + unitarity proof, zero external axioms). -/
theorem lemma_4_3 {Y H : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (U : H ≃ₗᵢ[ℂ] H) (S : Y ≃ᵐ Y) (F : Y → H) (hF : Measurable F)
    (hF_bdd : ∃ M : ℝ, ∀ y, ‖F y‖ ≤ M)
    (times : ℕ → Y → ℝ → ℕ)
    (htimes_meas : ∀ j, Measurable (fun p : Y × ℝ => times j p.1 p.2))
    (htimes_inf : ∀ M : ℕ,
      Tendsto (fun j =>
        (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
          { p : Y × ℝ | times j p.1 p.2 ≤ M }) atTop (𝓝 0))
    (htimes_law : ∀ j,
      (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : Y × ℝ => S^[times j p.1 p.2] p.1) = ν)
    (hlist : ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (hm : 0 < m) (G : Fin m → Y → H),
        (∀ i, Measurable (G i) ∧ ∃ M : ℝ, ∀ y, ‖G i y‖ ≤ M) ∧
        ∀ j : ℕ,
          ∫ p : Y × ℝ,
            (Finset.univ.image (fun i : Fin m =>
              ‖(U ^ times j p.1 p.2) (F (S^[times j p.1 p.2] p.1)) - G i p.1‖ ^ 2)).min'
              (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
            ∂(ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) < ε ^ 2) :
    ∀ᵐ y ∂ν, F y ∈ rigidClosedSpan U :=
  lemma_4_3_rigid U S F hF hF_bdd times htimes_meas htimes_inf htimes_law hlist

/-- **Theorem 5.1 (`wr:main`, p. 14)**: Simultaneous nilsequence weights at sparse returns
via the invariant-indicator argument `E_{r, H₀}` and `RigidProducts.theorem2` (332-P). -/
theorem theorem_5_1 (hpub5 : Section5PublishedInputs)
    (T : CommutingStandardTriple)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : T.X → Y) (S : Y ≃ᵐ Y) (μ_y : Y → Measure T.X)
    (hmild : RigidProducts.Mild T.sysA)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hret : ConditionalReturnData T Y ν π S μ_y h)
    (hdecomp_D : ∃ f_D f₀ : T.X → ℂ,
      BoundedMeasurable f_D ∧ BoundedMeasurable f₀ ∧
      Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] f_D ∧
      (∀ u : T.X → ℂ, BoundedMeasurable u →
        Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] u →
        ∫ x, f₀ x * star (u x) ∂T.μ = 0) ∧
      (∀ᵐ x ∂T.μ, f x = f_D x + f₀ x))
    (hsel : SelectedLawCubeVanishing T Y ν π S μ_y h) :
    ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) :=
  ThreeCommuting.theorem_5_1 hpub5 T Y ν π S μ_y hmild hf hg hh hret hdecomp_D hsel

/-- **Theorem 6.1 (`ir:main`, p. 16)**: Transfinite ordinal induction along a countable
ordinal factor tower `(Y_ξ)_{0 ≤ ξ ≤ κ}`, upgrading to simultaneous nilsequence weights
on `ℱ = Y_κ`. -/
theorem theorem_6_1 (hpub : Section3PublishedInputs)
    (T : CommutingStandardTriple)
    (κ : Ordinal.{0}) (Y : Ordinal.{0} → MeasurableSpace T.X)
    (hY_le : ∀ ξ ≤ κ, Y ξ ≤ T.meas)
    (hF_inv :
      let eA := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.A
      let eB := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.B
      let eC := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.C
      ∀ s, MeasurableSet[Y κ] s →
        MeasurableSet[Y κ] (eA ⁻¹' s) ∧ MeasurableSet[Y κ] (eA.symm ⁻¹' s) ∧
        MeasurableSet[Y κ] (eB ⁻¹' s) ∧ MeasurableSet[Y κ] (eB.symm ⁻¹' s) ∧
        MeasurableSet[Y κ] (eC ⁻¹' s) ∧ MeasurableSet[Y κ] (eC.symm ⁻¹' s))
    (hbase : ∀ (f g h : T.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
      Measurable[Y 0] h →
      ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x))
    (hsucc : ∀ ξ < κ,
      (∀ (f g h : T.X → ℂ),
        BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
        Measurable[Y ξ] h →
        ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x)) →
      ∀ (f g h : T.X → ℂ),
        BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
        Measurable[Y (Order.succ ξ)] h →
        ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x))
    (hlim : ∀ (η : Ordinal.{0}), η ≤ κ → Order.IsSuccLimit η →
      ∀ (h : T.X → ℂ), BoundedMeasurable h → Measurable[Y η] h →
        ∀ ε : ℝ, 0 < ε → ∃ ξ < η, ∃ h' : T.X → ℂ,
          BoundedMeasurable h' ∧ Measurable[Y ξ] h' ∧
          ∫ x, ‖h x - h' x‖ ∂T.μ ≤ ε)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) (hh_F : Measurable[Y κ] h) :
    ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) :=
  ThreeCommuting.theorem_6_1 hpub T κ Y hY_le hF_inv hbase hsucc hlim hf hg hh hh_F

/-- **Lemma 8.2 (`sc:cutoff`, p. 20), exact moment-cancellation & compact support**:
The third primitive `cutoffF0 r` vanishes outside `[-1/r, 1/r]` and satisfies
`|cutoffF0 r t| ≤ 6 / r` on `[-1/r, 1/r]` (yielding `‖F₀‖₁ ≤ 12 D²` and weighted
variation `O(ε^{-9})`). -/
theorem lemma_8_2_compact_support_and_bound (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    (∀ t : ℝ, 1 / r < |t| → cutoffF0 r t = 0) ∧
    (∀ t : ℝ, |t| ≤ 1 / r → |cutoffF0 r t| ≤ 6 / r) :=
  ⟨fun t ht => cutoffF0_eq_zero_of_abs_gt r t hr hr1 ht,
   fun t ht => cutoffF0_abs_le r t hr hr1 ht⟩

/-- **Corollary 8.3 (`sc:sparse`, p. 21), quantitative polynomial optimization**:
Optimal choice `d = ε^{10}` converts `C ε k + C ε^{-9} (√(C₁ h / (c ε)) / d + d k)`
into `(2 C) ε k + (C √(C₁ / c)) ε^{-20} √h`. -/
theorem corollary_8_3_optimization {C C₁ c ε k h : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    let h₁ := C₁ * h / (c * ε)
    let d := ε ^ (10 : ℕ)
    C * ε * k + C * ε⁻¹ ^ (9 : ℕ) * (Real.sqrt h₁ / d + d * k) ≤
      (2 * C) * ε * k + (C * Real.sqrt (C₁ / c)) * ε⁻¹ ^ (20 : ℕ) * Real.sqrt h :=
  corollary_8_3_parameter_optimization hC hC₁ hc hε0 hε1 hk hh

/-- **Lemma 9.1 (`sc:noisehit`, p. 21, Difference Hitting Lemma)**:
Dimension-independent interval hitting probability bound `(1 + C) h^κ` (`κ = (1/2)(1/2 - 1/q)`)
from greedy pivot partitioning, hypercontractive decoupling (9.1), and Cauchy–Schwarz. -/
theorem lemma_9_1_difference_hitting {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} (T : Ω → Fin K) (hT : Measurable T)
    (I : Ω → Option (Fin K × Fin K))
    (hI_mem : ∀ t : Fin K, MeasurableSet { ω | memFinInterval (I ω) t })
    (hI_sub : ∀ G : Finset (Fin K), MeasurableSet { ω | (∃ t, memFinInterval (I ω) t) ∧ ∀ t, memFinInterval (I ω) t → t ∈ G })
    {C q h : ℝ} (hC : 0 ≤ C) (hq2 : 2 < q) (hq3 : q < 3) (hh0 : 0 < h) (hh1 : h < 1)
    (hpoint : ∀ t : Fin K, μ.real { ω | memFinInterval (I ω) t } ≤ h)
    (hdecouple : ∀ (G : Finset (Fin K)),
      let E := { ω | (∃ t, memFinInterval (I ω) t) ∧ ∀ t, memFinInterval (I ω) t → t ∈ G }
      μ.real (E ∩ { ω | T ω ∈ G }) ≤
        C * (μ.real E) ^ (1 / 2 : ℝ) * (μ.real { ω | T ω ∈ G }) ^ (1 - 1 / q : ℝ)) :
    μ.real { ω | memFinInterval (I ω) (T ω) } ≤
      (1 + C) * h ^ ((1 / 2 : ℝ) * (1 / 2 - 1 / q)) :=
  lemma_9_1_difference_hitting_from_decoupling T hT I hI_mem hI_sub hC hq2 hq3 hh0 hh1
    hpoint hdecouple

/-- **Corollary 4.4 (`rf:frequencies`, p. 13)**: Invariant measurable frequencies
returning infinitely often modulo a countable subgroup `Δ` yield a measure-preserving
first-return map on equivalence classes (Kac's first-return theorem, proved in
`firstReturnMap_measurePreserving`) and full `ConditionalReturnData` via a finite
scalar-disk net, giving simultaneous nilsequence convergence from Theorem 5.1 (`wr:main`). -/
theorem corollary_4_4 (hpub5 : Section5PublishedInputs)
    (T : CommutingStandardTriple)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : T.X → Y) (S : Y ≃ᵐ Y) (μ_y : Y → Measure T.X)
    (hπ : MeasurePreserving π T.μ ν)
    (hS : MeasurePreserving S ν ν)
    (hinter : ∀ᵐ x ∂T.μ, π (T.C x) = S (π x))
    (hprob_y : ∀ y, IsProbabilityMeasure (μ_y y))
    (hdisint : ∀ A : Set T.X, MeasurableSet A → T.μ A = ∫⁻ y, μ_y y A ∂ν)
    (E : Y → Y → Prop) (hE_equiv : Equivalence E)
    (hE_meas : ∀ k : ℕ, MeasurableSet { y : Y | E y (S^[k] y) })
    (hret_ae : ∀ᵐ y ∂ν, ∃ n : ℕ, 1 ≤ n ∧ E y (S^[n] y))
    (hmild : RigidProducts.Mild T.sysA)
    {f g h h₀ : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) (hh₀_meas : Measurable h₀) (hh₀_unit : ∀ x, ‖h₀ x‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (c_fac : ℕ → Y → ℂ)
    (hc_bdd : ∀ j y, ‖c_fac j y‖ ≤ M)
    (hfib : ∀ j y, ∀ᵐ x ∂(μ_y y),
      h (T.C^[iteratedReturnTime S E j y] x) = c_fac j y * h₀ x)
    (hdecomp_D : ∃ f_D f₀ : T.X → ℂ,
      BoundedMeasurable f_D ∧ BoundedMeasurable f₀ ∧
      Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] f_D ∧
      (∀ u : T.X → ℂ, BoundedMeasurable u →
        Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] u →
        ∫ x, f₀ x * star (u x) ∂T.μ = 0) ∧
      (∀ᵐ x ∂T.μ, f x = f_D x + f₀ x))
    (hsel : SelectedLawCubeVanishing T Y ν π S μ_y h) :
    ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) :=
  corollary_4_4_frequencies hpub5 T Y ν π S μ_y hπ hS hinter hprob_y hdisint
    E hE_equiv hE_meas hret_ae hmild hf hg hh hh₀_meas hh₀_unit hM c_fac hc_bdd hfib
    hdecomp_D hsel

/-- **Lemma 8.2 (`sc:cutoff`, p. 20), full compact support, `L¹`, and weighted variation bounds**:
For `0 < r ≤ 1/2`, the third primitive `cutoffF0 r` vanishes outside `[-1/r, 1/r]`,
satisfies `|cutoffF0 r t| ≤ 6 / r`, `∫_{-1/r}^{1/r} |cutoffF0 r t| ≤ 12 / r²`,
and weighted variation `r⁻³ ∫_{-1/r}^{1/r} (1 + (t/r)²) |cutoffF0 r t| ≤ 24 / r⁹`. -/
theorem lemma_8_2_full_bounds (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    (∀ t : ℝ, 1 / r < |t| → cutoffF0 r t = 0) ∧
    (∀ t : ℝ, |t| ≤ 1 / r → |cutoffF0 r t| ≤ 6 / r) ∧
    (∫ t in (-(1 / r))..(1 / r), |cutoffF0 r t| ≤ 12 / r ^ 2) ∧
    (r⁻¹ ^ (3 : ℕ) * ∫ t in (-(1 / r))..(1 / r), (1 + (t / r) ^ 2) * |cutoffF0 r t| ≤
      24 * r⁻¹ ^ (9 : ℕ)) :=
  ⟨fun t ht => cutoffF0_eq_zero_of_abs_gt r t hr hr1 ht,
   fun t ht => cutoffF0_abs_le r t hr hr1 ht,
   lemma_8_2_F0_L1_bound r hr hr1,
   lemma_8_2_weighted_variation_bound r hr hr1⟩

/-- **Section 30 (`sc:assemble`, pp. 75–76) double-exponential schedule summability**:
With `ρ_j = exp(-exp((j+2)²))` and `α_j = exp(-exp((j+2)³))`, the Section 30
comparison error series is summable and its tail `q_J → 0` uniformly in `H`. -/
theorem section_30_double_exp_schedule
    {C_r d_r c_β C_c K c_ρ : ℝ} (hCr : 0 ≤ C_r) (hcβ : 0 < c_β) (hCc : 0 ≤ C_c) (hcρ : 0 < c_ρ) :
    let exc : ℕ → ℝ := fun j =>
      C_r * schedRho j +
      Real.exp (C_r * Real.exp (d_r * ((j : ℝ) + 2) ^ 2)) * (schedAlpha j) ^ c_β +
      C_c / ((j : ℝ) + 2) ^ 2 +
      C_c * Real.exp (K * ((j : ℝ) + 2)) * (schedRho j) ^ c_ρ
    Summable exc ∧ Tendsto (fun J : ℕ => ∑' k : ℕ, exc (J + k)) atTop (𝓝 0) :=
  section30_schedule_tail_tendsto_zero hCr hcβ hCc hcρ

end ThreeCommuting.Paper
