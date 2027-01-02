-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset Metric
open scoped InnerProductSpace Classical

namespace ThreeCommuting

/-! ### Lemma 4.3 (`rf:rigid`): Tightness and return-time projection into rigid vectors

A 100% self-contained Mathlib proof of Lemma 4.3 (`rf:rigid`, lines 826–876 of Paper 332-EE)
for any unitary operator `U` on a separable complex Hilbert space `H` (applied in Section 4
to `H = L²(P)` with Koopman operator `R = A × B`, and in Section 5 to `H = L²(P̃)` with
enlarged operator `R̃`). Zero external theorems are used. -/

/-- A vector `v : H` is rigid for a linear isometry equivalence `U : H ≃ₗᵢ[ℂ] H` if
`U^{m_i} v → v` for some sequence `m_i → ∞`. -/
def IsRigidVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (v : H) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun i => (U ^ m i) v) atTop (𝓝 v)

/-- The closed linear span `ℒ` of all rigid vectors of `U` in `H`. -/
def rigidClosedSpan {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : Submodule ℂ H :=
  (Submodule.span ℂ { v : H | IsRigidVec U v }).topologicalClosure

lemma isClosed_rigidClosedSpan {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) : IsClosed (rigidClosedSpan U : Set H) :=
  Submodule.isClosed_topologicalClosure _

lemma mem_rigidClosedSpan_of_isRigidVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : H ≃ₗᵢ[ℂ] H} {v : H} (hv : IsRigidVec U v) : v ∈ rigidClosedSpan U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hv)

/-- Tightness of a single measurable map into a separable metric space: for every
radius `r > 0` and loss `δ > 0`, a finite union of closed `r`-balls captures
probability strictly greater than `1 - δ`. -/
lemma exists_finset_closedBall_measure_gt {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    [Nonempty H] {f : Ω → H} (hf : Measurable f)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ S : Finset H, μ { ω | ∃ z ∈ S, f ω ∈ closedBall z r } > ENNReal.ofReal (1 - δ) := by
  obtain ⟨seq, hdense⟩ := TopologicalSpace.exists_dense_seq H
  let A : ℕ → Set Ω := fun N => { ω | ∃ k ∈ Finset.range N, f ω ∈ closedBall (seq k) r }
  have hmono : Monotone A := fun N₁ N₂ hN ω ⟨k, hk, hmem⟩ =>
    ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hN), hmem⟩
  have hunion : (⋃ N : ℕ, A N) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
    obtain ⟨k, hk⟩ := hdense.exists_dist_lt (f ω) hr
    exact ⟨k + 1, k, Finset.mem_range.mpr (Nat.lt_succ_self k), by
      simpa [Metric.mem_closedBall, dist_comm] using hk.le⟩
  have htend : Tendsto (fun N => μ (A N)) atTop (𝓝 1) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hunion, measure_univ] at h1
  have hlt : ENNReal.ofReal (1 - δ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hlt)).exists
  refine ⟨(Finset.range N).image seq, ?_⟩
  have hsub : A N ⊆ { ω | ∃ z ∈ (Finset.range N).image seq, f ω ∈ closedBall z r } := by
    intro ω ⟨k, hk, hmem⟩
    exact ⟨seq k, Finset.mem_image_of_mem seq hk, hmem⟩
  exact lt_of_lt_of_le hN (measure_mono hsub)

/-- Constructing a compact subset `K ⊂ H` of a complete separable metric space capturing
probability `≥ 1 - b` uniformly across a family of random variables `X_j : Ω → H`
that are uniformly covered by finite unions of closed balls of every positive radius. -/
lemma exists_compact_of_uniform_finset_balls {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MetricSpace H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    (X : ℕ → Ω → H) (hX : ∀ j, Measurable (X j))
    (htight : ∀ (r δ : ℝ), 0 < r → 0 < δ →
      ∃ S : Finset H, ∀ j : ℕ,
        μ { ω | ∀ z ∈ S, X j ω ∉ closedBall z r } ≤ ENNReal.ofReal δ)
    {b : ℝ} (hb : 0 < b) :
    ∃ K : Set H, IsCompact K ∧
      ∀ j : ℕ, μ { ω | X j ω ∉ K } ≤ ENNReal.ofReal b := by
  choose S hS using fun k : ℕ =>
    htight (1 / ((k : ℝ) + 1)) (b / (2 : ℝ) ^ (k + 1)) (by positivity) (by positivity)
  let K : Set H := ⋂ k : ℕ, ⋃ z ∈ S k, closedBall z (1 / ((k : ℝ) + 1))
  have hK_closed : IsClosed K :=
    isClosed_iInter fun k => (S k).finite_toSet.isClosed_biUnion fun z _ => isClosed_closedBall
  have hK_tb : TotallyBounded K := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    refine ⟨(S k : Set H), (S k).finite_toSet, ?_⟩
    intro x hx
    have hx_k := Set.mem_iInter.mp hx k
    simp only [Set.mem_iUnion, exists_prop] at hx_k
    rcases hx_k with ⟨z, hz, hxz⟩
    refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    rw [Metric.mem_ball]
    have : dist x z ≤ 1 / ((k : ℝ) + 1) := Metric.mem_closedBall.mp hxz
    linarith
  have hK_compact : IsCompact K :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
  refine ⟨K, hK_compact, fun j => ?_⟩
  have hcompl : { ω | X j ω ∉ K } = ⋃ k : ℕ, { ω | ∀ z ∈ S k, X j ω ∉ closedBall z (1 / ((k : ℝ) + 1)) } := by
    ext ω
    simp [K]
  rw [hcompl]
  calc μ (⋃ k : ℕ, { ω | ∀ z ∈ S k, X j ω ∉ closedBall z (1 / ((k : ℝ) + 1)) })
      ≤ ∑' k : ℕ, μ { ω | ∀ z ∈ S k, X j ω ∉ closedBall z (1 / ((k : ℝ) + 1)) } :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (b / (2 : ℝ) ^ (k + 1)) := ENNReal.tsum_le_tsum fun k => hS k j
    _ = ENNReal.ofReal (∑' k : ℕ, b / (2 : ℝ) ^ (k + 1)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
        have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have : (fun k : ℕ => b / (2 : ℝ) ^ (k + 1)) = fun k => (b / 2) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ, one_div, inv_pow]; ring
        rw [this]; exact hgeom.mul_left _
    _ = ENNReal.ofReal b := by
        congr 1
        have : (fun k : ℕ => b / (2 : ℝ) ^ (k + 1)) = fun k => (b / 2) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ, one_div, inv_pow]; ring
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

/-- **Lemma 4.3 (`rf:rigid`)**: Let `U : H ≃ₗᵢ[ℂ] H` be a unitary operator on a separable
complex Hilbert space `H`, let `(Y, ν)` be a probability space with a measure-preserving
automorphism `S`, and let `F : Y → H` be a measurable vector field. Suppose random times
`n_j(y, u) → ∞` in probability preserve the law `ν` under `S^{n_j(y, u)} y`, and the
shifted vectors `V_j = U^{n_j} (F (S^{n_j} y))` satisfy the finite-list `L²`-approximation
bound coming from (4.2) via conditional Jensen. Then for `ν`-a.e. `y`, `F y` belongs to
the closed linear span `rigidClosedSpan U` of rigid vectors of `U`. -/
theorem lemma_4_3_rigid {Y H : Type*} [MeasurableSpace Y]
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
    ∀ᵐ y ∂ν, F y ∈ rigidClosedSpan U := by
  let ρ : Measure (Y × ℝ) := ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hIcc_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨by simp [Measure.restrict_apply_univ, Real.volume_Icc]⟩
  haveI : IsProbabilityMeasure ρ := Measure.prod.instIsProbabilityMeasure _ _
  let Uj : ℕ → Y × ℝ → H := fun j p => F (S^[times j p.1 p.2] p.1)
  let Vj : ℕ → Y × ℝ → H := fun j p => (U ^ times j p.1 p.2) (Uj j p)
  have hS_iter_meas : ∀ j, Measurable (fun p : Y × ℝ => S^[times j p.1 p.2] p.1) := by
    intro j
    intro s hs
    have hpre : (fun p : Y × ℝ => S^[times j p.1 p.2] p.1) ⁻¹' s =
        ⋃ k : ℕ, { p : Y × ℝ | times j p.1 p.2 = k } ∩ (fun p : Y × ℝ => S^[k] p.1) ⁻¹' s := by
      ext p; simp
    rw [hpre]
    refine MeasurableSet.iUnion fun k => ?_
    exact ((htimes_meas j) (measurableSet_singleton k)).inter
      (((S.measurable.iterate k).comp measurable_fst) hs)
  have hUj_meas : ∀ j, Measurable (Uj j) := fun j => hF.comp (hS_iter_meas j)
  have hVj_meas : ∀ j, Measurable (Vj j) := by
    intro j s hs
    have hpre : Vj j ⁻¹' s =
        ⋃ k : ℕ, { p : Y × ℝ | times j p.1 p.2 = k } ∩
          (fun p : Y × ℝ => (U ^ k) (Uj j p)) ⁻¹' s := by
      ext p; simp [Vj]
    rw [hpre]
    refine MeasurableSet.iUnion fun k => ?_
    exact ((htimes_meas j) (measurableSet_singleton k)).inter
      ((((U ^ k).continuous.measurable).comp (hUj_meas j)) hs)
  -- Uniform tightness of Uj (all have the same law as F)
  have hUj_tight : ∀ (r δ : ℝ), 0 < r → 0 < δ →
      ∃ S₀ : Finset H, ∀ j : ℕ,
        ρ { p | ∀ z ∈ S₀, Uj j p ∉ closedBall z r } ≤ ENNReal.ofReal δ := by
    intro r δ hr hδ
    obtain ⟨S₀, hS₀⟩ := exists_finset_closedBall_measure_gt (μ := ν) hF hr hδ
    refine ⟨S₀, fun j => ?_⟩
    have hmeas_set : MeasurableSet { y : Y | ∀ z ∈ S₀, F y ∉ closedBall z r } := by
      have : { y : Y | ∀ z ∈ S₀, F y ∉ closedBall z r } =
          ⋂ z ∈ S₀, F ⁻¹' (closedBall z r)ᶜ := by ext y; simp
      rw [this]
      exact Finset.measurableSet_biInter S₀ fun z _ => hF isClosed_closedBall.measurableSet.compl
    have hlaw_eq : ρ { p | ∀ z ∈ S₀, Uj j p ∉ closedBall z r } =
        ν { y | ∀ z ∈ S₀, F y ∉ closedBall z r } := by
      have hmap := congrArg (fun m : Measure Y => m { y | ∀ z ∈ S₀, F y ∉ closedBall z r })
        (htimes_law j)
      rw [Measure.map_apply (hS_iter_meas j) hmeas_set] at hmap
      exact hmap
    rw [hlaw_eq]
    have hcompl_eq : { y : Y | ∀ z ∈ S₀, F y ∉ closedBall z r } =
        { y : Y | ∃ z ∈ S₀, F y ∈ closedBall z r }ᶜ := by ext y; simp
    rw [hcompl_eq, prob_compl_eq_one_sub]
    · have h1 : ENNReal.ofReal (1 - δ) ≤ ν { y | ∃ z ∈ S₀, F y ∈ closedBall z r } := hS₀.le
      calc 1 - ν { y | ∃ z ∈ S₀, F y ∈ closedBall z r }
          ≤ 1 - ENNReal.ofReal (1 - δ) := tsub_le_tsub_left h1 1
        _ ≤ ENNReal.ofReal δ := by
            by_cases hδ1 : δ ≤ 1
            · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            · have : ENNReal.ofReal (1 - δ) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
              rw [this, tsub_zero, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith)
    · have : { y : Y | ∃ z ∈ S₀, F y ∈ closedBall z r } =
          ⋃ z ∈ S₀, F ⁻¹' closedBall z r := by ext y; simp
      rw [this]
      exact Finset.measurableSet_biUnion S₀ fun z _ => hF isClosed_closedBall.measurableSet
  -- Uniform tightness of Vj using the finite-list approximation (4.2)
  have hVj_tight : ∀ (a b : ℝ), 0 < a → 0 < b →
      ∃ S₀ : Finset H, ∀ j : ℕ,
        ρ { p | ∀ z ∈ S₀, Vj j p ∉ closedBall z a } ≤ ENNReal.ofReal b := by
    intro a b ha hb
    -- Choose ε > 0 with 4 * ε^2 / a^2 < b / 2
    let ε : ℝ := Real.sqrt (b * a ^ 2 / 16)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε_sq : ε ^ 2 = b * a ^ 2 / 16 := Real.sq_sqrt (by positivity)
    obtain ⟨m, hm, G, hG_all, hG_bound⟩ := hlist ε hε_pos
    have hG_meas : ∀ i, Measurable (G i) := fun i => (hG_all i).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    -- For each i : Fin m, cover G i by finitely many (a/2)-balls with loss b / (2 * m)
    choose Si hSi using fun i : Fin m =>
      exists_finset_closedBall_measure_gt (μ := ν) (hG_meas i) (r := a / 2) (δ := b / (2 * m))
        (by linarith) (by positivity)
    let S₀ : Finset H := Finset.univ.biUnion Si
    refine ⟨S₀, fun j => ?_⟩
    -- Bad event E₁: min_i ‖Vj j p - G i p.1‖ > a / 2
    let d_fn : Y × ℝ → ℝ := fun p =>
      (Finset.univ.image (fun i : Fin m => ‖Vj j p - G i p.1‖ ^ 2)).min'
        (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    let E₁ : Set (Y × ℝ) := { p | (a / 2) ^ 2 < d_fn p }
    let E₂ : Set (Y × ℝ) := ⋃ i : Fin m, { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) }
    have hsub : { p | ∀ z ∈ S₀, Vj j p ∉ closedBall z a } ⊆ E₁ ∪ E₂ := by
      intro p hp
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨hnot1, hnot2⟩
      have hd_le : d_fn p ≤ (a / 2) ^ 2 := le_of_not_gt hnot1
      have hmem_min := Finset.min'_mem
        (Finset.univ.image (fun i : Fin m => ‖Vj j p - G i p.1‖ ^ 2))
        (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
      rcases Finset.mem_image.mp hmem_min with ⟨i, _, hi_eq⟩
      have hdist_sq : ‖Vj j p - G i p.1‖ ^ 2 ≤ (a / 2) ^ 2 := by linarith
      have hdist : dist (Vj j p) (G i p.1) ≤ a / 2 := by
        rw [dist_eq_norm]
        exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp hdist_sq
      have hnot2i : ¬ (∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2)) := by
        intro hbad; exact hnot2 (Set.mem_iUnion.mpr ⟨i, hbad⟩)
      push Not at hnot2i
      rcases hnot2i with ⟨z, hz, hGz⟩
      have htri : dist (Vj j p) z ≤ a := by
        calc dist (Vj j p) z ≤ dist (Vj j p) (G i p.1) + dist (G i p.1) z := dist_triangle _ _ _
          _ ≤ a / 2 + a / 2 := add_le_add hdist (Metric.mem_closedBall.mp hGz)
          _ = a := by ring
      exact hp z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩) (Metric.mem_closedBall.mpr htri)
    -- Bound ρ E₁ ≤ b / 2 by Markov on d_fn!
    have hd_nonneg : ∀ p, 0 ≤ d_fn p := fun p => by
      have hmem := Finset.min'_mem
        (Finset.univ.image (fun i : Fin m => ‖Vj j p - G i p.1‖ ^ 2))
        (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      dsimp only [d_fn]
      rw [← hi]; positivity
    have hd_meas : Measurable d_fn := by
      have hne_u : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have heq : d_fn = fun p => (Finset.univ.inf' hne_u
          (fun i : Fin m => ‖Vj j p - G i p.1‖ ^ 2)) := by
        ext p
        apply le_antisymm
        · apply Finset.le_inf'; intro i _
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · have hmem := Finset.min'_mem
            (Finset.univ.image (fun i : Fin m => ‖Vj j p - G i p.1‖ ^ 2))
            (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          dsimp only [d_fn]
          rw [← hi]
          exact Finset.inf'_le _ (Finset.mem_univ i)
      rw [heq]
      have hrec : ∀ (T : Finset (Fin m)) (hT : T.Nonempty),
          Measurable (fun p : Y × ℝ => T.inf' hT (fun i => ‖Vj j p - G i p.1‖ ^ 2)) := by
        intro T hT
        induction hT using Finset.Nonempty.cons_induction with
        | singleton i =>
          simpa using (((hVj_meas j).sub ((hG_meas i).comp measurable_fst)).norm.pow_const 2)
        | cons i s hi hs ih =>
          have hstep : (fun p : Y × ℝ => (Finset.cons i s hi).inf' (Finset.cons_nonempty hi)
              (fun k => ‖Vj j p - G k p.1‖ ^ 2)) =
              fun p => min (‖Vj j p - G i p.1‖ ^ 2) (s.inf' hs (fun k => ‖Vj j p - G k p.1‖ ^ 2)) := by
            ext p
            apply le_antisymm
            · apply le_min
              · exact Finset.inf'_le _ (Finset.mem_cons_self i s)
              · apply Finset.le_inf'; intro k hk
                exact Finset.inf'_le _ (Finset.mem_cons.mpr (Or.inr hk))
            · apply Finset.le_inf'; intro k hk
              rcases Finset.mem_cons.mp hk with rfl | hk'
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (Finset.inf'_le _ hk')
          rw [hstep]
          exact (((hVj_meas j).sub ((hG_meas i).comp measurable_fst)).norm.pow_const 2).min ih
      exact hrec Finset.univ hne_u
    have hE1_bound : ρ E₁ ≤ ENNReal.ofReal (b / 2) := by
      -- Since F and G 0 are bounded in norm, d_fn ≤ ‖Vj j p - G 0 p.1‖² is bounded hence integrable!
      rcases hF_bdd with ⟨MF, hMF⟩
      let i0 : Fin m := ⟨0, hm⟩
      rcases (hG_all i0).2 with ⟨MG0, hMG0⟩
      let B_d : ℝ := (max MF 0 + max MG0 0) ^ 2
      have hd_le_B : ∀ p, ‖d_fn p‖ ≤ B_d := fun p => by
        rw [Real.norm_of_nonneg (hd_nonneg p)]
        have hle0 : d_fn p ≤ ‖Vj j p - G i0 p.1‖ ^ 2 :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))
        have hVnorm : ‖Vj j p‖ ≤ max MF 0 := by
          dsimp only [Vj, Uj]
          rw [(U ^ times j p.1 p.2).norm_map]
          exact (hMF _).trans (le_max_left _ _)
        have hGnorm : ‖G i0 p.1‖ ≤ max MG0 0 := (hMG0 _).trans (le_max_left _ _)
        have hsub_le : ‖Vj j p - G i0 p.1‖ ≤ max MF 0 + max MG0 0 :=
          (norm_sub_le _ _).trans (add_le_add hVnorm hGnorm)
        exact hle0.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsub_le)
      have hint : Integrable d_fn ρ :=
        Integrable.of_bound hd_meas.aestronglyMeasurable B_d (Eventually.of_forall hd_le_B)
      have hE1_meas : MeasurableSet E₁ := measurableSet_lt measurable_const hd_meas
      have hmarkov : (a / 2) ^ 2 * (ρ E₁).toReal ≤ ∫ p, d_fn p ∂ρ := by
        calc (a / 2) ^ 2 * (ρ E₁).toReal
            = ∫ _p in E₁, (a / 2) ^ 2 ∂ρ := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∫ p in E₁, d_fn p ∂ρ := by
              apply setIntegral_mono_on (integrableOn_const (measure_ne_top ρ E₁))
                hint.integrableOn hE1_meas
              intro p hp; exact le_of_lt hp
          _ ≤ ∫ p, d_fn p ∂ρ := setIntegral_le_integral hint (Eventually.of_forall hd_nonneg)
      have h1 : (a / 2) ^ 2 * (ρ E₁).toReal ≤ b * a ^ 2 / 16 := by
        linarith [hG_bound j, hε_sq]
      have hreal : (ρ E₁).toReal ≤ b / 2 := by
        have ha2 : 0 < (a / 2) ^ 2 := by positivity
        nlinarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ E₁)]
      exact ENNReal.ofReal_le_ofReal hreal
    -- Bound ρ E₂ ≤ b / 2
    have hE2_bound : ρ E₂ ≤ ENNReal.ofReal (b / 2) := by
      have hE2_eq : E₂ = ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) } := by
        ext p; simp [E₂]
      rw [hE2_eq]
      calc ρ (⋃ i ∈ (Finset.univ : Finset (Fin m)),
              { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) })
          ≤ ∑ i : Fin m, ρ { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) } :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _i : Fin m, ENNReal.ofReal (b / (2 * m)) := by
            apply Finset.sum_le_sum; intro i _
            have hmeas_y : MeasurableSet { y : Y | ∀ z ∈ Si i, G i y ∉ closedBall z (a / 2) } := by
              have : { y : Y | ∀ z ∈ Si i, G i y ∉ closedBall z (a / 2) } =
                  ⋂ z ∈ Si i, G i ⁻¹' (closedBall z (a / 2))ᶜ := by ext y; simp
              rw [this]
              exact Finset.measurableSet_biInter (Si i) fun z _ =>
                (hG_meas i) isClosed_closedBall.measurableSet.compl
            have hprod_eq : ρ { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) } =
                ν { y : Y | ∀ z ∈ Si i, G i y ∉ closedBall z (a / 2) } := by
              have hpre : { p : Y × ℝ | ∀ z ∈ Si i, G i p.1 ∉ closedBall z (a / 2) } =
                  { y : Y | ∀ z ∈ Si i, G i y ∉ closedBall z (a / 2) } ×ˢ Set.univ := by
                ext ⟨y, u⟩; simp
              rw [hpre, Measure.prod_prod, measure_univ, mul_one]
            rw [hprod_eq]
            have hcompl_eq : { y : Y | ∀ z ∈ Si i, G i y ∉ closedBall z (a / 2) } =
                { y : Y | ∃ z ∈ Si i, G i y ∈ closedBall z (a / 2) }ᶜ := by ext y; simp
            rw [hcompl_eq, prob_compl_eq_one_sub]
            · have h1 := (hSi i).le
              calc 1 - ν { y | ∃ z ∈ Si i, G i y ∈ closedBall z (a / 2) }
                  ≤ 1 - ENNReal.ofReal (1 - b / (2 * m)) := tsub_le_tsub_left h1 1
                _ ≤ ENNReal.ofReal (b / (2 * m)) := by
                    by_cases hbm : b / (2 * m) ≤ 1
                    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
                      exact ENNReal.ofReal_le_ofReal (by linarith)
                    · rw [ENNReal.ofReal_of_nonpos (by linarith), tsub_zero, ← ENNReal.ofReal_one]
                      exact ENNReal.ofReal_le_ofReal (by linarith)
            · have : { y : Y | ∃ z ∈ Si i, G i y ∈ closedBall z (a / 2) } =
                  ⋃ z ∈ Si i, G i ⁻¹' closedBall z (a / 2) := by ext y; simp
              rw [this]
              exact Finset.measurableSet_biUnion (Si i) fun z _ =>
                (hG_meas i) isClosed_closedBall.measurableSet
        _ = ENNReal.ofReal (b / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; field_simp [hm_pos.ne']
    calc ρ { p | ∀ z ∈ S₀, Vj j p ∉ closedBall z a }
        ≤ ρ (E₁ ∪ E₂) := measure_mono hsub
      _ ≤ ρ E₁ + ρ E₂ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 2) := add_le_add hE1_bound hE2_bound
      _ = ENNReal.ofReal b := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Main contradiction argument (lines 858–876)
  by_contra hnot_ae
  have hpos_not : 0 < ν { y | F y ∉ rigidClosedSpan U } := by
    rw [ae_iff] at hnot_ae
    exact pos_iff_ne_zero.mpr hnot_ae
  have hunion_dist : { y : Y | F y ∉ rigidClosedSpan U } =
      ⋃ k : ℕ, { y : Y | 1 / ((k : ℝ) + 1) < Metric.infDist (F y) (rigidClosedSpan U : Set H) } := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hy
      have hpos : 0 < Metric.infDist (F y) (rigidClosedSpan U : Set H) := by
        have hne : (rigidClosedSpan U : Set H).Nonempty := ⟨0, Submodule.zero_mem _⟩
        have hy' : F y ∉ (rigidClosedSpan U : Set H) := hy
        rw [(isClosed_rigidClosedSpan U).mem_iff_infDist_zero hne] at hy'
        exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hy')
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩ hmem
      have hz : Metric.infDist (F y) (rigidClosedSpan U : Set H) = 0 :=
        Metric.infDist_zero_of_mem hmem
      rw [hz] at hk
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hex_k : ∃ k : ℕ, 0 < ν { y : Y | 1 / ((k : ℝ) + 1) < Metric.infDist (F y) (rigidClosedSpan U : Set H) } := by
    by_contra hall0
    push Not at hall0
    have h0 : ν { y | F y ∉ rigidClosedSpan U } = 0 := by
      rw [hunion_dist]
      exact measure_iUnion_null fun k => le_antisymm (hall0 k) zero_le
    exact hpos_not.ne' h0
  rcases hex_k with ⟨k₀, hk₀⟩
  let η : ℝ := 1 / ((k₀ : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  let BadY : Set Y := { y | η < Metric.infDist (F y) (rigidClosedSpan U : Set H) }
  have hBadY_meas : MeasurableSet BadY :=
    measurableSet_lt measurable_const (Metric.continuous_infDist_pt _ |>.measurable.comp hF)
  let p₀ : ℝ := (ν BadY).toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hk₀.ne' (measure_ne_top ν BadY)
  -- Choose compact sets KU, KV with loss ≤ p₀ / 4 each
  obtain ⟨KU, hKU_comp, hKU_loss⟩ := exists_compact_of_uniform_finset_balls Uj hUj_meas hUj_tight
    (b := p₀ / 4) (by linarith)
  obtain ⟨KV, hKV_comp, hKV_loss⟩ := exists_compact_of_uniform_finset_balls Vj hVj_meas hVj_tight
    (b := p₀ / 4) (by linarith)
  -- For any M : ℕ, find (u, v, m) with u ∈ KU, v = U^m u ∈ KV, infDist u ℒ > η, m > M
  have hex_sample : ∀ M : ℕ, ∃ (u : H) (m : ℕ),
      u ∈ KU ∧ (U ^ m) u ∈ KV ∧ η < Metric.infDist u (rigidClosedSpan U : Set H) ∧ M < m := by
    intro M
    have hlt : ENNReal.ofReal (p₀ / 4) > 0 := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨j, hj⟩ := ((htimes_inf M).eventually (gt_mem_nhds hlt)).exists
    let Good : Set (Y × ℝ) := { p | η < Metric.infDist (Uj j p) (rigidClosedSpan U : Set H) }
    have hGood_eq : ρ Good = ν BadY := by
      have hmap := congrArg (fun m : Measure Y => m BadY) (htimes_law j)
      rw [Measure.map_apply (hS_iter_meas j) hBadY_meas] at hmap
      exact hmap
    let Exc : Set (Y × ℝ) := { p | Uj j p ∉ KU } ∪ { p | Vj j p ∉ KV } ∪ { p | times j p.1 p.2 ≤ M }
    have hExc_le : ρ Exc < ρ Good := by
      have h1 : ρ Exc ≤ ρ { p | Uj j p ∉ KU } + ρ { p | Vj j p ∉ KV } + ρ { p | times j p.1 p.2 ≤ M } :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      have h2 : ρ { p | Uj j p ∉ KU } + ρ { p | Vj j p ∉ KV } + ρ { p | times j p.1 p.2 ≤ M } ≤
          ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4) :=
        add_le_add (add_le_add (hKU_loss j) (hKV_loss j)) hj.le
      have h3 : ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4) =
          ENNReal.ofReal (3 * p₀ / 4) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      have h4 : ENNReal.ofReal (3 * p₀ / 4) < ρ Good := by
        rw [hGood_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν BadY)]
        exact (ENNReal.ofReal_lt_ofReal_iff hp₀_pos).mpr (by linarith)
      exact lt_of_le_of_lt (h1.trans (h2.trans_eq h3)) h4
    have hne : (Good \ Exc).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
      exact not_le_of_gt hExc_le (measure_mono hempty)
    rcases hne with ⟨p, hpG, hpE⟩
    simp only [Exc, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le] at hpE
    exact ⟨Uj j p, times j p.1 p.2, hpE.1.1, hpE.1.2, hpG, hpE.2⟩
  -- Build inductively a sequence (u_i, m_i) with m_{i+1} ≥ m_i + i + 1
  have hseq : ∃ (u : ℕ → H) (m : ℕ → ℕ),
      (∀ i, u i ∈ KU ∧ (U ^ m i) (u i) ∈ KV ∧ η < Metric.infDist (u i) (rigidClosedSpan U : Set H)) ∧
      (∀ i, m i + i + 1 ≤ m (i + 1)) := by
    let step : ℕ → (H × ℕ) := Nat.rec
      (let h := hex_sample 0; (h.choose, h.choose_spec.choose))
      (fun i prev => let h := hex_sample (prev.2 + i + 1); (h.choose, h.choose_spec.choose))
    refine ⟨fun i => (step i).1, fun i => (step i).2, ?_, ?_⟩
    · intro i
      cases i with
      | zero =>
        have h := (hex_sample 0).choose_spec.choose_spec
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      | succ k =>
        have h := (hex_sample ((step k).2 + k + 1)).choose_spec.choose_spec
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro i
      have h := (hex_sample ((step i).2 + i + 1)).choose_spec.choose_spec.2.2.2
      exact le_of_lt h
  rcases hseq with ⟨u, m, hu, hm_inc⟩
  -- Extract a convergent subsequence of (u_i, U^{m_i} u_i) in compact KU ×ˢ KV
  have hcomp_prod : IsCompact (KU ×ˢ KV) := hKU_comp.prod hKV_comp
  have hmem_prod : ∀ i, (u i, (U ^ m i) (u i)) ∈ KU ×ˢ KV := fun i => ⟨(hu i).1, (hu i).2.1⟩
  obtain ⟨⟨u₀, v₀⟩, _, φ, hφ_strict, hφ_tend⟩ := hcomp_prod.tendsto_subseq hmem_prod
  have hu_tend : Tendsto (fun k => u (φ k)) atTop (𝓝 u₀) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hv_tend : Tendsto (fun k => (U ^ m (φ k)) (u (φ k))) atTop (𝓝 v₀) :=
    (continuous_snd.tendsto _).comp hφ_tend
  -- Show u₀ is rigid along d_k = m (φ (k + 1)) - m (φ k) → ∞!
  let d : ℕ → ℕ := fun k => m (φ (k + 1)) - m (φ k)
  have hm_mono : ∀ a b, a < b → m a + a + 1 ≤ m b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h; exact hm_inc a
      · have hlt : a < b := by omega
        have := ih hlt
        have := hm_inc b
        omega
  have hd_tend : Tendsto d atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun k hk => ?_⟩
    have hlt : φ k < φ (k + 1) := hφ_strict (Nat.lt_succ_self k)
    have hgap := hm_mono (φ k) (φ (k + 1)) hlt
    have hφk : k ≤ φ k := hφ_strict.id_le k
    dsimp only [d]; omega
  have hu₀_rigid : IsRigidVec U u₀ := by
    refine ⟨d, hd_tend, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hu_tend) (ε / 4) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp hv_tend) (ε / 4) (by linarith)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp h1
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp h2
    refine eventually_atTop.mpr ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
    have hks1 : K₁ ≤ k + 1 := le_trans hk1 (Nat.le_succ k)
    have hks2 : K₂ ≤ k + 1 := le_trans hk2 (Nat.le_succ k)
    have hmlt : m (φ k) ≤ m (φ (k + 1)) := by
      have := hm_mono (φ k) (φ (k + 1)) (hφ_strict (Nat.lt_succ_self k))
      omega
    have hadd_m : m (φ k) + d k = m (φ (k + 1)) := by dsimp only [d]; omega
    -- Use unitarity of U^{m (φ k)}: ‖U^{d k} u₀ - u₀‖ = ‖U^{m (φ (k+1))} u₀ - U^{m (φ k)} u₀‖
    have hiso : dist ((U ^ d k) u₀) u₀ =
        dist ((U ^ m (φ (k + 1))) u₀) ((U ^ m (φ k)) u₀) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hU_iso := (U ^ m (φ k)).norm_map ((U ^ d k) u₀ - u₀)
      rw [map_sub] at hU_iso
      have hpow_mul : (U ^ m (φ k)) ((U ^ d k) u₀) = (U ^ m (φ (k + 1))) u₀ := by
        rw [← hadd_m, pow_add]; rfl
      rw [hpow_mul] at hU_iso
      exact hU_iso.symm
    rw [hiso]
    have ht1 : dist ((U ^ m (φ (k + 1))) u₀) ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) < ε / 4 := by
      rw [dist_eq_norm, ← map_sub, (U ^ m (φ (k + 1))).norm_map, ← dist_eq_norm, dist_comm]
      exact hK₁ (k + 1) hks1
    have ht2 : dist ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) ((U ^ m (φ k)) (u (φ k))) < ε / 2 := by
      calc dist ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) ((U ^ m (φ k)) (u (φ k)))
          ≤ dist ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) v₀ + dist v₀ ((U ^ m (φ k)) (u (φ k))) :=
            dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add (hK₂ (k + 1) hks2) (by rw [dist_comm]; exact hK₂ k hk2)
        _ = ε / 2 := by ring
    have ht3 : dist ((U ^ m (φ k)) (u (φ k))) ((U ^ m (φ k)) u₀) < ε / 4 := by
      rw [dist_eq_norm, ← map_sub, (U ^ m (φ k)).norm_map, ← dist_eq_norm]
      exact hK₁ k hk1
    calc dist ((U ^ m (φ (k + 1))) u₀) ((U ^ m (φ k)) u₀)
        ≤ dist ((U ^ m (φ (k + 1))) u₀) ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) +
          dist ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) ((U ^ m (φ k)) u₀) := dist_triangle _ _ _
      _ ≤ dist ((U ^ m (φ (k + 1))) u₀) ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) +
          (dist ((U ^ m (φ (k + 1))) (u (φ (k + 1)))) ((U ^ m (φ k)) (u (φ k))) +
            dist ((U ^ m (φ k)) (u (φ k))) ((U ^ m (φ k)) u₀)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 4 + (ε / 2 + ε / 4) := add_lt_add ht1 (add_lt_add ht2 ht3)
      _ = ε := by ring
  -- Contradiction: u₀ ∈ rigidClosedSpan U so infDist u₀ = 0, yet infDist u₀ ≥ η > 0!
  have hdist0 : Metric.infDist u₀ (rigidClosedSpan U : Set H) = 0 :=
    Metric.infDist_zero_of_mem (mem_rigidClosedSpan_of_isRigidVec hu₀_rigid)
  have hdist_ge : η ≤ Metric.infDist u₀ (rigidClosedSpan U : Set H) := by
    have htend_d : Tendsto (fun k => Metric.infDist (u (φ k)) (rigidClosedSpan U : Set H))
        atTop (𝓝 (Metric.infDist u₀ (rigidClosedSpan U : Set H))) :=
      (Metric.continuous_infDist_pt _).continuousAt.tendsto.comp hu_tend
    exact ge_of_tendsto htend_d (Eventually.of_forall fun k => (hu (φ k)).2.2.le)
  linarith

end ThreeCommuting
