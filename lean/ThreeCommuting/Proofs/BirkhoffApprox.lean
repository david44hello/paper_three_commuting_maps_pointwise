-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Maps.OpenQuotient

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace Classical commutatorElement

namespace ThreeCommuting

/-! ### Maximal ergodic L¹ approximation & Hilbert space van der Corput lemma -/

/-- The 1-indexed Cesàro average `(1/N) ∑_{n=1}^N ‖e (G^[n] x)‖` is bounded in `EReal`
by `birkhoffAverageSup G (fun y => ‖e (G y)‖) x`. -/
lemma cesaro_one_to_N_le_birkhoffAverageSup {X : Type*} (G : X → X) (e : X → ℂ)
    (N : ℕ) (x : X) :
    (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖e (G^[n] x)‖ : ℝ) : EReal) ≤
      birkhoffAverageSup G (fun y => ‖e (G y)‖) x := by
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖e (G^[n] x)‖ =
      birkhoffSum G (fun y => ‖e (G y)‖) N x := by
    unfold birkhoffSum
    have hbij : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Function.iterate_succ_apply']
  have havg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖e (G^[n] x)‖ =
      birkhoffAverage ℝ G (fun y => ‖e (G y)‖) N x := by
    rw [hsum, birkhoffAverage, inv_eq_one_div, div_eq_mul_inv, one_mul]
    simp [smul_eq_mul]
  rw [havg]
  exact le_iSup (fun n : ℕ => ((birkhoffAverage ℝ G (fun y => ‖e (G y)‖) n x : ℝ) : EReal)) N

/-- Maximal ergodic Borel–Cantelli lemma: if `e_k : X → ℂ` are integrable with
`∫ ‖e_k‖ ∂μ ≤ (1/4)^k`, then for `μ`-a.e. `x`, eventually in `k` every Cesàro mean
`(1/N) ∑_{n=1}^N ‖e_k (G^[n] x)‖` is at most `(1/2)^k`. -/
theorem ae_eventually_cesaro_le_half_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {G : X ≃ᵐ X} (hG : MeasurePreserving G μ μ)
    (e : ℕ → X → ℂ) (he_int : ∀ k, Integrable (e k) μ)
    (he_bound : ∀ k, ∫ x, ‖e k x‖ ∂μ ≤ ((1 / 4 : ℝ) ^ k)) :
    ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖e k (G^[n] x)‖ ≤ (1 / 2 : ℝ) ^ k := by
  let B : ℕ → Set X := fun k =>
    { x : X | (((1 / 2 : ℝ) ^ k : ℝ) : EReal) < birkhoffAverageSup G (fun y => ‖e k (G y)‖) x }
  have hB_meas : ∀ k, μ (B k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hcomp_int : Integrable (fun y => e k (G y)) μ :=
      hG.integrable_comp_of_integrable (he_int k)
    have hmax := mul_measureReal_lt_birkhoffAverageSup_le_norm μ hG hcomp_int
      ((1 / 2 : ℝ) ^ k)
    have hint_eq : ∫ x, ‖e k (G x)‖ ∂μ = ∫ x, ‖e k x‖ ∂μ :=
      hG.integral_comp G.measurableEmbedding (fun x => ‖e k x‖)
    rw [hint_eq] at hmax
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hreal : μ.real (B k) ≤ (1 / 2 : ℝ) ^ k := by
      have h1 : (1 / 2 : ℝ) ^ k * μ.real (B k) ≤ (1 / 4 : ℝ) ^ k :=
        hmax.trans (he_bound k)
      have h2 : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [h2] at h1
      exact le_of_mul_le_mul_left h1 hpos
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B k))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum_ne_top : (∑' k : ℕ, μ (B k)) ≠ ⊤ := by
    have hle : (∑' k : ℕ, μ (B k)) ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      ENNReal.tsum_le_tsum hB_meas
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hbc : ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, x ∉ B k :=
    ae_eventually_notMem hsum_ne_top
  filter_upwards [hbc] with x hx
  filter_upwards [hx] with k hk N
  have hnotlt : ¬ ((((1 / 2 : ℝ) ^ k : ℝ) : EReal) <
      birkhoffAverageSup G (fun y => ‖e k (G y)‖) x) := hk
  have hle_sup : birkhoffAverageSup G (fun y => ‖e k (G y)‖) x ≤
      (((1 / 2 : ℝ) ^ k : ℝ) : EReal) := le_of_not_gt hnotlt
  have hle_ereal := (cesaro_one_to_N_le_birkhoffAverageSup G (e k) N x).trans hle_sup
  exact EReal.coe_le_coe_iff.mp hle_ereal

/-- Uniform Cauchy approximation lemma: if a sequence of functions `a_k : ℕ → ℂ`
converges as `N → ∞` for each `k`, and `sup_N ‖a N - a_k N‖ → 0` as `k → ∞`,
then `a : ℕ → ℂ` converges as `N → ∞`. -/
lemma converges_of_uniform_approx {a : ℕ → ℂ} {ak : ℕ → ℕ → ℂ}
    (hconv : ∀ k, Converges (ak k))
    (happrox : ∀ ε > 0, ∃ k, ∀ N : ℕ, ‖a N - ak k N‖ ≤ ε) :
    Converges a := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := happrox (ε / 3) (by linarith)
  have hcauchy_k : CauchySeq (ak k) := (hconv k).choose_spec.cauchySeq
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy_k (ε / 3) (by linarith)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := hk m
  have h2 := hk n
  have h3 : ‖ak k m - ak k n‖ < ε / 3 := by simpa [dist_eq_norm] using hN₀ m hm n hn
  calc ‖a m - a n‖
      = ‖(a m - ak k m) + (ak k m - ak k n) + (ak k n - a n)‖ := by ring_nf
    _ ≤ ‖(a m - ak k m) + (ak k m - ak k n)‖ + ‖ak k n - a n‖ := norm_add_le _ _
    _ ≤ ‖a m - ak k m‖ + ‖ak k m - ak k n‖ + ‖ak k n - a n‖ := by
        linarith [norm_add_le (a m - ak k m) (ak k m - ak k n)]
    _ = ‖a m - ak k m‖ + ‖ak k m - ak k n‖ + ‖a n - ak k n‖ := by
        rw [norm_sub_rev (ak k n) (a n)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Simultaneous nilsequence `L¹`-approximation in the third coordinate `h`:
if `h_k → h` in `L¹(μ)` (for any `f, g` bounded measurable) and for each `k`
the weighted averages of `(f, g, h_k)` converge a.e. simultaneously for all
nilsequences, then the weighted averages of `(f, g, h)` converge a.e. simultaneously
for all nilsequences (Lemma 3.2, lines 536–542; Theorem 4.1; Theorem 6.1). -/
theorem ae_simultaneous_converges_of_L1_approx_third (T : CommutingTriple)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ h' : T.X → ℂ, BoundedMeasurable h' ∧
      (∫ x, ‖h x - h' x‖ ∂T.μ ≤ ε) ∧
      (∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N => weightedTripleAvg T w f g h' N x))) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T w f g h N x) := by
  choose hk hkb hkl1 hkconv using fun k : ℕ => happrox ((1 / 4 : ℝ) ^ k) (by positivity)
  rcases hf with ⟨_, Mf, hMf⟩
  rcases hg with ⟨_, Mg, hMg⟩
  let Mfg : ℝ := max Mf 0 * max Mg 0
  have hMfg_nonneg : 0 ≤ Mfg := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have he_int : ∀ k, Integrable (fun x => h x - hk k x) T.μ := by
    intro k
    rcases hh with ⟨hhm, Mh, hMh⟩
    rcases hkb k with ⟨hkm, Mhk, hMhk⟩
    refine Integrable.of_bound (hhm.sub hkm).aestronglyMeasurable (Mh + Mhk)
      (Eventually.of_forall fun x => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (hMh x) (hMhk x))
  have hbc := ae_eventually_cesaro_le_half_pow T.hC (fun k x => h x - hk k x) he_int hkl1
  have hall_conv : ∀ᵐ x ∂T.μ, ∀ k : ℕ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T w f g (hk k) N x) :=
    ae_all_iff.mpr hkconv
  filter_upwards [hbc, hall_conv] with x hbcx hconvx w hw
  obtain ⟨Mw, hMw0, hMw⟩ := hw.bounded
  refine converges_of_uniform_approx (fun k => hconvx k w hw) ?_
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbcx
  -- Pick k ≥ K₀ such that Mw * Mfg * (1/2)^k ≤ ε
  have htend : Tendsto (fun k : ℕ => Mw * Mfg * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (Mw * Mfg)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let k := max K₀ K₁
  refine ⟨k, fun N => ?_⟩
  have hdiff : weightedTripleAvg T w f g h N x - weightedTripleAvg T w f g (hk k) N x =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        w n * f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x)) := by
    unfold weightedTripleAvg
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro n _; ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
          w n * f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x))‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          ‖w n * f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (Mw * Mfg * ‖h (T.C^[n] x) - hk k (T.C^[n] x)‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro n _
        simp only [norm_mul]
        have hfg : ‖f (T.A^[n] x)‖ * ‖g (T.B^[n] x)‖ ≤ Mfg :=
          mul_le_mul ((hMf _).trans (le_max_left _ _)) ((hMg _).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
        have h1 : ‖w n‖ * ‖f (T.A^[n] x)‖ * ‖g (T.B^[n] x)‖ ≤ Mw * Mfg := by
          rw [mul_assoc]
          exact mul_le_mul (hMw n) hfg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hMw0
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = Mw * Mfg * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (T.C^[n] x) - hk k (T.C^[n] x)‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ Mw * Mfg * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (hK₀ k (le_max_left _ _) N) (mul_nonneg hMw0 hMfg_nonneg)
    _ ≤ ε := (hK₁ k (le_max_right _ _)).le

/-- Closure of `s`-step nilsequences (`s ≥ 1`) under multiplication by an exponential
`n ↦ a ^ n` with `‖a‖ = 1` (used in Lemma 3.2 `sb:weighted` via the Haar circle lift). -/
lemma IsSStepNilsequence.mul_unit_pow {s : ℕ} (hs : 1 ≤ s) {w : ℕ → ℂ}
    (hw : IsSStepNilsequence s w) {a : ℂ} (ha : ‖a‖ = 1) :
    IsSStepNilsequence s (fun n => a ^ n * w n) := by
  intro ε hε
  obtain ⟨d, hd⟩ := hw ε hε
  let u₀ : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩
  have hnilp_prod : Subgroup.upperCentralSeries (Circle × d.G) s = ⊤ := by
    ext ⟨c, g⟩
    simp only [Subgroup.mem_top, iff_true]
    have hkey : ∀ k : ℕ, 1 ≤ k → ∀ (x : Circle) (y : d.G),
        y ∈ Subgroup.upperCentralSeries d.G k →
        (x, y) ∈ Subgroup.upperCentralSeries (Circle × d.G) k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        intro x y hy
        rw [Subgroup.mem_upperCentralSeries_succ_iff] at hy ⊢
        intro ⟨c', g'⟩
        have hc_comm : ⁅x, c'⁆ = 1 := by
          rw [commutatorElement_def, mul_comm x c', mul_inv_cancel_right, mul_inv_cancel]
        have hg_mem := hy g'
        have hpair : ⁅(x, y), (c', g')⁆ = (⁅x, c'⁆, ⁅y, g'⁆) := rfl
        rw [hpair, hc_comm]
        by_cases hm : m = 0
        · subst hm
          rw [Subgroup.upperCentralSeries_zero] at hg_mem ⊢
          simp only [Subgroup.mem_bot] at hg_mem ⊢
          exact Prod.ext rfl hg_mem
        · exact ih (Nat.pos_of_ne_zero hm) 1 _ hg_mem
    exact hkey s hs c g (by rw [d.nilp]; trivial)
  let Γ' : Subgroup (Circle × d.G) := (⊥ : Subgroup Circle).prod d.Γ
  have hcomp : CompactSpace ((Circle × d.G) ⧸ Γ') := by
    refine ⟨?_⟩
    let q : Circle × (d.G ⧸ d.Γ) → (Circle × d.G) ⧸ Γ' :=
      fun p => Quotient.liftOn' p.2 (fun g => QuotientGroup.mk (p.1, g)) (by
        intro g₁ g₂ hrel
        apply QuotientGroup.eq.mpr
        change (p.1⁻¹ * p.1, g₁⁻¹ * g₂) ∈ Γ'
        exact ⟨by simp, QuotientGroup.leftRel_apply.mp hrel⟩)
    have hq_cont : Continuous q := by
      have hopen : IsOpenQuotientMap
          (Prod.map (id : Circle → Circle) (QuotientGroup.mk : d.G → d.G ⧸ d.Γ)) :=
        IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
      rw [hopen.isQuotientMap.continuous_iff]
      exact QuotientGroup.continuous_mk
    have hsurj : Function.Surjective q := by
      intro z
      obtain ⟨⟨c, g⟩, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨(c, QuotientGroup.mk g), rfl⟩
    rw [← hsurj.range_eq]
    exact isCompact_range hq_cont
  let liftF : (Circle × d.G) ⧸ Γ' → ℂ :=
    Quotient.lift (fun p : Circle × d.G => (p.1 : ℂ) * d.F (QuotientGroup.mk p.2)) (by
      intro ⟨c₁, g₁⟩ ⟨c₂, g₂⟩ hrel
      have hmem : (c₁⁻¹ * c₂, g₁⁻¹ * g₂) ∈ Γ' := QuotientGroup.leftRel_apply.mp hrel
      have hc : c₁ = c₂ := inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem.1)
      have hg : (QuotientGroup.mk g₁ : d.G ⧸ d.Γ) = QuotientGroup.mk g₂ :=
        QuotientGroup.eq.mpr hmem.2
      rw [hc, hg])
  have hF_cont : Continuous liftF :=
    continuous_quot_lift _
      ((continuous_subtypeVal.comp continuous_fst).mul
        (d.F.continuous.comp (QuotientGroup.continuous_mk.comp continuous_snd)))
  obtain ⟨u₀_rep, hu₀_rep⟩ := QuotientGroup.mk_surjective d.u
  let d' : BasicNilsequence s :=
    { G := Circle × d.G
      nilp := hnilp_prod
      Γ := Γ'
      compactQuot := hcomp
      F := ⟨liftF, hF_cont⟩
      a := (u₀, d.a)
      u := QuotientGroup.mk (1, u₀_rep) }
  refine ⟨d', fun n => ?_⟩
  have hpow : ∀ k : ℕ, ((u₀ ^ k : Circle) : ℂ) = a ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Circle.coe_mul, ih]
  have heval : d'.eval n = a ^ n * d.eval n := by
    change liftF (((u₀, d.a) ^ n) • QuotientGroup.mk (1, u₀_rep)) = _
    change liftF (QuotientGroup.mk ((u₀ ^ n, d.a ^ n) * (1, u₀_rep))) = _
    change ((u₀ ^ n * 1 : Circle) : ℂ) * d.F (QuotientGroup.mk (d.a ^ n * u₀_rep)) = _
    rw [mul_one, hpow n]
    congr 1
    change d.F ((d.a ^ n) • QuotientGroup.mk u₀_rep) = d.F ((d.a ^ n) • d.u)
    rw [hu₀_rep]
  rw [heval, ← mul_sub, norm_mul, norm_pow, ha, one_pow, one_mul]
  exact hd n

lemma IsNilsequence.mul_unit_pow {w : ℕ → ℂ} (hw : IsNilsequence w)
    {a : ℂ} (ha : ‖a‖ = 1) : IsNilsequence (fun n => a ^ n * w n) := by
  rcases hw with ⟨s, hs⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hs1 : IsSStepNilsequence 1 w := by
      intro ε hε
      obtain ⟨d, hd⟩ := hs ε hε
      let d1 : BasicNilsequence 1 :=
        { G := d.G
          nilp := by
            rw [eq_top_iff, ← d.nilp]
            exact Subgroup.upperCentralSeries_mono d.G (Nat.zero_le 1)
          Γ := d.Γ
          F := d.F
          a := d.a
          u := d.u }
      exact ⟨d1, hd⟩
    exact ⟨1, hs1.mul_unit_pow le_rfl ha⟩
  · exact ⟨s, hs.mul_unit_pow (Nat.pos_of_ne_zero hs0) ha⟩

end ThreeCommuting
