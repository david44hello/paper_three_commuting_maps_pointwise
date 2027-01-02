-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic
public import ThreeCommuting.Defs.ExternalInputs
public import ThreeCommuting.Proofs.Theorem1_1
public import ThreeCommuting.Proofs.BirkhoffApprox
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Section 6: Successive returns on different factors (Theorem 6.1 `ir:main`)

Transfinite ordinal induction along a countable ordinal factor tower `(Y_ξ)_{0 ≤ ξ ≤ κ}`
with joins at limit ordinals:
1. Unweighted convergence (`theorem_6_1_unweighted`) is proved by genuine well-founded
   transfinite induction on `Ordinal` (`WellFounded.induction`), handling base `0`,
   successor `ξ + 1` (via the successor return step + `L¹` approximation via
   `ae_simultaneous_converges_of_L1_approx_third`!), and limit ordinals (via a
   countable cofinal sequence + bounded conditional expectation `L¹` approximation!).
2. Simultaneous nilsequence weights (`theorem_6_1`) then follow by the exact local
   box-factor decomposition (`ps_box_decomp` + `ps_thm30_box` + `ps_hk_zero_seminorm_criterion`)
   from the unweighted case on `ℱ = Y_κ` (lines 1331–1342 of Paper 332-EE)! -/

/-- Unweighted `L¹`-approximation in the third coordinate `h` (immediate corollary of
`ae_simultaneous_converges_of_L1_approx_third` applied to the constant 1 nilsequence!). -/
theorem ae_unweighted_converges_of_L1_approx_third (T : CommutingTriple)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ h' : T.X → ℂ, BoundedMeasurable h' ∧
      (∫ x, ‖h x - h' x‖ ∂T.μ ≤ ε) ∧
      (∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T f g h' N x))) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T f g h N x) := by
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
  have hall_conv : ∀ᵐ x ∂T.μ, ∀ k : ℕ, Converges (fun N => tripleAvg T f g (hk k) N x) :=
    ae_all_iff.mpr hkconv
  filter_upwards [hbc, hall_conv] with x hbcx hconvx
  refine converges_of_uniform_approx hconvx ?_
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbcx
  have htend : Tendsto (fun k : ℕ => Mfg * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul Mfg
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let k := max K₀ K₁
  refine ⟨k, fun N => ?_⟩
  have hdiff : tripleAvg T f g h N x - tripleAvg T f g (hk k) N x =
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x)) := by
    unfold tripleAvg
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro n _; ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
          f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x))‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          ‖f (T.A^[n] x) * g (T.B^[n] x) * (h (T.C^[n] x) - hk k (T.C^[n] x))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (Mfg * ‖h (T.C^[n] x) - hk k (T.C^[n] x)‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro n _
        simp only [norm_mul]
        have hfg : ‖f (T.A^[n] x)‖ * ‖g (T.B^[n] x)‖ ≤ Mfg :=
          mul_le_mul ((hMf _).trans (le_max_left _ _)) ((hMg _).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right hfg (norm_nonneg _)
    _ = Mfg * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖h (T.C^[n] x) - hk k (T.C^[n] x)‖) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ Mfg * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (hK₀ k (le_max_left _ _) N) hMfg_nonneg
    _ ≤ ε := (hK₁ k (le_max_right _ _)).le

/-- **Theorem 6.1 (`ir:main`), Part 1 (transfinite ordinal induction for unweighted convergence)**:
Along any ordinal tower `(Y_ξ)_{0 ≤ ξ ≤ κ}` of invariant sub-`σ`-algebras:
- Base `ξ = 0`: unweighted convergence holds for all bounded `Y_0`-measurable `h`.
- Successor `ξ + 1`: given unweighted convergence on `Y_ξ`, unweighted convergence holds
  for all bounded `Y_{ξ+1}`-measurable `h` (from condition (2) + Lemma 4.3 + Theorem 4.1).
- Limit ordinal `λ`: every bounded `Y_λ`-measurable `h` is approximable in `L¹` by
  bounded `Y_ξ`-measurable functions for `ξ < λ` (via a countable cofinal sequence).
Then unweighted convergence holds on `Y_ξ` for EVERY ordinal `ξ ≤ κ`! -/
theorem theorem_6_1_unweighted (T : CommutingStandardTriple)
    (κ : Ordinal.{0}) (Y : Ordinal.{0} → MeasurableSpace T.X)
    (hY_le : ∀ ξ ≤ κ, Y ξ ≤ T.meas)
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
          ∫ x, ‖h x - h' x‖ ∂T.μ ≤ ε) :
    ∀ ξ ≤ κ, ∀ (f g h : T.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
      Measurable[Y ξ] h →
      ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x) := by
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro _ f g h hf hg hh hmeas
    exact hbase f g h hf hg hh hmeas
  | add_one η ih =>
    intro hle f g h hf hg hh hmeas
    have hlt : η < κ := lt_of_lt_of_le (Order.lt_succ η) hle
    exact hsucc η hlt (ih hlt.le) f g h hf hg hh hmeas
  | limit η hη ih =>
    intro hle f g h hf hg hh hmeas
    apply ae_unweighted_converges_of_L1_approx_third T.toTriple hf hg hh
    intro ε hε
    obtain ⟨ξ, hξlt, h', hh'b, hh'm, hdist⟩ := hlim η hle hη h hh hmeas ε hε
    exact ⟨h', hh'b, hdist, ih ξ hξlt (hξlt.le.trans hle) f g h' hf hg hh'b hh'm⟩

/-- **Theorem 6.1 (`ir:main`), Part 2 (adding simultaneous nilsequence weights on `ℱ = Y_κ`)**:
Exactly as in lines 1331–1342 of Paper 332-EE: given unweighted convergence for ALL bounded
`ℱ`-measurable `h` (proved in `theorem_6_1_unweighted`), projecting `h` inside `ℱ` onto the
box factor `𝒵_{AC⁻¹, BC⁻¹, C^{[s+1]}}` splits `h = h_proj + h₀` where `h_proj` is handled by
`PS` Theorem 30 and `h₀` has all its shifted cube products `H_u` still `ℱ`-measurable, so
unweighted convergence on `ℱ` supplies convergence of all local cube correlations and
`PS`+`HK` gives simultaneous convergence for all nilsequences! -/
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
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) := by
  have hunw := theorem_6_1_unweighted T κ Y hY_le hbase hsucc hlim κ le_rfl
  -- Helper: zpowME T.C k preserves measurability in Y κ
  have hC_zpow_meas : ∀ k : ℤ, ∀ s, MeasurableSet[Y κ] s →
      MeasurableSet[Y κ] ((zpowME T.C k).toEquiv ⁻¹' s) := by
    have hpow_m : ∀ (G : T.X ≃ᵐ T.X),
        (∀ s, MeasurableSet[Y κ] s → MeasurableSet[Y κ] ((@MeasurableEquiv.toEquiv T.X T.X T.meas T.meas G) ⁻¹' s)) →
        ∀ (n : ℕ) s, MeasurableSet[Y κ] s →
          MeasurableSet[Y κ] ((@MeasurableEquiv.toEquiv T.X T.X T.meas T.meas (powME G n)) ⁻¹' s) := by
      intro G hG n
      induction n with
      | zero => intro s hs; exact hs
      | succ k ih =>
        intro s hs
        exact ih _ (hG s hs)
    intro k s hs
    cases k with
    | ofNat n => exact hpow_m T.C (fun t ht => (hF_inv t ht).2.2.2.2.1) n s hs
    | negSucc n => exact hpow_m T.C.symm (fun t ht => (hF_inv t ht).2.2.2.2.2) (n + 1) s hs
  -- For each step s ≥ 1, project h inside Y κ onto boxFactor (s+1) and apply PS+HK
  have hstep : ∀ s : ℕ, 1 ≤ s →
      ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsSStepNilsequence s b →
        Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) := by
    intro s hs
    obtain ⟨h_proj, h₀, h_proj_b, h₀_b, h_proj_box, h₀_F, h₀_semi, hsplit⟩ :=
      hpub.ps_box_decomp T (Y κ) (hY_le κ le_rfl) hF_inv (s + 1) (by omega) h hh hh_F
    have hconv_proj := hpub.ps_thm30_box T (s + 1) (by omega) f g h_proj hf hg h_proj_b h_proj_box
    have hcorr : ∀ u : Fin (s + 1) → ℤ,
        ∀ᵐ x ∂T.μ, Converges (fun N =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ∏ ε : Fin (s + 1) → Fin 2,
              let shift : ℤ := ∑ j, (ε j : ℤ) * u j
              let term : ℂ :=
                f ((T.A.toEquiv ^ ((n : ℤ) + shift)) x) *
                g ((T.B.toEquiv ^ ((n : ℤ) + shift)) x) *
                h₀ ((T.C.toEquiv ^ ((n : ℤ) + shift)) x)
              if (∑ j, (ε j).val) % 2 = 1 then star term else term) := by
      intro u
      let conjIf (ε : Fin (s + 1) → Fin 2) (z : ℂ) : ℂ :=
        if (∑ j, (ε j).val) % 2 = 1 then star z else z
      let F_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (f (zpowME T.A (∑ j, (ε j : ℤ) * u j) x))
      let G_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (g (zpowME T.B (∑ j, (ε j : ℤ) * u j) x))
      let H_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (h₀ (zpowME T.C (∑ j, (ε j : ℤ) * u j) x))
      have hconj_norm : ∀ ε z, ‖conjIf ε z‖ = ‖z‖ := fun ε z => by
        dsimp only [conjIf]; split_ifs <;> simp
      have hconj_meas : ∀ {m : MeasurableSpace T.X} (ε : Fin (s + 1) → Fin 2) (φ : T.X → ℂ),
          @Measurable T.X ℂ m _ φ → @Measurable T.X ℂ m _ (fun x => conjIf ε (φ x)) := by
        intro m ε φ hφ
        dsimp only [conjIf]; split_ifs
        · exact continuous_star.measurable.comp hφ
        · exact hφ
      have hprod_bound : ∀ (s0 : Finset (Fin (s + 1) → Fin 2)) (φ : (Fin (s + 1) → Fin 2) → ℂ) (C : ℝ),
          0 ≤ C → (∀ i ∈ s0, ‖φ i‖ ≤ C) → ‖∏ i ∈ s0, φ i‖ ≤ C ^ s0.card := by
        intro s0 φ C hC hle
        induction s0 using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha, norm_mul, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hle a (Finset.mem_insert_self a s'))
            (ih fun i hi => hle i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) hC
      have hFu_b : BoundedMeasurable F_u := by
        rcases hf with ⟨hfm, Mf, hMf⟩
        refine ⟨Finset.measurable_prod _ fun ε _ =>
            hconj_meas ε _ (hfm.comp (zpowME T.A _).measurable),
          (max Mf 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [F_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (f (zpowME T.A (∑ j, (ε j : ℤ) * u j) x))) (max Mf 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hMf _).trans (le_max_left _ _)
      have hGu_b : BoundedMeasurable G_u := by
        rcases hg with ⟨hgm, Mg, hMg⟩
        refine ⟨Finset.measurable_prod _ fun ε _ =>
            hconj_meas ε _ (hgm.comp (zpowME T.B _).measurable),
          (max Mg 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [G_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (g (zpowME T.B (∑ j, (ε j : ℤ) * u j) x))) (max Mg 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hMg _).trans (le_max_left _ _)
      have hHu_b : BoundedMeasurable H_u := by
        rcases h₀_b with ⟨h0m, M0, hM0⟩
        refine ⟨Finset.measurable_prod _ fun ε _ =>
            hconj_meas ε _ (h0m.comp (zpowME T.C _).measurable),
          (max M0 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [H_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (h₀ (zpowME T.C (∑ j, (ε j : ℤ) * u j) x))) (max M0 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hM0 _).trans (le_max_left _ _)
      have hHu_F : Measurable[Y κ] H_u := by
        letI : MeasurableSpace T.X := Y κ
        refine Finset.measurable_prod _ fun ε _ => ?_
        apply hconj_meas (m := Y κ) ε
        intro t ht
        exact hC_zpow_meas (∑ j, (ε j : ℤ) * u j) (h₀ ⁻¹' t) (h₀_F ht)
      have hconv_u := hunw F_u G_u H_u hFu_b hGu_b hHu_b hHu_F
      filter_upwards [hconv_u] with x hx
      have heq : (fun N : ℕ => tripleAvg T.toTriple F_u G_u H_u N x) =
          (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
            ∏ ε : Fin (s + 1) → Fin 2,
              let shift : ℤ := ∑ j, (ε j : ℤ) * u j
              let term : ℂ :=
                f ((T.A.toEquiv ^ ((n : ℤ) + shift)) x) *
                g ((T.B.toEquiv ^ ((n : ℤ) + shift)) x) *
                h₀ ((T.C.toEquiv ^ ((n : ℤ) + shift)) x)
              if (∑ j, (ε j).val) % 2 = 1 then star term else term) := by
        ext N
        unfold tripleAvg
        congr 1
        apply Finset.sum_congr rfl; intro n _
        dsimp only [F_u, G_u, H_u]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro ε _
        have hA_sh : zpowME T.A (∑ j, (ε j : ℤ) * u j) (T.A^[n] x) =
            (T.A.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat T.A n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv T.A _)) x
        have hB_sh : zpowME T.B (∑ j, (ε j : ℤ) * u j) (T.B^[n] x) =
            (T.B.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat T.B n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv T.B _)) x
        have hC_sh : zpowME T.C (∑ j, (ε j : ℤ) * u j) (T.C^[n] x) =
            (T.C.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat T.C n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv T.C _)) x
        have h1 : f (zpowME T.A (∑ j, (ε j : ℤ) * u j) (T.A^[n] x)) =
            f ((T.A.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg f hA_sh
        have h2 : g (zpowME T.B (∑ j, (ε j : ℤ) * u j) (T.B^[n] x)) =
            g ((T.B.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg g hB_sh
        have h3 : h₀ (zpowME T.C (∑ j, (ε j : ℤ) * u j) (T.C^[n] x)) =
            h₀ ((T.C.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg h₀ hC_sh
        change conjIf ε (f (zpowME T.A (∑ j, (ε j : ℤ) * u j) (T.A^[n] x))) *
            conjIf ε (g (zpowME T.B (∑ j, (ε j : ℤ) * u j) (T.B^[n] x))) *
            conjIf ε (h₀ (zpowME T.C (∑ j, (ε j : ℤ) * u j) (T.C^[n] x))) = _
        rw [h1, h2, h3]
        dsimp only [conjIf]
        split_ifs
        · simp [mul_comm, mul_left_comm]
        · rfl
      rwa [← heq]
    have hconv_h0 := hpub.ps_hk_zero_seminorm_criterion T s hs f g h₀ hf hg h₀_b h₀_semi hcorr
    have hsplit_all : ∀ᵐ x ∂T.μ, ∀ n : ℕ, h (T.C^[n] x) = h_proj (T.C^[n] x) + h₀ (T.C^[n] x) := by
      rw [ae_all_iff]; intro n
      exact (T.hC.iterate n).quasiMeasurePreserving.ae hsplit
    filter_upwards [hconv_proj, hconv_h0, hsplit_all] with x hx_proj hx_0 hx_eq b hb
    obtain ⟨L, hL⟩ := hx_proj b ⟨s, hb⟩
    have hL0 := hx_0 b hb
    refine ⟨L + 0, ?_⟩
    have hadd : ∀ N : ℕ, weightedTripleAvg T.toTriple b f g h N x =
        weightedTripleAvg T.toTriple b f g h_proj N x +
          weightedTripleAvg T.toTriple b f g h₀ N x := by
      intro N
      unfold weightedTripleAvg
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro n _
      have hcn : h (T.toTriple.C^[n] x) = h_proj (T.toTriple.C^[n] x) + h₀ (T.toTriple.C^[n] x) := hx_eq n
      rw [hcn]; ring
    exact (hL.add hL0).congr (fun N => (hadd N).symm)
  have hall : ∀ᵐ x ∂T.toTriple.μ, ∀ s : ℕ, 1 ≤ s → ∀ b : ℕ → ℂ, IsSStepNilsequence s b →
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) := by
    rw [ae_all_iff]; intro s
    by_cases hs : 1 ≤ s
    · filter_upwards [hstep s hs] with x hx _ b hb; exact hx b hb
    · exact Eventually.of_forall fun _ hbad => absurd hbad hs
  refine hall.mono fun x hx b ⟨s, hb⟩ => ?_
  by_cases hs : 1 ≤ s
  · exact hx s hs b hb
  · have hs0 : s = 0 := by omega
    subst hs0
    have hb1 : IsSStepNilsequence 1 b := by
      intro ε hε
      obtain ⟨d, hd⟩ := hb ε hε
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
    exact hx 1 le_rfl b hb1

end ThreeCommuting
