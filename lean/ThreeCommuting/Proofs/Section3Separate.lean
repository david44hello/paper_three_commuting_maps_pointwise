-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Proofs.Theorem1_1
public import ThreeCommuting.Proofs.BirkhoffApprox
public import ThreeCommuting.Defs.ExternalInputs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Section 3: Separate factors in the restricted positions
(Lemma 3.2 `sb:weighted`, Theorem 3.1 `sb:main`, and Theorem 1.3 `in:separate`) -/

/-- Build the triple `(A, B, A ∘ B)` from a `CommutingStandardTriple`. -/
def CommutingStandardTriple.withThirdAB (T : CommutingStandardTriple) :
    CommutingStandardTriple where
  X := T.X
  μ := T.μ
  A := T.A
  B := T.B
  C := T.mapT
  hA := T.hA
  hB := T.hB
  hC := T.hT
  commAB := T.commAB
  commAC := fun x => by
    change T.A (T.A (T.B x)) = T.A (T.B (T.A x))
    rw [T.commAB]
  commBC := fun x => by
    change T.B (T.A (T.B x)) = T.A (T.B (T.B x))
    rw [← T.commAB]

lemma CommutingStandardTriple.mapD_comm_A (T : CommutingStandardTriple) (x : T.X) :
    T.mapD (T.A x) = T.A (T.mapD x) := by
  change T.A (T.B.symm (T.A x)) = T.A (T.A (T.B.symm x))
  congr 1
  apply T.B.injective
  simp only [MeasurableEquiv.apply_symm_apply]
  rw [← T.commAB (T.B.symm x), MeasurableEquiv.apply_symm_apply]

lemma CommutingStandardTriple.mapD_comm_B (T : CommutingStandardTriple) (x : T.X) :
    T.mapD (T.B x) = T.B (T.mapD x) := by
  change T.A (T.B.symm (T.B x)) = T.B (T.A (T.B.symm x))
  rw [MeasurableEquiv.symm_apply_apply, ← T.commAB (T.B.symm x), MeasurableEquiv.apply_symm_apply]

lemma CommutingStandardTriple.mapD_comm_T (T : CommutingStandardTriple) (x : T.X) :
    T.mapD (T.mapT x) = T.mapT (T.mapD x) := by
  change T.mapD (T.A (T.B x)) = T.A (T.B (T.mapD x))
  rw [T.mapD_comm_A, T.mapD_comm_B]

/-- **Lemma 3.2 (`sb:weighted`), Step 1 (`D`-invariant case)**:
If `h` is bounded measurable and strictly `D`-invariant (`Measurable[invariantSigma T.mapD] h`),
then for all bounded measurable `f, g`, the averages of `w_n f(A^n x) g(B^n x) h((AB)^n x)`
converge a.e. simultaneously for all nilsequences `w`. -/
theorem lemma_3_2_invariant (T : CommutingStandardTriple) (hfin : FiniteJumpEstimate)
    (hpub : Section3PublishedInputs)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) (hh_inv : Measurable[invariantSigma T.mapD] h) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h N x) := by
  let TAB := T.withThirdAB
  -- Check invariance of `invariantSigma T.mapD` under A, B, T = AB
  have hinv_D :
      let eA := @MeasurableEquiv.toEquiv TAB.X TAB.X TAB.meas TAB.meas TAB.A
      let eB := @MeasurableEquiv.toEquiv TAB.X TAB.X TAB.meas TAB.meas TAB.B
      let eC := @MeasurableEquiv.toEquiv TAB.X TAB.X TAB.meas TAB.meas TAB.C
      ∀ s, MeasurableSet[invariantSigma T.mapD] s →
        MeasurableSet[invariantSigma T.mapD] (eA ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (eA.symm ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (eB ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (eB.symm ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (eC ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (eC.symm ⁻¹' s) := by
    intro eA eB eC s ⟨hs_m, hs_D⟩
    have mk_inv : ∀ (G : T.X ≃ᵐ T.X), (∀ x, T.mapD (G x) = G (T.mapD x)) →
        MeasurableSet[invariantSigma T.mapD] (G.toEquiv ⁻¹' s) ∧
        MeasurableSet[invariantSigma T.mapD] (G.toEquiv.symm ⁻¹' s) := by
      intro G hG
      refine ⟨⟨G.measurable hs_m, ?_⟩, ⟨G.symm.measurable hs_m, ?_⟩⟩
      · ext x
        change G (T.mapD x) ∈ s ↔ G x ∈ s
        rw [← hG x]
        have hx : T.mapD (G x) ∈ s ↔ G x ∈ T.mapD ⁻¹' s := Iff.rfl
        rw [hx, hs_D]
      · ext x
        change G.symm (T.mapD x) ∈ s ↔ G.symm x ∈ s
        have hGsymm : T.mapD (G.symm x) = G.symm (T.mapD x) := by
          apply G.injective
          rw [← hG, MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
        rw [← hGsymm]
        have hx : T.mapD (G.symm x) ∈ s ↔ G.symm x ∈ T.mapD ⁻¹' s := Iff.rfl
        rw [hx, hs_D]
    exact ⟨(mk_inv T.A T.mapD_comm_A).1, (mk_inv T.A T.mapD_comm_A).2,
      (mk_inv T.B T.mapD_comm_B).1, (mk_inv T.B T.mapD_comm_B).2,
      (mk_inv T.mapT T.mapD_comm_T).1, (mk_inv T.mapT T.mapD_comm_T).2⟩
  -- For each step s ≥ 1, prove simultaneous convergence for all s-step nilsequences
  have hstep : ∀ s : ℕ, 1 ≤ s →
      ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsSStepNilsequence s w →
        Converges (fun N => weightedTripleAvg TAB.toTriple w f g h N x) := by
    intro s hs
    obtain ⟨h_proj, h₀, h_proj_b, h₀_b, h_proj_box, h₀_inv, h₀_semi, hsplit⟩ :=
      hpub.ps_box_decomp TAB (invariantSigma T.mapD) (invariantSigma_le T.mapD) hinv_D
        (s + 1) (by omega) h hh hh_inv
    -- Part 1: h_proj is covered by PS Theorem 30
    have hconv_proj := hpub.ps_thm30_box TAB (s + 1) (by omega) f g h_proj hf hg h_proj_b h_proj_box
    -- Part 2: h₀ is D-invariant, so every shifted cube product H_u is D-invariant,
    -- hence our Theorem 1.1 (`theorem_1_1_from_finite`) proves convergence of all cube correlations!
    have h₀_eq_D : ∀ x, h₀ (T.mapD x) = h₀ x := by
      intro x
      have hpre : MeasurableSet[invariantSigma T.mapD] (h₀ ⁻¹' {h₀ x}) :=
        h₀_inv (measurableSet_singleton (h₀ x))
      have hmem : x ∈ T.mapD ⁻¹' (h₀ ⁻¹' {h₀ x}) := by
        rw [hpre.2]; rfl
      exact hmem
    have h₀_AB : ∀ x, h₀ (T.A x) = h₀ (T.B x) := by
      intro x
      have := h₀_eq_D (T.B x)
      simpa [CommutingStandardTriple.mapD] using this
    have hcorr : ∀ u : Fin (s + 1) → ℤ,
        ∀ᵐ x ∂TAB.μ, Converges (fun N =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ∏ ε : Fin (s + 1) → Fin 2,
              let shift : ℤ := ∑ j, (ε j : ℤ) * u j
              let term : ℂ :=
                f ((TAB.A.toEquiv ^ ((n : ℤ) + shift)) x) *
                g ((TAB.B.toEquiv ^ ((n : ℤ) + shift)) x) *
                h₀ ((TAB.C.toEquiv ^ ((n : ℤ) + shift)) x)
              if (∑ j, (ε j).val) % 2 = 1 then star term else term) := by
      intro u
      let conjIf (ε : Fin (s + 1) → Fin 2) (z : ℂ) : ℂ :=
        if (∑ j, (ε j).val) % 2 = 1 then star z else z
      let F_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (f (zpowME TAB.A (∑ j, (ε j : ℤ) * u j) x))
      let G_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (g (zpowME TAB.B (∑ j, (ε j : ℤ) * u j) x))
      let H_u : T.X → ℂ := fun x =>
        ∏ ε : Fin (s + 1) → Fin 2,
          conjIf ε (h₀ (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) x))
      have hconj_norm : ∀ ε z, ‖conjIf ε z‖ = ‖z‖ := fun ε z => by
        dsimp only [conjIf]; split_ifs <;> simp
      have hconj_meas : ∀ ε (φ : T.X → ℂ), Measurable φ → Measurable (fun x => conjIf ε (φ x)) := by
        intro ε φ hφ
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
            hconj_meas ε _ (hfm.comp (zpowME TAB.A _).measurable),
          (max Mf 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [F_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (f (zpowME TAB.A (∑ j, (ε j : ℤ) * u j) x))) (max Mf 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hMf _).trans (le_max_left _ _)
      have hGu_b : BoundedMeasurable G_u := by
        rcases hg with ⟨hgm, Mg, hMg⟩
        refine ⟨Finset.measurable_prod _ fun ε _ =>
            hconj_meas ε _ (hgm.comp (zpowME TAB.B _).measurable),
          (max Mg 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [G_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (g (zpowME TAB.B (∑ j, (ε j : ℤ) * u j) x))) (max Mg 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hMg _).trans (le_max_left _ _)
      have hHu_b : BoundedMeasurable H_u := by
        rcases h₀_b with ⟨h0m, M0, hM0⟩
        refine ⟨Finset.measurable_prod _ fun ε _ =>
            hconj_meas ε _ (h0m.comp (zpowME TAB.C _).measurable),
          (max M0 1) ^ (Fintype.card (Fin (s + 1) → Fin 2)), fun x => ?_⟩
        simpa [H_u] using hprod_bound Finset.univ
          (fun ε => conjIf ε (h₀ (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) x))) (max M0 1)
          (by positivity) fun ε _ => by rw [hconj_norm]; exact (hM0 _).trans (le_max_left _ _)
      have hHu_AB : ∀ᵐ x ∂TAB.μ, H_u (TAB.A x) = H_u (TAB.B x) := by
        refine Eventually.of_forall fun x => ?_
        dsimp only [H_u]
        apply Finset.prod_congr rfl; intro ε _
        congr 1
        have h1 : zpowME TAB.C (∑ j, (ε j : ℤ) * u j) (TAB.A x) =
            TAB.A (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) x) := by
          rw [← zpowME_one TAB.A, zpowME_comm (fun y => (TAB.commAC y).symm), zpowME_one]
        have h2 : zpowME TAB.C (∑ j, (ε j : ℤ) * u j) (TAB.B x) =
            TAB.B (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) x) := by
          rw [← zpowME_one TAB.B, zpowME_comm (fun y => (TAB.commBC y).symm), zpowME_one]
        rw [h1, h2]
        exact h₀_AB _
      have hHu_C : ∀ᵐ x ∂TAB.μ, H_u (TAB.C x) = H_u (TAB.A (TAB.B x)) :=
        Eventually.of_forall fun _ => rfl
      have h11 := theorem_1_1_from_finite TAB.toTriple hfin hFu_b hGu_b hHu_b hHu_AB hHu_C
      filter_upwards [h11] with x hx
      -- Identify tripleAvg TAB.toTriple F_u G_u H_u with the cube correlation average!
      have heq : (fun N : ℕ => tripleAvg TAB.toTriple F_u G_u H_u N x) =
          (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) N,
            ∏ ε : Fin (s + 1) → Fin 2,
              let shift : ℤ := ∑ j, (ε j : ℤ) * u j
              let term : ℂ :=
                f ((TAB.A.toEquiv ^ ((n : ℤ) + shift)) x) *
                g ((TAB.B.toEquiv ^ ((n : ℤ) + shift)) x) *
                h₀ ((TAB.C.toEquiv ^ ((n : ℤ) + shift)) x)
              if (∑ j, (ε j).val) % 2 = 1 then star term else term) := by
        ext N
        unfold tripleAvg
        congr 1
        apply Finset.sum_congr rfl; intro n _
        dsimp only [F_u, G_u, H_u]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro ε _
        have hA_sh : zpowME TAB.A (∑ j, (ε j : ℤ) * u j) (TAB.A^[n] x) =
            (TAB.A.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat TAB.A n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv TAB.A _)) x
        have hB_sh : zpowME TAB.B (∑ j, (ε j : ℤ) * u j) (TAB.B^[n] x) =
            (TAB.B.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat TAB.B n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv TAB.B _)) x
        have hC_sh : zpowME TAB.C (∑ j, (ε j : ℤ) * u j) (TAB.C^[n] x) =
            (TAB.C.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x := by
          rw [← zpowME_coe_nat TAB.C n, ← zpowME_add, add_comm]
          exact congrFun (congrArg DFunLike.coe (zpowME_toEquiv TAB.C _)) x
        dsimp only [CommutingStandardTriple.toTriple]
        have h1 : f (zpowME TAB.A (∑ j, (ε j : ℤ) * u j) (TAB.A^[n] x)) =
            f ((TAB.A.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg f hA_sh
        have h2 : g (zpowME TAB.B (∑ j, (ε j : ℤ) * u j) (TAB.B^[n] x)) =
            g ((TAB.B.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg g hB_sh
        have h3 : h₀ (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) (TAB.C^[n] x)) =
            h₀ ((TAB.C.toEquiv ^ ((n : ℤ) + ∑ j, (ε j : ℤ) * u j)) x) := congrArg h₀ hC_sh
        change conjIf ε (f (zpowME TAB.A (∑ j, (ε j : ℤ) * u j) (TAB.A^[n] x))) *
            conjIf ε (g (zpowME TAB.B (∑ j, (ε j : ℤ) * u j) (TAB.B^[n] x))) *
            conjIf ε (h₀ (zpowME TAB.C (∑ j, (ε j : ℤ) * u j) (TAB.C^[n] x))) = _
        rw [h1, h2, h3]
        dsimp only [conjIf]
        split_ifs
        · simp [mul_assoc, mul_comm, mul_left_comm]
        · rfl
      rwa [← heq]
    have hconv_h0 := hpub.ps_hk_zero_seminorm_criterion TAB s hs f g h₀ hf hg h₀_b h₀_semi hcorr
    -- Combine h_proj + h₀ = h along all iterates of TAB.C
    have hsplit_all : ∀ᵐ x ∂TAB.μ, ∀ n : ℕ, h (TAB.C^[n] x) = h_proj (TAB.C^[n] x) + h₀ (TAB.C^[n] x) := by
      rw [ae_all_iff]; intro n
      exact (TAB.hC.iterate n).quasiMeasurePreserving.ae hsplit
    have hcomb : ∀ᵐ x ∂TAB.μ, ∀ w : ℕ → ℂ, IsSStepNilsequence s w →
        Converges (fun N => weightedTripleAvg TAB.toTriple w f g h N x) := by
      filter_upwards [hconv_proj, hconv_h0, hsplit_all] with x hx_proj hx_0 hx_eq w hw
      obtain ⟨L, hL⟩ := hx_proj w ⟨s, hw⟩
      have hL0 := hx_0 w hw
      refine ⟨L + 0, ?_⟩
      have hadd : ∀ N : ℕ, weightedTripleAvg TAB.toTriple w f g h N x =
          weightedTripleAvg TAB.toTriple w f g h_proj N x +
            weightedTripleAvg TAB.toTriple w f g h₀ N x := by
        intro N
        unfold weightedTripleAvg
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro n _
        have hstep_eq : h (TAB.toTriple.C^[n] x) =
            h_proj (TAB.toTriple.C^[n] x) + h₀ (TAB.toTriple.C^[n] x) := hx_eq n
        rw [hstep_eq]; ring
      exact (hL.add hL0).congr (fun N => (hadd N).symm)
    exact hcomb
  -- Intersect over all s ≥ 1
  have hall : ∀ᵐ x ∂TAB.toTriple.μ, ∀ s : ℕ, 1 ≤ s → ∀ w : ℕ → ℂ, IsSStepNilsequence s w →
      Converges (fun N => weightedTripleAvg TAB.toTriple w f g h N x) := by
    rw [ae_all_iff]; intro s
    by_cases hs : 1 ≤ s
    · filter_upwards [hstep s hs] with x hx _ w hw; exact hx w hw
    · exact Eventually.of_forall fun _ hbad => absurd hbad hs
  refine hall.mono fun x hx w ⟨s, hw⟩ => ?_
  by_cases hs : 1 ≤ s
  · exact hx s hs w hw
  · have hs0 : s = 0 := by omega
    subst hs0
    have hw1 : IsSStepNilsequence 1 w := by
      intro ε hε
      obtain ⟨d, hd⟩ := hw ε hε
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
    exact hx 1 le_rfl w hw1

/-- **Lemma 3.2 (`sb:weighted`), Step 2 (single `D`-eigenfunction via Haar circle lift)**:
If `h` is bounded measurable and satisfies `h (D x) = a * h x` everywhere with `‖a‖ = 1`,
then the weighted averages converge a.e. simultaneously for all nilsequences. -/
theorem lemma_3_2_eigenfn (T : CommutingStandardTriple) (hfin : FiniteJumpEstimate)
    (hpub : Section3PublishedInputs)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) {a : ℂ} (ha : ‖a‖ = 1)
    (heig : ∀ x, h (T.mapD x) = a * h x) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h N x) := by
  -- Find θ : AddCircle (1 : ℝ) with (AddCircle.toCircle θ : ℂ) = a
  let θ : AddCircle (1 : ℝ) := ((Complex.arg a / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have hθ_eq : (AddCircle.toCircle θ : ℂ) = a := by
    simp only [θ, AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show (2 * Real.pi / 1 * (Complex.arg a / (2 * Real.pi)) : ℝ) = Complex.arg a by
      field_simp [hpi]]
    have hpolar := Complex.norm_mul_exp_arg_mul_I a
    rw [ha, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  -- Product standard probability space X × AddCircle 1 with A'(x, z) = (A x, z - θ), B'(x, z) = (B x, z)
  let A' : (T.X × AddCircle (1 : ℝ)) ≃ᵐ (T.X × AddCircle (1 : ℝ)) :=
    T.A.prodCongr (MeasurableEquiv.addRight (-θ))
  let B' : (T.X × AddCircle (1 : ℝ)) ≃ᵐ (T.X × AddCircle (1 : ℝ)) :=
    T.B.prodCongr (MeasurableEquiv.refl (AddCircle (1 : ℝ)))
  let C' : (T.X × AddCircle (1 : ℝ)) ≃ᵐ (T.X × AddCircle (1 : ℝ)) :=
    T.C.prodCongr (MeasurableEquiv.refl (AddCircle (1 : ℝ)))
  let T' : CommutingStandardTriple :=
    { X := T.X × AddCircle (1 : ℝ)
      μ := T.μ.prod AddCircle.haarAddCircle
      A := A'
      B := B'
      C := C'
      hA := T.hA.prod (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle (-θ))
      hB := T.hB.prod (MeasurePreserving.id _)
      hC := T.hC.prod (MeasurePreserving.id _)
      commAB := fun ⟨x, z⟩ => Prod.ext (T.commAB x) rfl
      commAC := fun ⟨x, z⟩ => Prod.ext (T.commAC x) rfl
      commBC := fun ⟨x, z⟩ => Prod.ext (T.commBC x) rfl }
  let f' : T'.X → ℂ := fun p => f p.1
  let g' : T'.X → ℂ := fun p => g p.1
  let h' : T'.X → ℂ := fun p => h p.1 * (AddCircle.toCircle p.2 : ℂ)
  have hf' : BoundedMeasurable f' := ⟨hf.1.comp measurable_fst, hf.2.choose, fun p => hf.2.choose_spec p.1⟩
  have hg' : BoundedMeasurable g' := ⟨hg.1.comp measurable_fst, hg.2.choose, fun p => hg.2.choose_spec p.1⟩
  have hh' : BoundedMeasurable h' := by
    rcases hh with ⟨hhm, Mh, hMh⟩
    refine ⟨(hhm.comp measurable_fst).mul
      ((continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable.comp measurable_snd),
      Mh, fun p => ?_⟩
    simp only [h', norm_mul, Circle.norm_coe, mul_one]
    exact hMh p.1
  have hh'_eq : ∀ p : T'.X, h' (T'.mapD p) = h' p := by
    rintro ⟨x, z⟩
    change h (T.mapD x) * (AddCircle.toCircle (z + -θ) : ℂ) = h x * (AddCircle.toCircle z : ℂ)
    rw [heig x]
    have hadd_c : AddCircle.toCircle (z + -θ) = AddCircle.toCircle z * (AddCircle.toCircle θ)⁻¹ := by
      rw [AddCircle.toCircle_add, AddCircle.toCircle_neg]
    rw [hadd_c, Circle.coe_mul, Circle.coe_inv_eq_conj, hθ_eq]
    have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; norm_num at ha
    have hconj : star a = a⁻¹ := by
      have hmul : a * star a = 1 := by
        change a * starRingEnd ℂ a = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    change a * h x * ((AddCircle.toCircle z : ℂ) * star a) = h x * (AddCircle.toCircle z : ℂ)
    rw [hconj]
    calc a * h x * ((AddCircle.toCircle z : ℂ) * a⁻¹)
        = (a * a⁻¹) * (h x * (AddCircle.toCircle z : ℂ)) := by ring
      _ = h x * (AddCircle.toCircle z : ℂ) := by rw [mul_inv_cancel₀ ha0, one_mul]
  have hh'_inv : Measurable[invariantSigma T'.mapD] h' := by
    intro s hs
    refine ⟨hh'.1 hs, ?_⟩
    ext p
    change h' (T'.mapD p) ∈ s ↔ h' p ∈ s
    rw [hh'_eq p]
  have hprod_conv := lemma_3_2_invariant T' hfin hpub hf' hg' hh' hh'_inv
  -- Apply Fubini (`Measure.ae_ae_of_ae_prod`) to pick a good z for a.e. x!
  have hgood_x : ∀ᵐ x ∂T.μ, ∃ z : AddCircle (1 : ℝ),
      ∀ w' : ℕ → ℂ, IsNilsequence w' →
        Converges (fun N => weightedTripleAvg T'.withThirdAB.toTriple w' f' g' h' N (x, z)) := by
    have hfub : ∀ᵐ x ∂T.μ, ∀ᵐ z ∂AddCircle.haarAddCircle,
        ∀ w' : ℕ → ℂ, IsNilsequence w' →
          Converges (fun N => weightedTripleAvg T'.withThirdAB.toTriple w' f' g' h' N (x, z)) :=
      Measure.ae_ae_of_ae_prod hprod_conv
    refine hfub.mono fun x hxz => ?_
    exact hxz.exists
  refine hgood_x.mono fun x hx_ex w hw => ?_
  rcases hx_ex with ⟨z, hz⟩
  have hw' : IsNilsequence (fun n => a ^ n * w n) := hw.mul_unit_pow ha
  obtain ⟨L, hL⟩ := hz (fun n => a ^ n * w n) hw'
  have hz_ne : (AddCircle.toCircle z : ℂ) ≠ 0 := by
    intro h0
    have hnorm : ‖(AddCircle.toCircle z : ℂ)‖ = 1 := Circle.norm_coe _
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨(AddCircle.toCircle z : ℂ)⁻¹ * L, ?_⟩
  have hiter_eq : ∀ n : ℕ,
      (T'.A^[n] (x, z)).1 = T.A^[n] x ∧
      (T'.B^[n] (x, z)).1 = T.B^[n] x ∧
      (T'.mapT^[n] (x, z)) = (T.mapT^[n] x, z + n • (-θ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change T.A (T'.A^[k] (x, z)).1 = T.A (T.A^[k] x)
        rw [ih.1]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change T.B (T'.B^[k] (x, z)).1 = T.B (T.B^[k] x)
        rw [ih.2.1]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2.2]
        change (T.A (T.B (T.mapT^[k] x)), (z + k • (-θ)) + (-θ)) =
          (T.mapT (T.mapT^[k] x), z + (k + 1) • (-θ))
        refine Prod.ext rfl ?_
        rw [succ_nsmul, add_assoc]
  have hscale : (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h N x) =
      fun N => (AddCircle.toCircle z : ℂ)⁻¹ *
        weightedTripleAvg T'.withThirdAB.toTriple (fun n => a ^ n * w n) f' g' h' N (x, z) := by
    ext N
    unfold weightedTripleAvg
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    have ⟨h1, h2, h3⟩ := hiter_eq n
    have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; norm_num at ha
    have hrot : (AddCircle.toCircle (z + n • (-θ)) : ℂ) = (AddCircle.toCircle z : ℂ) * (a ^ n)⁻¹ := by
      have h1 : AddCircle.toCircle (z + n • (-θ)) = AddCircle.toCircle z * (AddCircle.toCircle (-θ)) ^ n := by
        rw [AddCircle.toCircle_add, AddCircle.toCircle_nsmul]
      rw [h1, Circle.coe_mul]
      congr 1
      have hpow : ∀ k : ℕ, ((AddCircle.toCircle (-θ) ^ k : Circle) : ℂ) = ((AddCircle.toCircle (-θ) : ℂ)) ^ k := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ, pow_succ, Circle.coe_mul, ihk]
      rw [hpow n, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, hθ_eq]
      have hconj : star a = a⁻¹ := by
        have hmul : a * star a = 1 := by
          change a * starRingEnd ℂ a = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
        exact eq_inv_of_mul_eq_one_right hmul
      change (star a) ^ n = (a ^ n)⁻¹
      rw [hconj, inv_pow]
    change w n * f (T.A^[n] x) * g (T.B^[n] x) * h (T.mapT^[n] x) =
      (AddCircle.toCircle z : ℂ)⁻¹ *
        (a ^ n * w n * f (T'.A^[n] (x, z)).1 * g (T'.B^[n] (x, z)).1 *
          (h (T'.mapT^[n] (x, z)).1 * (AddCircle.toCircle (T'.mapT^[n] (x, z)).2 : ℂ)))
    rw [h1, h2, h3, hrot]
    have hcancel1 : (AddCircle.toCircle z : ℂ)⁻¹ * (AddCircle.toCircle z : ℂ) = 1 := inv_mul_cancel₀ hz_ne
    have hcancel2 : a ^ n * (a ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n ha0)
    calc w n * f (T.A^[n] x) * g (T.B^[n] x) * h (T.mapT^[n] x)
        = ((AddCircle.toCircle z : ℂ)⁻¹ * (AddCircle.toCircle z : ℂ)) *
          (a ^ n * (a ^ n)⁻¹) * (w n * f (T.A^[n] x) * g (T.B^[n] x) * h (T.mapT^[n] x)) := by
            rw [hcancel1, hcancel2, one_mul, one_mul]
      _ = (AddCircle.toCircle z : ℂ)⁻¹ *
          (a ^ n * w n * f (T.A^[n] x) * g (T.B^[n] x) *
            (h (T.mapT^[n] x) * ((AddCircle.toCircle z : ℂ) * (a ^ n)⁻¹))) := by ring
  rw [hscale]
  exact hL.const_mul _

/-- **Lemma 3.2 (`sb:weighted`)**: Full statement for any bounded measurable function `h`
in the `L¹`-closure of finite linear combinations of bounded unit-eigenvalue eigenfunctions
of `D = AB⁻¹` (which is the `L²`-span characterization of the pure point factor of `D`). -/
theorem lemma_3_2 (T : CommutingStandardTriple) (hfin : FiniteJumpEstimate)
    (hpub : Section3PublishedInputs)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hspan : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → T.X → ℂ) (a : Fin m → ℂ),
      (∀ i, BoundedMeasurable (u i) ∧ ‖a i‖ = 1 ∧ ∀ x, u i (T.mapD x) = a i * u i x) ∧
      ∫ x, ‖h x - ∑ i, c i * u i x‖ ∂T.μ ≤ ε) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h N x) := by
  apply ae_simultaneous_converges_of_L1_approx_third T.withThirdAB.toTriple hf hg hh
  intro ε hε
  obtain ⟨m, c, u, a, hu, hdist⟩ := hspan ε hε
  let h' : T.X → ℂ := fun x => ∑ i, c i * u i x
  have hh'_b : BoundedMeasurable h' := by
    refine ⟨Finset.measurable_sum _ fun i _ => measurable_const.mul (hu i).1.1,
      ∑ i : Fin m, ‖c i‖ * max ((hu i).1.2.choose) 0, fun x => ?_⟩
    calc ‖∑ i, c i * u i x‖ ≤ ∑ i, ‖c i * u i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * max ((hu i).1.2.choose) 0 := by
          apply Finset.sum_le_sum; intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (((hu i).1.2.choose_spec x).trans (le_max_left _ _)) (norm_nonneg _)
  have hconv_each : ∀ i : Fin m, ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g (u i) N x) :=
    fun i => lemma_3_2_eigenfn T hfin hpub hf hg (hu i).1 (hu i).2.1 (hu i).2.2
  have hconv_all : ∀ᵐ x ∂T.μ, ∀ i : Fin m, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g (u i) N x) :=
    ae_all_iff.mpr hconv_each
  refine ⟨h', hh'_b, hdist, ?_⟩
  filter_upwards [hconv_all] with x hx w hw
  have hsum_eq : (fun N => weightedTripleAvg T.withThirdAB.toTriple w f g h' N x) =
      fun N => ∑ i : Fin m, c i * weightedTripleAvg T.withThirdAB.toTriple w f g (u i) N x := by
    ext N
    unfold weightedTripleAvg
    simp only [h']
    have hrhs : ∑ i : Fin m, c i * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          w n * f (T.withThirdAB.toTriple.A^[n] x) * g (T.withThirdAB.toTriple.B^[n] x) *
            u i (T.withThirdAB.toTriple.C^[n] x)) =
        (N : ℂ)⁻¹ * ∑ i : Fin m, ∑ n ∈ Finset.Icc 1 N,
          c i * (w n * f (T.withThirdAB.toTriple.A^[n] x) * g (T.withThirdAB.toTriple.B^[n] x) *
            u i (T.withThirdAB.toTriple.C^[n] x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [mul_left_comm, Finset.mul_sum]
    rw [hrhs, Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum_eq]
  choose L hL using fun i => hx i w hw
  have hsum_tend : ∀ S : Finset (Fin m),
      Tendsto (fun N => ∑ i ∈ S, c i * weightedTripleAvg T.withThirdAB.toTriple w f g (u i) N x)
        atTop (𝓝 (∑ i ∈ S, c i * L i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert i s hi ih =>
      have : (fun N => ∑ j ∈ insert i s, c j * weightedTripleAvg T.withThirdAB.toTriple w f g (u j) N x) =
          fun N => c i * weightedTripleAvg T.withThirdAB.toTriple w f g (u i) N x +
            ∑ j ∈ s, c j * weightedTripleAvg T.withThirdAB.toTriple w f g (u j) N x := by
        ext N; exact Finset.sum_insert hi
      rw [this, Finset.sum_insert hi]
      exact ((hL i).const_mul (c i)).add ih
  exact ⟨∑ i, c i * L i, hsum_tend Finset.univ⟩

/-- **Theorem 3.1 (`sb:main`)**: Pointwise a.e. convergence simultaneously for all
nilsequence weights `w` with arbitrary bounded `f, g` and `q ≥ 1` further commuting maps
`S_1, ..., S_q`, each with `h_i` in the maximal `S_i`-distal extension `ℳ_i` of `𝒴_i ∨ 𝒞_i`. -/
theorem theorem_3_1 (hfin : FiniteJumpEstimate) (hpub : Section3PublishedInputs)
    {q : ℕ} (M : CommutingMultiSystem q) (f g : M.X → ℂ) (h : Fin q → M.X → ℂ)
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : ∀ i, BoundedMeasurable (h i) ∧
      Measurable[maxDistalExt M.μ (M.S i)
        (jointPurePointFactor M.μ M.mapD (M.mapE i) ⊔
          directionalBoxFactor M.μ M.A M.B (M.S i))] (h i)) :
    ∀ᵐ x ∂M.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedMultiAvg M.A M.B M.S w f g h N x) := by
  have hbase_eig : ∀ (T' : CommutingStandardTriple) (f' g' h' : T'.X → ℂ) (a : ℂ),
      BoundedMeasurable f' → BoundedMeasurable g' → BoundedMeasurable h' →
      ‖a‖ = 1 → (∀ x, h' (T'.mapD x) = a * h' x) →
      ∀ᵐ x ∂T'.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            w n * f' (T'.A^[n] x) * g' (T'.B^[n] x) * h' (T'.mapT^[n] x)) :=
    fun T' f' g' h' a hf' hg' hh' ha heig =>
      lemma_3_2_eigenfn T' hfin hpub hf' hg' hh' ha heig
  exact hpub.ps_thm48_distal_lift (hpub.ps_cfh_coupled_squares hbase_eig) M f g h hf hg hh

/-- **Theorem 1.3 (`in:separate`)**: Special case `q = 1, S_1 = C` of Theorem 3.1 (`sb:main`). -/
theorem theorem_1_3 (hfin : FiniteJumpEstimate) (hpub : Section3PublishedInputs)
    (T : CommutingStandardTriple) {f g h : T.X → ℂ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hh : BoundedMeasurable h)
    (hh_meas : Measurable[maxDistalExt T.μ T.C
      (jointPurePointFactor T.μ T.mapD T.mapE ⊔
        directionalBoxFactor T.μ T.A T.B T.C)] h) :
    ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
      Converges (fun N => weightedTripleAvg T.toTriple w f g h N x) := by
  have h31 := theorem_3_1 hfin hpub T.toMulti1 f g (fun _ => h) hf hg (fun _ => ⟨hh, hh_meas⟩)
  filter_upwards [h31] with x hx w hw
  have heq : (fun N => weightedTripleAvg T.toTriple w f g h N x) =
      fun N => weightedMultiAvg T.toMulti1.A T.toMulti1.B T.toMulti1.S w f g (fun _ => h) N x := by
    ext N
    unfold weightedTripleAvg weightedMultiAvg
    congr 1; apply Finset.sum_congr rfl; intro n _
    simp only [CommutingStandardTriple.toMulti1, CommutingStandardTriple.toTriple,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    rfl
  rw [heq]
  exact hx w hw

end ThreeCommuting
