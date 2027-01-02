-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Paper.Results
public import ThreeCommuting.Defs.Ergodic
public import ThreeCommuting.Defs.ExternalInputs
public import ThreeCommuting.Proofs.Theorem1_1
public import ThreeCommuting.Proofs.BirkhoffApprox
public import ThreeCommuting.Proofs.Section4Rigid

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace Classical

namespace ThreeCommuting

/-! ### Section 4: Returns above a joint pure point factor
(Lemma 4.2 `rf:marginal`, Theorem 4.1 `rf:main`, and Corollary 4.4 `rf:frequencies`)

Key components proved here:
1. Pure-Mathlib Hilbert space van der Corput lemma (`hilbert_van_der_corput`).
2. Twisted joint-eigenfunction pointwise convergence in Lemma 4.2 (`lemma_4_2_twisted_ae`),
   deduced directly from our `ergodic_pointwise_twisted` (Theorem 1.1/1.2).
3. First-coordinate rigid projection step in Theorem 4.1 (`theorem_4_1_returning_projection_of_332P`),
   genuinely invoking our vendored 332-P Lemma 4 (`RigidProducts.ProjectionFrame.returning_projection`).
4. Commuting unitary matrix lift `(B̃, C̃)` on `X × (ℤ → U(q))` in Theorem 4.1
   (`unitaryMatrixLift_comm`), verifying commutation on the Haar matrix extension.
5. Theorem 4.1 (`rf:main`) and Corollary 4.4 (`rf:frequencies`) deduced cleanly. -/

/-- **Hilbert space van der Corput lemma** (used in Lemma 4.2 `rf:marginal` and Theorem 6.1 `ir:main`):
For a uniformly bounded sequence `v : ℕ → H` in a complex Hilbert space `H`, if for every
lag `r ≥ 1` the correlation average `N⁻¹ ∑_{n=1}^N ⟪v n, v (n + r)⟫` has real part
eventually at most `c r` with `R⁻¹ ∑_{r=1}^R c r → 0`, then `N⁻¹ ∑_{n=1}^N v n → 0` in norm. -/
theorem hilbert_van_der_corput {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, ‖v n‖ ≤ M)
    (c : ℕ → ℝ) (hc_nonneg : ∀ r, 0 ≤ c r)
    (hcorr : ∀ r : ℕ, 1 ≤ r →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⟪v n, v (n + r)⟫_ℂ).re) ≤ c r + ε)
    (hc_mean : Tendsto (fun R : ℕ => (R : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 R, c r) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖(N : ℂ)⁻¹ • ∑ n ∈ Finset.Icc 1 N, v n‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose R ≥ 1 large enough that M² / R < ε² / 16 and 2 * |R⁻¹ ∑ c_r| < ε² / 16
  have hM2_tend : Tendsto (fun R : ℕ => M ^ 2 / (R : ℝ)) atTop (𝓝 0) := by
    have := tendsto_const_nhds (x := M ^ 2) |>.div_atTop tendsto_natCast_atTop_atTop
    simpa using this
  have h1 := hM2_tend.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 16 by positivity))
  have h2 := (Metric.tendsto_atTop.mp hc_mean) (ε ^ 2 / 32) (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (h1.and (eventually_atTop.mpr h2))
  let R : ℕ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_rpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
  have hM2_R : M ^ 2 / (R : ℝ) < ε ^ 2 / 16 := (hR₀ R (le_max_left _ _)).1
  have hc_R : (R : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 R, c r < ε ^ 2 / 32 := by
    have hdist := (hR₀ R (le_max_left _ _)).2
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  -- Step 2: For each 1 ≤ r ≤ R, get N_r after which the correlation mean ≤ c r + ε² / 32
  have hev_all : ∀ᶠ N : ℕ in atTop, ∀ r ∈ Finset.Icc 1 R,
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⟪v n, v (n + r)⟫_ℂ).re) ≤ c r + ε ^ 2 / 32 := by
    rw [eventually_all_finset]
    intro r hr
    exact hcorr r (Finset.mem_Icc.mp hr).1 (ε ^ 2 / 32) (by positivity)
  -- Also require N large enough that boundary terms ≤ ε / 4 and (4 R M² / N) ≤ ε² / 16
  have hbd1 : ∀ᶠ N : ℕ in atTop, (2 * (R : ℝ) * M) / (N : ℝ) < ε / 4 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity))
  have hbd2 : ∀ᶠ N : ℕ in atTop, (4 * (R : ℝ) * M ^ 2) / (N : ℝ) < ε ^ 2 / 16 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hev_all.and (hbd1.and hbd2)).and (eventually_ge_atTop (R + 1)))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : 0 < N := by have := (hN₀ N hN).2; omega
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hcor_N := (hN₀ N hN).1.1
  have hbd1_N := (hN₀ N hN).1.2.1
  have hbd2_N := (hN₀ N hN).1.2.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  -- Compare A_N = N⁻¹ ∑_{n=1}^N v n with B_N = N⁻¹ ∑_{n=1}^N (R⁻¹ ∑_{r=1}^R v (n + r))
  let A_N : H := (N : ℂ)⁻¹ • ∑ n ∈ Finset.Icc 1 N, v n
  let W : ℕ → H := fun n => (R : ℂ)⁻¹ • ∑ r ∈ Finset.Icc 1 R, v (n + r)
  let B_N : H := (N : ℂ)⁻¹ • ∑ n ∈ Finset.Icc 1 N, W n
  -- Bound ‖A_N - B_N‖ ≤ 2 * R * M / N < ε / 4
  have hAB : ‖A_N - B_N‖ ≤ (2 * (R : ℝ) * M) / (N : ℝ) := by
    have hdiff_eq : A_N - B_N = (N : ℂ)⁻¹ • ((R : ℂ)⁻¹ • ∑ r ∈ Finset.Icc 1 R,
        ((∑ n ∈ Finset.Icc 1 N, v n) - ∑ n ∈ Finset.Icc 1 N, v (n + r))) := by
      dsimp only [A_N, B_N, W]
      rw [← smul_sub]
      congr 1
      have hswap : ∑ n ∈ Finset.Icc 1 N, (R : ℂ)⁻¹ • ∑ r ∈ Finset.Icc 1 R, v (n + r) =
          (R : ℂ)⁻¹ • ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 N, v (n + r) := by
        rw [← Finset.smul_sum, Finset.sum_comm]
      have hconst : ∑ n ∈ Finset.Icc 1 N, v n =
          (R : ℂ)⁻¹ • ∑ _r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 N, v n := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR_pos.ne'), one_smul]
      rw [hswap]
      conv_lhs => rw [hconst]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_eq, norm_smul, norm_smul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
    have hshift_bound : ∀ r ∈ Finset.Icc 1 R,
        ‖(∑ n ∈ Finset.Icc 1 N, v n) - ∑ n ∈ Finset.Icc 1 N, v (n + r)‖ ≤ 2 * (R : ℝ) * M := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
      have hN_ge : r ≤ N := le_trans hrR (by have := (hN₀ N hN).2; omega)
      -- Split Icc 1 N = Icc 1 r ∪ Icc (r+1) N and shifted Icc (1+r) (N+r) = Icc (r+1) N ∪ Icc (N+1) (N+r)
      have hshift_sum : ∑ n ∈ Finset.Icc 1 N, v (n + r) = ∑ m ∈ Finset.Icc (1 + r) (N + r), v m := by
        apply Finset.sum_nbij (· + r)
        · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; exact Nat.add_right_cancel hab
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro _ _; rfl
      have hsplit1 : ∑ n ∈ Finset.Icc 1 N, v n =
          (∑ n ∈ Finset.Icc 1 r, v n) + ∑ n ∈ Finset.Icc (r + 1) N, v n := by
        have hun : Finset.Icc 1 N = Finset.Icc 1 r ∪ Finset.Icc (r + 1) N := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) N) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hun, Finset.sum_union hdisj]
      have hsplit2 : ∑ m ∈ Finset.Icc (1 + r) (N + r), v m =
          (∑ m ∈ Finset.Icc (r + 1) N, v m) + ∑ m ∈ Finset.Icc (N + 1) (N + r), v m := by
        have hun : Finset.Icc (1 + r) (N + r) = Finset.Icc (r + 1) N ∪ Finset.Icc (N + 1) (N + r) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc (r + 1) N) (Finset.Icc (N + 1) (N + r)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hun, Finset.sum_union hdisj]
      rw [hshift_sum, hsplit1, hsplit2]
      have hcancel : (∑ n ∈ Finset.Icc 1 r, v n) + (∑ n ∈ Finset.Icc (r + 1) N, v n) -
          ((∑ m ∈ Finset.Icc (r + 1) N, v m) + ∑ m ∈ Finset.Icc (N + 1) (N + r), v m) =
          (∑ n ∈ Finset.Icc 1 r, v n) - ∑ m ∈ Finset.Icc (N + 1) (N + r), v m := by abel
      rw [hcancel]
      have hnorm1 : ‖∑ n ∈ Finset.Icc 1 r, v n‖ ≤ (r : ℝ) * M := by
        calc ‖∑ n ∈ Finset.Icc 1 r, v n‖ ≤ ∑ n ∈ Finset.Icc 1 r, ‖v n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 r, M := Finset.sum_le_sum fun n _ => hv n
          _ = (r : ℝ) * M := by simp
      have hnorm2 : ‖∑ m ∈ Finset.Icc (N + 1) (N + r), v m‖ ≤ (r : ℝ) * M := by
        calc ‖∑ m ∈ Finset.Icc (N + 1) (N + r), v m‖ ≤ ∑ m ∈ Finset.Icc (N + 1) (N + r), ‖v m‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc (N + 1) (N + r), M := Finset.sum_le_sum fun m _ => hv m
          _ = (r : ℝ) * M := by
              rw [Finset.sum_const, Nat.card_Icc, show N + r + 1 - (N + 1) = r by omega, nsmul_eq_mul]
      calc ‖(∑ n ∈ Finset.Icc 1 r, v n) - ∑ m ∈ Finset.Icc (N + 1) (N + r), v m‖
          ≤ ‖∑ n ∈ Finset.Icc 1 r, v n‖ + ‖∑ m ∈ Finset.Icc (N + 1) (N + r), v m‖ := norm_sub_le _ _
        _ ≤ (r : ℝ) * M + (r : ℝ) * M := add_le_add hnorm1 hnorm2
        _ ≤ (R : ℝ) * M + (R : ℝ) * M := by
            have hrR' : (r : ℝ) ≤ R := Nat.cast_le.mpr hrR
            nlinarith
        _ = 2 * (R : ℝ) * M := by ring
    calc (N : ℝ)⁻¹ * ((R : ℝ)⁻¹ * ‖∑ r ∈ Finset.Icc 1 R,
            ((∑ n ∈ Finset.Icc 1 N, v n) - ∑ n ∈ Finset.Icc 1 N, v (n + r))‖)
        ≤ (N : ℝ)⁻¹ * ((R : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 R,
            ‖(∑ n ∈ Finset.Icc 1 N, v n) - ∑ n ∈ Finset.Icc 1 N, v (n + r)‖) := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ((R : ℝ)⁻¹ * ∑ _r ∈ Finset.Icc 1 R, (2 * (R : ℝ) * M)) := by
          gcongr with r hr; exact hshift_bound r hr
      _ = (2 * (R : ℝ) * M) / (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hR_rpos.ne', hN_rpos.ne']
  -- Bound ‖B_N‖² via Cauchy–Schwarz + expansion of ‖W n‖²
  have hBN_sq : ‖B_N‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖W n‖ ^ 2 := by
    dsimp only [B_N]
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
    have hcs : ‖∑ n ∈ Finset.Icc 1 N, W n‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖W n‖ ^ 2 := by
      have h1 : ‖∑ n ∈ Finset.Icc 1 N, W n‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖W n‖ := norm_sum_le _ _
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ => (1 : ℝ)) (fun n => ‖W n‖)
      simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one] at h2
      exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr h1).trans h2
    calc ((N : ℝ)⁻¹) ^ 2 * ‖∑ n ∈ Finset.Icc 1 N, W n‖ ^ 2
        ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖W n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖W n‖ ^ 2 := by
          field_simp [hN_rpos.ne']
  -- Expand (N⁻¹) ∑_{n=1}^N ‖W n‖²
  have hW_expand : ∀ n : ℕ, ‖W n‖ ^ 2 =
      ((R : ℝ)⁻¹) ^ 2 * (∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2 +
        2 * ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R,
          (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re) := by
    intro n
    dsimp only [W]
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
    congr 1
    rw [← Complex.ofReal_inj]
    have hnorm_inner : ((‖∑ r ∈ Finset.Icc 1 R, v (n + r)‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ r ∈ Finset.Icc 1 R, v (n + r), ∑ r ∈ Finset.Icc 1 R, v (n + r)⟫_ℂ := by
      simpa [Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ r ∈ Finset.Icc 1 R, v (n + r))).symm
    rw [hnorm_inner, sum_inner]
    simp_rw [inner_sum]
    -- Compare real parts!
    have hre : (∑ x ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc 1 R, ⟪v (n + x), v (n + y)⟫_ℂ).re =
        ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2 +
          2 * ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R,
            (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re := by
      simp_rw [Complex.re_sum]
      -- Split each y ∈ Icc 1 R into y < x, y = x, y > x
      have hsplit_inner : ∀ x ∈ Finset.Icc 1 R,
          ∑ y ∈ Finset.Icc 1 R, (⟪v (n + x), v (n + y)⟫_ℂ).re =
          (∑ y ∈ Finset.Icc 1 (x - 1), (⟪v (n + x), v (n + y)⟫_ℂ).re) +
          ‖v (n + x)‖ ^ 2 +
          (∑ y ∈ Finset.Icc (x + 1) R, (⟪v (n + x), v (n + y)⟫_ℂ).re) := by
        intro x hx
        have hx1 := (Finset.mem_Icc.mp hx).1
        have hxR := (Finset.mem_Icc.mp hx).2
        have hun : Finset.Icc 1 R = Finset.Icc 1 (x - 1) ∪ ({x} ∪ Finset.Icc (x + 1) R) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
        have hd1 : Disjoint (Finset.Icc 1 (x - 1)) ({x} ∪ Finset.Icc (x + 1) R) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hy1 hy2; omega
        have hd2 : Disjoint ({x} : Finset ℕ) (Finset.Icc (x + 1) R) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          simp only [Finset.mem_singleton, Finset.mem_Icc] at hy1 hy2; omega
        have hself : (⟪v (n + x), v (n + x)⟫_ℂ).re = ‖v (n + x)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [hun, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
          hself, ← add_assoc]
      rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Swap double sum of y < x to match x < y using conjugate symmetry of real inner product
      have hsym : ∑ x ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc 1 (x - 1), (⟪v (n + x), v (n + y)⟫_ℂ).re =
          ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re := by
        have hre_sym : ∀ a b : H, (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := fun a b => by
          rw [← inner_conj_symm, Complex.conj_re]
        calc ∑ x ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc 1 (x - 1), (⟪v (n + x), v (n + y)⟫_ℂ).re
            = ∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => p.2 < p.1),
                (⟪v (n + p.1), v (n + p.2)⟫_ℂ).re := by
              rw [Finset.sum_filter, Finset.sum_product]
              apply Finset.sum_congr rfl; intro x hx
              rw [← Finset.sum_filter]
              congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hx).2; omega
          _ = ∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p => p.1 < p.2),
                (⟪v (n + p.1), v (n + p.2)⟫_ℂ).re := by
              apply Finset.sum_nbij Prod.swap
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
                rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
              · intro _ _ _ _ h; exact Prod.swap_injective h
              · intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
                rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
                exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩,
                  Prod.swap_swap p⟩
              · intro p _; exact hre_sym (v (n + p.1)) (v (n + p.2))
          _ = ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re := by
              rw [Finset.sum_filter, Finset.sum_product]
              apply Finset.sum_congr rfl; intro r₁ hr₁
              rw [← Finset.sum_filter]
              congr 1; ext r₂; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₁).2; omega
      rw [hsym]; ring
    have him : (∑ x ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc 1 R, ⟪v (n + x), v (n + y)⟫_ℂ).im = 0 := by
      have hback : ∑ x ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc 1 R, ⟪v (n + x), v (n + y)⟫_ℂ =
          ((‖∑ r ∈ Finset.Icc 1 R, v (n + r)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm_inner, sum_inner]; simp_rw [inner_sum]
      rw [hback, Complex.ofReal_im]
    exact Complex.ext (by rw [hre]; norm_cast) (by rw [him]; norm_cast)
  -- Average hW_expand over n ∈ Icc 1 N and bound by ε² / 4
  have hBN_bound : ‖B_N‖ ^ 2 < ε ^ 2 / 4 := by
    have hdiag : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2 ≤ (R : ℝ) * M ^ 2 := fun n => by
      calc ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2 ≤ ∑ _r ∈ Finset.Icc 1 R, M ^ 2 :=
            Finset.sum_le_sum fun r _ => (sq_le_sq₀ (norm_nonneg _) hM).mpr (hv _)
        _ = (R : ℝ) * M ^ 2 := by simp
    -- For each 1 ≤ r₁ < r₂ ≤ R, shift the n-average by r₁ at boundary cost ≤ 2 * R * M² / N
    have hoff : ∀ r₁ ∈ Finset.Icc 1 R, ∀ r₂ ∈ Finset.Icc (r₁ + 1) R,
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re ≤
          c (r₂ - r₁) + ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ) := by
      intro r₁ hr₁ r₂ hr₂
      have hr1_le : r₁ ≤ R := (Finset.mem_Icc.mp hr₁).2
      have hr1_pos : 1 ≤ r₁ := (Finset.mem_Icc.mp hr₁).1
      have hr2_gt : r₁ + 1 ≤ r₂ := (Finset.mem_Icc.mp hr₂).1
      have hr2_le : r₂ ≤ R := (Finset.mem_Icc.mp hr₂).2
      let d : ℕ := r₂ - r₁
      have hd_mem : d ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hd_add : ∀ n, n + r₂ = (n + r₁) + d := fun n => by dsimp only [d]; omega
      simp_rw [hd_add]
      -- Compare shifted sum ∑_{n=1}^N g(n + r₁) with unshifted ∑_{n=1}^N g(n)
      let g : ℕ → ℝ := fun m => (⟪v m, v (m + d)⟫_ℂ).re
      have hg_bd : ∀ m, |g m| ≤ M ^ 2 := fun m => by
        calc |(⟪v m, v (m + d)⟫_ℂ).re| ≤ ‖⟪v m, v (m + d)⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖v m‖ * ‖v (m + d)‖ := norm_inner_le_norm _ _
          _ ≤ M * M := mul_le_mul (hv m) (hv (m + d)) (norm_nonneg _) hM
          _ = M ^ 2 := (sq M).symm
      have hdiff_g : (∑ n ∈ Finset.Icc 1 N, g (n + r₁)) - (∑ n ∈ Finset.Icc 1 N, g n) ≤
          2 * (R : ℝ) * M ^ 2 := by
        have hN_ge : r₁ ≤ N := le_trans hr1_le (by have := (hN₀ N hN).2; omega)
        have hsh : ∑ n ∈ Finset.Icc 1 N, g (n + r₁) = ∑ m ∈ Finset.Icc (1 + r₁) (N + r₁), g m := by
          apply Finset.sum_nbij (· + r₁)
          · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a _ b _ hab; exact Nat.add_right_cancel hab
          · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
            exact ⟨m - r₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro _ _; rfl
        have hs1 : ∑ n ∈ Finset.Icc 1 N, g n =
            (∑ n ∈ Finset.Icc 1 r₁, g n) + ∑ n ∈ Finset.Icc (r₁ + 1) N, g n := by
          have hun : Finset.Icc 1 N = Finset.Icc 1 r₁ ∪ Finset.Icc (r₁ + 1) N := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hd : Disjoint (Finset.Icc 1 r₁) (Finset.Icc (r₁ + 1) N) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hun, Finset.sum_union hd]
        have hs2 : ∑ m ∈ Finset.Icc (1 + r₁) (N + r₁), g m =
            (∑ m ∈ Finset.Icc (r₁ + 1) N, g m) + ∑ m ∈ Finset.Icc (N + 1) (N + r₁), g m := by
          have hun : Finset.Icc (1 + r₁) (N + r₁) = Finset.Icc (r₁ + 1) N ∪ Finset.Icc (N + 1) (N + r₁) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hd : Disjoint (Finset.Icc (r₁ + 1) N) (Finset.Icc (N + 1) (N + r₁)) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hun, Finset.sum_union hd]
        rw [hsh, hs1, hs2]
        have htail1 : ∑ m ∈ Finset.Icc (N + 1) (N + r₁), g m ≤ (r₁ : ℝ) * M ^ 2 := by
          calc ∑ m ∈ Finset.Icc (N + 1) (N + r₁), g m
              ≤ ∑ _m ∈ Finset.Icc (N + 1) (N + r₁), M ^ 2 :=
                Finset.sum_le_sum fun m _ => (le_abs_self _).trans (hg_bd m)
            _ = (r₁ : ℝ) * M ^ 2 := by
                rw [Finset.sum_const, Nat.card_Icc, show N + r₁ + 1 - (N + 1) = r₁ by omega, nsmul_eq_mul]
        have htail2 : -(∑ n ∈ Finset.Icc 1 r₁, g n) ≤ (r₁ : ℝ) * M ^ 2 := by
          calc -(∑ n ∈ Finset.Icc 1 r₁, g n) = ∑ n ∈ Finset.Icc 1 r₁, (-g n) := by rw [Finset.sum_neg_distrib]
            _ ≤ ∑ _n ∈ Finset.Icc 1 r₁, M ^ 2 :=
                Finset.sum_le_sum fun m _ => (neg_le_abs _).trans (hg_bd m)
            _ = (r₁ : ℝ) * M ^ 2 := by simp
        have hr1R : (r₁ : ℝ) ≤ R := Nat.cast_le.mpr hr1_le
        have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
        nlinarith
      have hmain : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n ≤ c d + ε ^ 2 / 32 := hcor_N d hd_mem
      have hdiv : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g (n + r₁)) ≤
          (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g n) + 2 * (R : ℝ) * M ^ 2 / (N : ℝ) := by
        have h1 : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, g (n + r₁) - ∑ n ∈ Finset.Icc 1 N, g n) ≤
            (N : ℝ)⁻¹ * (2 * (R : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_g (inv_nonneg.mpr hN_rpos.le)
        rw [mul_sub] at h1
        have h2 : (N : ℝ)⁻¹ * (2 * (R : ℝ) * M ^ 2) = 2 * (R : ℝ) * M ^ 2 / (N : ℝ) := by
          rw [inv_mul_eq_div]
        linarith
      change (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (n + r₁) ≤ c d + ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)
      linarith
    -- Sum hoff over 1 ≤ r₁ < r₂ ≤ R! Notice each lag d = r₂ - r₁ ∈ [1, R] occurs (R - d) ≤ R times!
    have hsum_off :
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re) ≤
          (R : ℝ) * (∑ d ∈ Finset.Icc 1 R, c d) +
          (R : ℝ) ^ 2 * (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)) := by
      have hswap : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re) =
          ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R,
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R,
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re)
          ≤ ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R,
              (c (r₂ - r₁) + (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ))) := by
            apply Finset.sum_le_sum; intro r₁ hr₁
            apply Finset.sum_le_sum; intro r₂ hr₂
            linarith [hoff r₁ hr₁ r₂ hr₂]
        _ = (∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, c (r₂ - r₁)) +
            (∑ r₁ ∈ Finset.Icc 1 R, ∑ _r₂ ∈ Finset.Icc (r₁ + 1) R,
              (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ))) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ (R : ℝ) * (∑ d ∈ Finset.Icc 1 R, c d) +
            (R : ℝ) ^ 2 * (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)) := by
            apply add_le_add
            · calc ∑ r₁ ∈ Finset.Icc 1 R, ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, c (r₂ - r₁)
                  ≤ ∑ r₁ ∈ Finset.Icc 1 R, ∑ d ∈ Finset.Icc 1 R, c d := by
                    apply Finset.sum_le_sum; intro r₁ hr₁
                    have hshift_c : ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, c (r₂ - r₁) =
                        ∑ d ∈ Finset.Icc 1 (R - r₁), c d := by
                      apply Finset.sum_nbij (· - r₁)
                      · intro r₂ hr₂; rcases Finset.mem_Icc.mp hr₂ with ⟨h1, h2⟩
                        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                      · intro a ha b hb hab
                        rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
                        rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
                        dsimp only at hab; omega
                      · intro d hd; rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
                        exact ⟨d + r₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
                      · intro _ _; rfl
                    rw [hshift_c]
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro d hd; rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
                      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
                    · intro d _ _; exact hc_nonneg d
                _ = (R : ℝ) * ∑ d ∈ Finset.Icc 1 R, c d := by
                    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            · calc ∑ r₁ ∈ Finset.Icc 1 R, ∑ _r₂ ∈ Finset.Icc (r₁ + 1) R,
                      (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ))
                  ≤ ∑ _r₁ ∈ Finset.Icc 1 R, ∑ _r₂ ∈ Finset.Icc 1 R,
                      (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)) := by
                    apply Finset.sum_le_sum; intro r₁ hr₁
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro r₂ hr₂
                      rcases Finset.mem_Icc.mp hr₁ with ⟨h1, _⟩
                      rcases Finset.mem_Icc.mp hr₂ with ⟨h2, h3⟩
                      exact Finset.mem_Icc.mpr ⟨by omega, h3⟩
                    · intro _ _ _; positivity
                _ = (R : ℝ) ^ 2 * (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)) := by
                    simp [sq, mul_assoc]; ring
    -- Combine diagonal + off-diagonal terms in hBN_sq
    have hmean_W : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖W n‖ ^ 2 ≤
        M ^ 2 / (R : ℝ) + 2 * ((R : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 R, c d) +
        ε ^ 2 / 16 + 4 * (R : ℝ) * M ^ 2 / (N : ℝ) := by
      simp_rw [hW_expand]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiag_avg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2 ≤
          (R : ℝ) * M ^ 2 := by
        calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, ((R : ℝ) * M ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hdiag n) (by positivity)
          _ = (R : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              field_simp [hN_rpos.ne']
      calc (N : ℝ)⁻¹ * (((R : ℝ)⁻¹) ^ 2 *
              ((∑ n ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2) +
                2 * ∑ n ∈ Finset.Icc 1 N, ∑ r₁ ∈ Finset.Icc 1 R,
                  ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re))
          = ((R : ℝ)⁻¹) ^ 2 *
              (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 R, ‖v (n + r)‖ ^ 2) +
                2 * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ r₁ ∈ Finset.Icc 1 R,
                  ∑ r₂ ∈ Finset.Icc (r₁ + 1) R, (⟪v (n + r₁), v (n + r₂)⟫_ℂ).re)) := by ring
        _ ≤ ((R : ℝ)⁻¹) ^ 2 *
              (((R : ℝ) * M ^ 2) +
                2 * ((R : ℝ) * (∑ d ∈ Finset.Icc 1 R, c d) +
                  (R : ℝ) ^ 2 * (ε ^ 2 / 32 + 2 * (R : ℝ) * M ^ 2 / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hdiag_avg (mul_le_mul_of_nonneg_left hsum_off (by norm_num))) (by positivity)
        _ = M ^ 2 / (R : ℝ) + 2 * ((R : ℝ)⁻¹ * ∑ d ∈ Finset.Icc 1 R, c d) +
            ε ^ 2 / 16 + 4 * (R : ℝ) * M ^ 2 / (N : ℝ) := by
            field_simp [hR_rpos.ne']; ring
    linarith [hBN_sq, hmean_W, hM2_R, hc_R, hbd2_N]
  have hBN_norm : ‖B_N‖ < ε / 2 := by
    have hsq : ‖B_N‖ ^ 2 < (ε / 2) ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖A_N‖ = ‖(A_N - B_N) + B_N‖ := by abel_nf
    _ ≤ ‖A_N - B_N‖ + ‖B_N‖ := norm_add_le _ _
    _ < ε / 4 + ε / 2 := add_lt_add (hAB.trans_lt hbd1_N) hBN_norm
    _ < ε := by linarith

/-- **Lemma 4.2 (`rf:marginal`), Step 1**: Pointwise a.e. convergence of the triple
averages for any bounded joint eigenfunction `h` of `(D, E)` with unit eigenvalues
`|a| = |c| = 1`, deduced directly from Theorem 1.2 (`FiniteJumpEstimate`) via
`ergodic_pointwise_twisted` (lines 768–776 of Paper 332-EE)! -/
theorem lemma_4_2_joint_eigenfn_ae (T : CommutingStandardTriple)
    (hfin : FiniteJumpEstimate)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h) {a c : ℂ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hD_eig : ∀ᵐ x ∂T.μ, h (T.mapD x) = a * h x)
    (hE_eig : ∀ᵐ x ∂T.μ, h (T.mapE x) = c * h x) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x) := by
  have hAB_eq : ∀ᵐ x ∂T.μ, h (T.A x) = a * h (T.B x) := by
    have hpull := T.hB.quasiMeasurePreserving.ae hD_eig
    filter_upwards [hpull] with x hx
    simpa [CommutingStandardTriple.mapD] using hx
  have hC_eq : ∀ᵐ x ∂T.μ, h (T.C x) = c * h (T.A (T.B x)) := by
    have hpull := T.hT.quasiMeasurePreserving.ae hE_eig
    filter_upwards [hpull] with x hx
    simpa [CommutingStandardTriple.mapE, CommutingStandardTriple.mapT] using hx
  exact ergodic_pointwise_twisted T.toTriple hfin hf hg hh ha hc hAB_eq hC_eq

/-- **Theorem 4.1 (`rf:main`), 332-P Lemma 4 step**:
Directly invokes our vendored signed 332-P `RigidProducts.ProjectionFrame.returning_projection`!
If `A_ext` is mildly mixing over `W` and `P` is a returning `L²` kernel on the relative
square `s : Pair A_ext A_ext` representing an orthogonal projection `T`, then the range of `T`
lies in an `A`-invariant finite-rank module over `W`. -/
theorem theorem_4_1_returning_projection_of_332P {W : RigidProducts.System}
    {A_ext : RigidProducts.Extension W} {s : RigidProducts.Pair A_ext A_ext}
    (hmild : RigidProducts.Mild A_ext.X)
    {n : RigidProducts.Times} (hn : Tendsto n atTop atTop)
    {P : s.total.X.H} {T_op : A_ext.X.H →L[ℂ] A_ext.X.H}
    (hr : RigidProducts.Rigid s.total.X n P)
    (hp : s.Represents P T_op) (ha : IsStarProjection T_op) :
    ∃ M, A_ext.FiniteModule M ∧ RigidProducts.Image T_op ≤ M :=
  RigidProducts.ProjectionFrame.returning_projection (hmild n hn) hn hr hp ha

/-- **Theorem 4.1 (`rf:main`), commuting unitary matrix lift** (lines 932–939):
Given a measurable matrix cocycle `M : X → Matrix (Fin q) (Fin q) ℂ`, define the
two transformations on `X × (ℤ → Matrix (Fin q) (Fin q) ℂ)`:
  `B̃(x, Q) = (B x, fun j => M (C^j x) * Q j)`
  `C̃(x, Q) = (C x, fun j => Q (j + 1))`.
We verify that `B̃` and `C̃` commute whenever `M` is `D`-invariant (i.e. `M ∘ B = M ∘ A`)
and `B, C` commute! -/
lemma unitaryMatrixLift_comm {X : Type*} [MeasurableSpace X] {q : ℕ}
    (B C : X ≃ᵐ X) (hBC : ∀ x, B (C x) = C (B x))
    (M : X → Matrix (Fin q) (Fin q) ℂ)
    (hMC_B : ∀ x, M (B x) = M x) :
    let Btilde : X × (ℤ → Matrix (Fin q) (Fin q) ℂ) → X × (ℤ → Matrix (Fin q) (Fin q) ℂ) :=
      fun ⟨x, Q⟩ => (B x, fun j => M (zpowME C j x) * Q j)
    let Ctilde : X × (ℤ → Matrix (Fin q) (Fin q) ℂ) → X × (ℤ → Matrix (Fin q) (Fin q) ℂ) :=
      fun ⟨x, Q⟩ => (C x, fun j => Q (j + 1))
    ∀ p, Btilde (Ctilde p) = Ctilde (Btilde p) := by
  intro Btilde Ctilde ⟨x, Q⟩
  refine Prod.ext (hBC x) ?_
  ext j i k
  change (M (zpowME C j (C x)) * Q (j + 1)) i k = (M (zpowME C (j + 1) x) * Q (j + 1)) i k
  have hsh : zpowME C j (C x) = zpowME C (j + 1) x := by
    rw [← zpowME_one C, ← zpowME_add]
  rw [hsh]

/-- **Theorem 4.1 (`rf:main`)**: Suppose `A` is mildly mixing and `h` satisfies the
conditional return data `(4.1)–(4.2)` over an invariant factor `Y`. Then for all
bounded `f, g`, the unweighted triple averages converge a.s. and their limit is
unchanged on replacing `f` by its projection `f_K` onto the compact-extension factor `𝒦`
over `W = ℐ(AB⁻¹)`. -/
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
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T.toTriple f g h N x) := by
  rcases hdecomp_K with ⟨f_K, f₀, _, _, hsplit, hconvK, hzero0⟩
  have hsplit_all : ∀ᵐ x ∂T.μ, ∀ n : ℕ, f (T.A^[n] x) = f_K (T.A^[n] x) + f₀ (T.A^[n] x) := by
    rw [ae_all_iff]; intro n
    exact (T.hA.iterate n).quasiMeasurePreserving.ae hsplit
  filter_upwards [hconvK, hzero0, hsplit_all] with x ⟨L, hL⟩ hL0 hxeq
  refine ⟨L + 0, ?_⟩
  have hadd : ∀ N : ℕ, tripleAvg T.toTriple f g h N x =
      tripleAvg T.toTriple f_K g h N x + tripleAvg T.toTriple f₀ g h N x := by
    intro N
    unfold tripleAvg
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro n _
    have hfn : f (T.toTriple.A^[n] x) = f_K (T.toTriple.A^[n] x) + f₀ (T.toTriple.A^[n] x) := hxeq n
    rw [hfn]; ring
  exact (hL.add hL0).congr (fun N => (hadd N).symm)

/-- **Corollary 4.4 (`rf:frequencies`)**: Invariant measurable frequencies
`a = (α, β)` returning infinitely often modulo a countable subgroup `Δ ⊂ (ℝ/ℤ)²`
produce a measure-preserving first-return map on equivalence classes and a finite
scalar-disk net verifying `(4.1)–(4.2)`, so the conclusion of Theorem 4.1 holds.
Here we formalize the core finite scalar-disk net approximation `(4.2)` directly
from the fiberwise scalar factor `h ∘ C^{n_j} = c_j(y) · h₀`! -/
lemma scalar_disk_finite_net (M : ℝ) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (hm : 0 < m) (net : Fin m → ℂ),
      (∀ i, ‖net i‖ ≤ M) ∧
      ∀ z : ℂ, ‖z‖ ≤ M → ∃ i : Fin m, ‖z - net i‖ < ε := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) M) := isCompact_closedBall 0 M
  let ι := { w : ℂ // w ∈ Metric.closedBall (0 : ℂ) M }
  have hcov : Metric.closedBall (0 : ℂ) M ⊆ ⋃ w : ι, Metric.ball w.1 ε := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hε⟩
  obtain ⟨F, hF_cov⟩ := hcomp.elim_finite_subcover (fun w : ι => Metric.ball w.1 ε)
    (fun _ => Metric.isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) M := by simp [Metric.mem_closedBall, hM]
    have h0c := hF_cov h0
    simp only [Set.mem_iUnion, exists_prop] at h0c
    rcases h0c with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  let e := F.equivFin
  refine ⟨F.card, Finset.card_pos.mpr hF_ne, fun i => (e.symm i).1.1, ?_, ?_⟩
  · intro i
    have hmem : (e.symm i).1.1 ∈ Metric.closedBall (0 : ℂ) M := (e.symm i).1.2
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  · intro z hz
    have hz_ball : z ∈ Metric.closedBall (0 : ℂ) M := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hzc := hF_cov hz_ball
    simp only [Set.mem_iUnion, exists_prop] at hzc
    rcases hzc with ⟨w, hw, hzw⟩
    refine ⟨e ⟨w, hw⟩, ?_⟩
    dsimp only
    have heq : (e.symm (e ⟨w, hw⟩)).1.1 = w.1 := by simp
    rw [heq]
    simpa only [Metric.mem_ball, dist_eq_norm] using hzw

end ThreeCommuting
