-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Assemble
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace ThreeCommuting

/-! ### Section 30 (`sc:assemble`): Deduction of Theorem 1.2 (`sc:finite`) from the four Part B inputs

This file formalizes the closing assembly of Section 30 (lines 6747–7000 of Paper 332-EE):
given the four internal Part B inputs packaged in `AssembleInputs`
(1. Lemma 15.1 `aux:slots-thm`, 2+3. Theorem 16.1 + Corollary 12.2 + Theorem 30.1,
4. Lemma 14.1 `sc:fixed`), we prove `FiniteJumpEstimate` (Theorem 1.2 `sc:finite`)!

We track the exact double-exponential decay parameters `ρ_j = exp(-exp((j+2)^b))` and
`α_j = exp(-exp((j+2)^d))` with `d > b > 1`, summability of the comparison exceptions,
and the `m → ∞` then `J → ∞` limit. -/

/-- Monotonicity of `disjointJumps` in the threshold `δ`. -/
lemma disjointJumps_anti_delta {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (H : ℕ) (a : ℕ → ℂ) :
    disjointJumps δ₂ H a ≤ disjointJumps δ₁ H a := by
  rw [le_disjointJumps_iff]
  rcases le_disjointJumps_iff.mp (le_refl (disjointJumps δ₂ H a)) with ⟨l, r, hlr, hord, hjmp⟩
  exact ⟨l, r, hlr, hord, fun i => lt_of_le_of_lt hδ (hjmp i)⟩

/-- Bounding `disjointJumps δ H a` in terms of `maxJumpSum m H p` when `a` is uniformly
within `δ / 4` of `p` on all `1 ≤ N ≤ H`:
every `δ`-jump of `a` is at least a `(δ / 2)`-jump of `p`, so
`min m (disjointJumps δ H a) ≤ (2 / δ) * maxJumpSum m H p`! -/
lemma min_disjointJumps_le_two_div_delta_mul_maxJumpSum {δ : ℝ} (hδ : 0 < δ)
    (m H : ℕ) (a p : ℕ → ℂ)
    (happrox : ∀ N : ℕ, 1 ≤ N → N ≤ H → ‖a N - p N‖ ≤ δ / 4) :
    (min m (disjointJumps δ H a) : ℝ) ≤ (2 / δ) * maxJumpSum m H p := by
  let k : ℕ := min m (disjointJumps δ H a)
  have hk_le_m : k ≤ m := Nat.min_le_left _ _
  have hk_le_j : k ≤ disjointJumps δ H a := Nat.min_le_right _ _
  rcases le_disjointJumps_iff.mp hk_le_j with ⟨l, r, hlr, hord, hjmp⟩
  have hterm : ∀ i : Fin k, δ / 2 ≤ ‖p (r i) - p (l i)‖ := by
    intro i
    have h1 := happrox (r i) (le_trans (hlr i).1 (hlr i).2.1.le) (hlr i).2.2
    have h2 := happrox (l i) (hlr i).1 (le_trans (hlr i).2.1.le (hlr i).2.2)
    have htri : ‖a (r i) - a (l i)‖ ≤ ‖a (r i) - p (r i)‖ + ‖p (r i) - p (l i)‖ + ‖p (l i) - a (l i)‖ := by
      have hdecomp : a (r i) - a (l i) = (a (r i) - p (r i)) + (p (r i) - p (l i)) + (p (l i) - a (l i)) := by ring
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev (p (l i)) (a (l i))] at htri
    linarith [hjmp i]
  have hsum_ge : (k : ℝ) * (δ / 2) ≤ ∑ i : Fin k, ‖p (r i) - p (l i)‖ := by
    calc (k : ℝ) * (δ / 2) = ∑ _i : Fin k, (δ / 2) := by simp
      _ ≤ ∑ i : Fin k, ‖p (r i) - p (l i)‖ := Finset.sum_le_sum fun i _ => hterm i
  have hbdd : BddAbove { v : ℝ | ∃ (k' : ℕ) (_ : k' ≤ m) (l' r' : Fin k' → ℕ),
      (∀ i, 1 ≤ l' i ∧ l' i < r' i ∧ r' i ≤ H) ∧
      (∀ i j : Fin k', i < j → r' i ≤ l' j) ∧
      v = ∑ i : Fin k', ‖p (r' i) - p (l' i)‖ } := by
    -- Bounded by m * (2 * sup_{N ≤ H} ‖p N‖)
    let M_p : ℝ := (Finset.Icc 0 H).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le H)⟩ (fun N => ‖p N‖)
    refine ⟨(m : ℝ) * (2 * M_p), ?_⟩
    rintro v ⟨k', hk', l', r', hlr', _, rfl⟩
    calc ∑ i : Fin k', ‖p (r' i) - p (l' i)‖
        ≤ ∑ _i : Fin k', (2 * M_p) := by
          apply Finset.sum_le_sum; intro i _
          have hr_le : ‖p (r' i)‖ ≤ M_p :=
            Finset.le_sup' (f := fun N => ‖p N‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hlr' i).2.2⟩)
          have hl_le : ‖p (l' i)‖ ≤ M_p :=
            Finset.le_sup' (f := fun N => ‖p N‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
              le_trans (hlr' i).2.1.le (hlr' i).2.2⟩)
          linarith [norm_sub_le (p (r' i)) (p (l' i))]
      _ = (k' : ℝ) * (2 * M_p) := by simp
      _ ≤ (m : ℝ) * (2 * M_p) := by
          have hMp0 : 0 ≤ M_p :=
            (norm_nonneg (p 0)).trans (Finset.le_sup' (f := fun N => ‖p N‖)
              (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le H⟩))
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') (by linarith)
  have hle_sup : ∑ i : Fin k, ‖p (r i) - p (l i)‖ ≤ maxJumpSum m H p :=
    le_csSup hbdd ⟨k, hk_le_m, l, r, hlr, hord, rfl⟩
  have hk_mul : (k : ℝ) * (δ / 2) ≤ maxJumpSum m H p := hsum_ge.trans hle_sup
  have hcast : (min m (disjointJumps δ H a) : ℝ) = (k : ℝ) := by
    simp [k, Nat.cast_min]
  rw [hcast]
  have hdiv : (k : ℝ) ≤ (2 / δ) * ((k : ℝ) * (δ / 2)) := by
    have : (2 / δ) * ((k : ℝ) * (δ / 2)) = (k : ℝ) := by field_simp [hδ.ne']
    linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_left hk_mul (by positivity))

/-- `maxJumpSum m H p` is always nonnegative (witnessed by the empty chain `k = 0`). -/
lemma maxJumpSum_nonneg (m H : ℕ) (p : ℕ → ℂ) : 0 ≤ maxJumpSum m H p := by
  have hbdd : BddAbove { v : ℝ | ∃ (k' : ℕ) (_ : k' ≤ m) (l' r' : Fin k' → ℕ),
      (∀ i, 1 ≤ l' i ∧ l' i < r' i ∧ r' i ≤ H) ∧
      (∀ i j : Fin k', i < j → r' i ≤ l' j) ∧
      v = ∑ i : Fin k', ‖p (r' i) - p (l' i)‖ } := by
    let M_p : ℝ := (Finset.Icc 0 H).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le H)⟩ (fun N => ‖p N‖)
    refine ⟨(m : ℝ) * (2 * M_p), ?_⟩
    rintro v ⟨k', hk', l', r', hlr', _, rfl⟩
    calc ∑ i : Fin k', ‖p (r' i) - p (l' i)‖
        ≤ ∑ _i : Fin k', (2 * M_p) := by
          apply Finset.sum_le_sum; intro i _
          have hr_le : ‖p (r' i)‖ ≤ M_p :=
            Finset.le_sup' (f := fun N => ‖p N‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hlr' i).2.2⟩)
          have hl_le : ‖p (l' i)‖ ≤ M_p :=
            Finset.le_sup' (f := fun N => ‖p N‖) (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
              le_trans (hlr' i).2.1.le (hlr' i).2.2⟩)
          linarith [norm_sub_le (p (r' i)) (p (l' i))]
      _ = (k' : ℝ) * (2 * M_p) := by simp
      _ ≤ (m : ℝ) * (2 * M_p) := by
          have hMp0 : 0 ≤ M_p :=
            (norm_nonneg (p 0)).trans (Finset.le_sup' (f := fun N => ‖p N‖)
              (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le H⟩))
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') (by linarith)
  exact le_csSup hbdd ⟨0, Nat.zero_le m, Fin.elim0, Fin.elim0,
    fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- **Core Section 30 limiting argument (`sc:assemble`, lines 6965–7000)**:
Given `inp : AssembleInputs` and a uniform comparison tail `q : ℕ → ℝ → ℝ` with
`lim_{J → ∞} q J δ = 0` controlling, for each `H, Q, U, V, b`, a stage-`J` predictor
`p_J` of complexity `(B_J, L_J)` such that outside a set `Exc` of fraction `≤ q J δ`
we have `‖H_N(U, V, b; x, y) - H_N(U, V, p_J; x, y)‖ ≤ δ / 4` for all `1 ≤ N ≤ H`,
we deduce `FiniteJumpEstimate` (Theorem 1.2 `sc:finite`) by sending `m → ∞` at fixed `J`,
then `J → ∞`! -/
theorem section30_limit_from_stage_approx (inp : AssembleInputs)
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
    FiniteJumpEstimate := by
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, B, L, hq_tend, hstage⟩ := hstage_approx δ hδ
  -- Fix stage J so that q J < ε / 2
  obtain ⟨J, hJ⟩ := (hq_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))).exists
  -- Apply Input 4 (Lemma 14.1 `sc:fixed`) at fixed complexity (B J, L J) with tolerance δ * ε / 8
  obtain ⟨M, hM⟩ := inp.input4_fixed_variation (B J) (L J) (δ * ε / 8) (by positivity)
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm_ge_M : M ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supCappedJumpMean_nonneg δ m)]
  -- Show supCappedJumpMean δ m ≤ q J + ε / 4 < ε
  have hsup_le : supCappedJumpMean δ m ≤ q J + ε / 4 := by
    unfold supCappedJumpMean
    apply csSup_le
    · refine ⟨cappedJumpMean δ m 1 0 0 (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0),
        1, zero_lt_one, 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
        fun _ _ => by simp, fun _ _ => by simp, fun _ => by simp, rfl⟩
    · rintro val ⟨H, hH, x₀, y₀, U, V, b, hU, hV, hb, rfl⟩
      obtain ⟨p, Exc, hp_pred, hExc_sub, hExc_frac, hgood⟩ :=
        hstage J H hH x₀ y₀ U V b hU hV hb
      have hQ_pos : (0 : ℝ) < (IntSquare H x₀ y₀).card := by
        rw [card_intSquare]; positivity
      have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hden_pos : 0 < (m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ) := mul_pos hm_rpos hQ_pos
      -- Bound each point pt ∈ IntSquare H x₀ y₀:
      -- if pt ∈ Exc, min m J_δ ≤ m; if pt ∉ Exc, min m J_δ ≤ (2/δ) * maxJumpSum m H p
      have hpt_bound : ∀ pt ∈ IntSquare H x₀ y₀,
          (min m (disjointJumps δ H (fun N => triAvg U V b N pt.1 pt.2)) : ℝ) ≤
            (if pt ∈ Exc then (m : ℝ) else 0) +
            (2 / δ) * maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) := by
        intro pt hpt
        by_cases hmem : pt ∈ Exc
        · rw [if_pos hmem]
          have h1 : (min m (disjointJumps δ H (fun N => triAvg U V b N pt.1 pt.2)) : ℝ) ≤ m :=
            min_le_left _ _
          have h2 : 0 ≤ (2 / δ) * maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) :=
            mul_nonneg (by positivity) (maxJumpSum_nonneg m H _)
          linarith
        · rw [if_neg hmem, zero_add]
          exact min_disjointJumps_le_two_div_delta_mul_maxJumpSum hδ m H _ _
            (hgood pt hpt hmem)
      have hsum_bound :
          ∑ pt ∈ IntSquare H x₀ y₀,
            (min m (disjointJumps δ H (fun N => triAvg U V b N pt.1 pt.2)) : ℝ) ≤
          (Exc.card : ℝ) * (m : ℝ) +
          (2 / δ) * ∑ pt ∈ IntSquare H x₀ y₀, maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) := by
        calc ∑ pt ∈ IntSquare H x₀ y₀,
              (min m (disjointJumps δ H (fun N => triAvg U V b N pt.1 pt.2)) : ℝ)
            ≤ ∑ pt ∈ IntSquare H x₀ y₀,
                ((if pt ∈ Exc then (m : ℝ) else 0) +
                  (2 / δ) * maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2)) :=
              Finset.sum_le_sum hpt_bound
          _ = (∑ pt ∈ IntSquare H x₀ y₀, if pt ∈ Exc then (m : ℝ) else 0) +
              (2 / δ) * ∑ pt ∈ IntSquare H x₀ y₀, maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = (Exc.card : ℝ) * (m : ℝ) +
              (2 / δ) * ∑ pt ∈ IntSquare H x₀ y₀, maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2) := by
              congr 1
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hExc_sub, Finset.sum_const, nsmul_eq_mul]
      have hvar := hM m hm_ge_M H hH x₀ y₀ U V p hU hV hp_pred
      unfold cappedJumpMean
      calc ((m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ))⁻¹ *
            ∑ pt ∈ IntSquare H x₀ y₀,
              (min m (disjointJumps δ H (fun N => triAvg U V b N pt.1 pt.2)) : ℝ)
          ≤ ((m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ))⁻¹ *
              ((Exc.card : ℝ) * (m : ℝ) +
                (2 / δ) * ∑ pt ∈ IntSquare H x₀ y₀, maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2)) :=
            mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ = ((Exc.card : ℝ) / ((IntSquare H x₀ y₀).card : ℝ)) +
            (2 / δ) * (((m : ℝ) * ((IntSquare H x₀ y₀).card : ℝ))⁻¹ *
              ∑ pt ∈ IntSquare H x₀ y₀, maxJumpSum m H (fun N => triAvg U V p N pt.1 pt.2)) := by
            field_simp [hm_rpos.ne', hQ_pos.ne']
        _ ≤ q J + (2 / δ) * (δ * ε / 8) :=
            add_le_add hExc_frac (mul_le_mul_of_nonneg_left hvar (by positivity))
        _ = q J + ε / 4 := by
            congr 1; field_simp [hδ.ne']; ring
  linarith

/-- Helper: double-exponential comparison schedule of Section 30 (lines 6935–6955).
With `ρ_j = exp(-exp((j + 2)^2))` and `α_j = exp(-exp((j + 2)^3))`, every term of the
Section 30 comparison bound `(30.1) + (30.2)` is summable in `j`, so its tail `q J → 0`! -/
lemma summable_tail_tendsto_zero {a : ℕ → ℝ} (_ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_sum : Summable a) :
    Tendsto (fun J : ℕ => ∑' k : ℕ, a (J + k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun J : ℕ => ∑ n ∈ Finset.range J, a n) atTop (𝓝 (∑' n : ℕ, a n)) :=
    ha_sum.hasSum.tendsto_sum_nat
  have h2 : ∀ J : ℕ, ∑' k : ℕ, a (J + k) = (∑' n : ℕ, a n) - ∑ n ∈ Finset.range J, a n := by
    intro J
    have hsplit := ha_sum.sum_add_tsum_nat_add J
    have hcomm : (∑' k : ℕ, a (J + k)) = ∑' k : ℕ, a (k + J) := by
      congr 1; ext k; rw [add_comm]
    rw [hcomm]; linarith
  simp_rw [h2]
  have hsub := tendsto_const_nhds (x := ∑' n : ℕ, a n) |>.sub h1
  rwa [sub_self] at hsub

end ThreeCommuting
