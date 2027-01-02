-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Deduction of Theorem 1.1 (`sc:ergodic`) from Theorem 1.2 (`sc:finite`)

We formalize lines 203–220 of Paper 332-EE verbatim (plus the twisted
eigenfunction variant used in Lemma 4.2 `rf:marginal`, lines 768–776).
Zero external theorems are needed: this is a pure Mathlib proof from
`FiniteJumpEstimate` (`Theorem 1.2`). -/

/-- Natural power of a measurable equivalence `G : X ≃ᵐ X`. -/
def powME {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) : ℕ → (X ≃ᵐ X)
  | 0 => MeasurableEquiv.refl X
  | n + 1 => (powME G n).trans G

lemma powME_toEquiv {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (n : ℕ) :
    (powME G n).toEquiv = G.toEquiv ^ n := by
  induction n with
  | zero => ext x; rfl
  | succ k ih =>
    ext x
    change G ((powME G k).toEquiv x) = (G.toEquiv ^ (k + 1)) x
    rw [ih, pow_succ', Equiv.Perm.mul_apply]; rfl

lemma powME_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X ≃ᵐ X} (hG : MeasurePreserving G μ μ) (n : ℕ) :
    MeasurePreserving (powME G n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ k ih => exact hG.comp ih

/-- Integer power of a measurable equivalence `G : X ≃ᵐ X`. -/
def zpowME {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) : ℤ → (X ≃ᵐ X)
  | (n : ℕ) => powME G n
  | Int.negSucc n => powME G.symm (n + 1)

lemma zpowME_toEquiv {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (k : ℤ) :
    (zpowME G k).toEquiv = G.toEquiv ^ k := by
  cases k with
  | ofNat n =>
    exact powME_toEquiv G n
  | negSucc n =>
    change (powME G.symm (n + 1)).toEquiv = G.toEquiv ^ Int.negSucc n
    rw [powME_toEquiv, zpow_negSucc]
    change (G.toEquiv⁻¹) ^ (n + 1) = (G.toEquiv ^ (n + 1))⁻¹
    rw [inv_pow]

lemma zpowME_coe_nat {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (n : ℕ) (x : X) :
    zpowME G (n : ℤ) x = G^[n] x := by
  have h := congrFun (congrArg DFunLike.coe (zpowME_toEquiv G (n : ℤ))) x
  simpa [Equiv.Perm.coe_pow] using h

lemma zpowME_add {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (a b : ℤ) (x : X) :
    zpowME G (a + b) x = zpowME G a (zpowME G b x) := by
  have h : (zpowME G (a + b)).toEquiv x = (zpowME G a).toEquiv ((zpowME G b).toEquiv x) := by
    rw [zpowME_toEquiv, zpowME_toEquiv, zpowME_toEquiv, zpow_add]
    rfl
  exact h

lemma zpowME_zero {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (x : X) :
    zpowME G 0 x = x := by
  simpa using zpowME_coe_nat G 0 x

lemma zpowME_one {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (x : X) :
    zpowME G 1 x = G x := by
  simpa using zpowME_coe_nat G 1 x

lemma zpowME_neg_one {X : Type*} [MeasurableSpace X] (G : X ≃ᵐ X) (x : X) :
    zpowME G (-1) x = G.symm x := by
  have h : (zpowME G (-1)).toEquiv x = G.toEquiv.symm x := by
    rw [zpowME_toEquiv, zpow_neg_one]; rfl
  exact h

lemma zpowME_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X ≃ᵐ X} (hG : MeasurePreserving G μ μ) (k : ℤ) :
    MeasurePreserving (zpowME G k) μ μ := by
  cases k with
  | ofNat n => exact powME_measurePreserving hG n
  | negSucc n => exact powME_measurePreserving (hG.symm G) (n + 1)

lemma zpowME_comm {X : Type*} [MeasurableSpace X] {G H : X ≃ᵐ X}
    (hcomm : ∀ x, G (H x) = H (G x)) (a b : ℤ) (x : X) :
    zpowME G a (zpowME H b x) = zpowME H b (zpowME G a x) := by
  have hc : Commute G.toEquiv H.toEquiv := by
    change G.toEquiv * H.toEquiv = H.toEquiv * G.toEquiv
    ext y; exact hcomm y
  have hz : Commute (G.toEquiv ^ a) (H.toEquiv ^ b) := hc.zpow_zpow a b
  have h : (G.toEquiv ^ a * H.toEquiv ^ b) x = (H.toEquiv ^ b * G.toEquiv ^ a) x :=
    congrFun (congrArg DFunLike.coe hz) x
  rw [← zpowME_toEquiv, ← zpowME_toEquiv] at h
  exact h

/-- If a sequence `a : ℕ → ℂ` is NOT Cauchy, then for some `j : ℕ`, it admits
arbitrarily many disjoint `(1 / (j + 1))`-jumps. -/
lemma not_cauchySeq_imp_unbounded_jumps {a : ℕ → ℂ} (hnc : ¬ CauchySeq a) :
    ∃ j : ℕ, ∀ m : ℕ, ∃ H : ℕ, m ≤ disjointJumps (1 / ((j : ℝ) + 1)) H a := by
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  rcases hnc with ⟨ε, hε, hbad⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨j, fun m => ?_⟩
  have hbuild : ∀ k : ℕ, ∃ (H : ℕ) (l r : Fin k → ℕ),
      (∀ i : Fin k, 1 ≤ l i ∧ l i < r i ∧ r i ≤ H) ∧
      (∀ i₁ i₂ : Fin k, i₁ < i₂ → r i₁ ≤ l i₂) ∧
      (∀ i : Fin k, 1 / ((j : ℝ) + 1) < ‖a (r i) - a (l i)‖) := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      rcases ih with ⟨H, l, r, hlr, hord, hjmp⟩
      obtain ⟨s, hs, t, ht, hdist⟩ := hbad (max H 1)
      have hne : s ≠ t := by
        intro hst; subst hst
        simp only [dist_self] at hdist
        linarith
      let l_new := min s t
      let r_new := max s t
      have hl_ge : max H 1 ≤ l_new := le_min hs ht
      have hlt : l_new < r_new := by
        dsimp only [l_new, r_new]; omega
      have hnorm : 1 / ((j : ℝ) + 1) < ‖a r_new - a l_new‖ := by
        have hdeq : dist (a s) (a t) = ‖a r_new - a l_new‖ := by
          rcases le_total s t with hst | hts
          · simp only [l_new, r_new, min_eq_left hst, max_eq_right hst, dist_eq_norm,
              norm_sub_rev]
          · simp only [l_new, r_new, min_eq_right hts, max_eq_left hts, dist_eq_norm]
        rw [← hdeq]
        exact lt_of_lt_of_le hj hdist
      refine ⟨r_new, Fin.snoc l l_new, Fin.snoc r r_new, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact ⟨le_trans (le_max_right H 1) hl_ge, hlt, le_rfl⟩
        · intro i'
          simp only [Fin.snoc_castSucc]
          exact ⟨(hlr i').1, (hlr i').2.1, le_trans (hlr i').2.2
            (le_trans (le_max_left H 1) (le_trans hl_ge hlt.le))⟩
      · intro i₁ i₂
        refine Fin.lastCases ?_ ?_ i₂
        · refine Fin.lastCases ?_ ?_ i₁
          · intro h12; exact absurd h12 (lt_irrefl _)
          · intro i₁' _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact le_trans (hlr i₁').2.2 (le_trans (le_max_left H 1) hl_ge)
        · intro i₂'
          refine Fin.lastCases ?_ ?_ i₁
          · intro hbad'; exact absurd hbad' (not_lt.mpr (Fin.le_last _))
          · intro i₁' hlt'
            simp only [Fin.snoc_castSucc]
            exact hord i₁' i₂' (Fin.castSucc_lt_castSucc_iff.mp hlt')
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using hnorm
        · intro i'; simpa only [Fin.snoc_castSucc] using hjmp i'
  rcases hbuild m with ⟨H, l, r, hlr, hord, hjmp⟩
  exact ⟨H, le_disjointJumps_iff.mpr ⟨l, r, hlr, hord, hjmp⟩⟩

/-- Measurability of the event `{z | m ≤ disjointJumps δ H (fun N => F N z)}`. -/
lemma measurableSet_le_disjointJumps {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (H m : ℕ) {F : ℕ → X → ℂ} (hF : ∀ N, Measurable (F N)) :
    MeasurableSet {z : X | m ≤ disjointJumps δ H (fun N => F N z)} := by
  have heq : {z : X | m ≤ disjointJumps δ H (fun N => F N z)} =
      ⋃ (l : Fin m → ℕ) (r : Fin m → ℕ),
        if (∀ i, 1 ≤ l i ∧ l i < r i ∧ r i ≤ H) ∧ (∀ i j, i < j → r i ≤ l j) then
          ⋂ i : Fin m, {z : X | δ < ‖F (r i) z - F (l i) z‖}
        else ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, le_disjointJumps_iff, JumpChain, Set.mem_iUnion]
    constructor
    · rintro ⟨l, r, hlr, hord, hjmp⟩
      refine ⟨l, r, ?_⟩
      rw [if_pos ⟨hlr, hord⟩]
      exact Set.mem_iInter.mpr hjmp
    · rintro ⟨l, r, hz⟩
      by_cases hcond : (∀ i, 1 ≤ l i ∧ l i < r i ∧ r i ≤ H) ∧ (∀ i j, i < j → r i ≤ l j)
      · rw [if_pos hcond] at hz
        exact ⟨l, r, hcond.1, hcond.2, Set.mem_iInter.mp hz⟩
      · rw [if_neg hcond] at hz
        exact False.elim hz
  rw [heq]
  apply MeasurableSet.iUnion; intro l
  apply MeasurableSet.iUnion; intro r
  split_ifs
  · apply MeasurableSet.iInter; intro i
    exact measurableSet_lt measurable_const ((hF (r i)).sub (hF (l i))).norm
  · exact MeasurableSet.empty

/-- Measurability of `z ↦ (min m (disjointJumps δ H (fun N => F N z)) : ℝ)`. -/
lemma measurable_min_disjointJumps {X : Type*} [MeasurableSpace X]
    (δ : ℝ) (H m : ℕ) {F : ℕ → X → ℂ} (hF : ∀ N, Measurable (F N)) :
    Measurable (fun z : X => (min m (disjointJumps δ H (fun N => F N z)) : ℝ)) := by
  have hj : Measurable (fun z : X => disjointJumps δ H (fun N => F N z)) := by
    intro s _
    have hs : (fun z => disjointJumps δ H (fun N => F N z)) ⁻¹' s =
        ⋃ k ∈ s, (fun z => disjointJumps δ H (fun N => F N z)) ⁻¹' {k} := by
      ext z; simp
    rw [hs]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
    have hk : (fun z => disjointJumps δ H (fun N => F N z)) ⁻¹' {k} =
        {z | k ≤ disjointJumps δ H (fun N => F N z)} \
        {z | k + 1 ≤ disjointJumps δ H (fun N => F N z)} := by
      ext z
      change disjointJumps δ H (fun N => F N z) = k ↔
        k ≤ disjointJumps δ H (fun N => F N z) ∧ ¬ (k + 1 ≤ disjointJumps δ H (fun N => F N z))
      omega
    rw [hk]
    exact (measurableSet_le_disjointJumps δ H k hF).diff
      (measurableSet_le_disjointJumps δ H (k + 1) hF)
  have hreal : Measurable (fun z : X => (disjointJumps δ H (fun N => F N z) : ℝ)) :=
    measurable_from_top.comp hj
  exact measurable_const.min hreal

/-- Core twisted version of Theorem 1.1 (`sc:ergodic`), allowing constant unit eigenvalues
`h ∘ A = a • (h ∘ B)` and `h ∘ C = c • (h ∘ A ∘ B)` a.e. (`‖a‖ = ‖c‖ = 1`),
which directly proves both Theorem 1.1 (`a = c = 1`) and the twisted eigenfunction
step in Lemma 4.2 (`rf:marginal`, lines 768–776). -/
theorem ergodic_pointwise_twisted (T : CommutingTriple) (hfin : FiniteJumpEstimate)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    {a c : ℂ} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hAB_eq : ∀ᵐ x ∂T.μ, h (T.A x) = a * h (T.B x))
    (hC_eq : ∀ᵐ x ∂T.μ, h (T.C x) = c * h (T.A (T.B x))) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T f g h N x) := by
  -- Step 1: Normalize f, g, h to the unit disk 𝔻
  rcases hf with ⟨hf_meas, Mf, hMf⟩
  rcases hg with ⟨hg_meas, Mg, hMg⟩
  rcases hh with ⟨hh_meas, Mh, hMh⟩
  let M : ℝ := max (max Mf Mg) (max Mh 1)
  have hM_ge1 : (1 : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hMf_le : Mf ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMg_le : Mg ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMh_le : Mh ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  let f' : T.X → ℂ := fun x => (M : ℂ)⁻¹ * f x
  let g' : T.X → ℂ := fun x => (M : ℂ)⁻¹ * g x
  let h' : T.X → ℂ := fun x => (M : ℂ)⁻¹ * h x
  have hf'_unit : ∀ x, ‖f' x‖ ≤ 1 := fun x => by
    simp only [f', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact (hMf x).trans hMf_le
  have hg'_unit : ∀ x, ‖g' x‖ ≤ 1 := fun x => by
    simp only [g', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact (hMg x).trans hMg_le
  have hh'_unit : ∀ x, ‖h' x‖ ≤ 1 := fun x => by
    simp only [h', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; exact (hMh x).trans hMh_le
  have hf'_meas : Measurable f' := measurable_const.mul hf_meas
  have hg'_meas : Measurable g' := measurable_const.mul hg_meas
  have hh'_meas : Measurable h' := measurable_const.mul hh_meas
  have hAB' : ∀ᵐ x ∂T.μ, h' (T.A x) = a * h' (T.B x) := by
    filter_upwards [hAB_eq] with x hx
    simp only [h', hx]; ring
  have hC' : ∀ᵐ x ∂T.μ, h' (T.C x) = c * h' (T.A (T.B x)) := by
    filter_upwards [hC_eq] with x hx
    simp only [h', hx]; ring
  -- Step 2: Pull back both identities along the countable ℤ³-action
  let shift (p : ℤ × ℤ × ℤ) : T.X ≃ᵐ T.X :=
    (zpowME T.C p.2.2).trans ((zpowME T.B p.2.1).trans (zpowME T.A p.1))
  have hshift_mp : ∀ p : ℤ × ℤ × ℤ, MeasurePreserving (shift p) T.μ T.μ := fun p =>
    (zpowME_measurePreserving T.hA p.1).comp
      ((zpowME_measurePreserving T.hB p.2.1).comp (zpowME_measurePreserving T.hC p.2.2))
  have hAB_all : ∀ᵐ z ∂T.μ, ∀ p : ℤ × ℤ × ℤ, h' (T.A (shift p z)) = a * h' (T.B (shift p z)) := by
    rw [ae_all_iff]
    intro p
    exact (hshift_mp p).quasiMeasurePreserving.ae hAB'
  have hC_all : ∀ᵐ z ∂T.μ, ∀ p : ℤ × ℤ × ℤ, h' (T.C (shift p z)) = c * h' (T.A (T.B (shift p z))) := by
    rw [ae_all_iff]
    intro p
    exact (hshift_mp p).quasiMeasurePreserving.ae hC'
  have h_orbit_id : ∀ᵐ z ∂T.μ, ∀ (i j : ℤ) (n : ℕ),
      h' (T.C^[n] (zpowME T.A i (zpowME T.B j z))) =
        (a ^ (-j)) * ((c * a⁻¹) ^ n) * h' (zpowME T.A (i + j + 2 * (n : ℤ)) z) := by
    filter_upwards [hAB_all, hC_all] with z hABz hCz
    have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; norm_num at ha
    -- First: h' (A^i (B^j z)) = a^(-j) * h' (A^(i+j) z)
    have hB_to_A : ∀ (i j : ℤ),
        h' (zpowME T.A i (zpowME T.B j z)) = (a ^ (-j)) * h' (zpowME T.A (i + j) z) := by
      intro i j
      induction j using Int.induction_on generalizing i with
      | zero =>
        simp [zpowME_zero]
      | succ k ih =>
        have hstep : h' (T.A (shift (i, (k : ℤ), 0) z)) = a * h' (T.B (shift (i, (k : ℤ), 0) z)) :=
          hABz (i, (k : ℤ), 0)
        simp only [shift, MeasurableEquiv.trans_apply, zpowME_zero] at hstep
        have hB1 : zpowME T.A i (zpowME T.B ((k : ℤ) + 1) z) =
            T.B (zpowME T.A i (zpowME T.B (k : ℤ) z)) := by
          rw [add_comm (k : ℤ) 1, zpowME_add, zpowME_comm T.commAB i 1, zpowME_one]
        have hA1 : T.A (zpowME T.A i (zpowME T.B (k : ℤ) z)) =
            zpowME T.A (i + 1) (zpowME T.B (k : ℤ) z) := by
          rw [add_comm i 1, zpowME_add, zpowME_one]
        rw [hB1]
        have hdiv : h' (T.B (zpowME T.A i (zpowME T.B (k : ℤ) z))) =
            a⁻¹ * h' (T.A (zpowME T.A i (zpowME T.B (k : ℤ) z))) := by
          rw [hstep, inv_mul_cancel_left₀ ha0]
        rw [hdiv, hA1, ih (i + 1)]
        have hpow : a⁻¹ * a ^ (-(k : ℤ)) = a ^ (-((k : ℤ) + 1)) := by
          rw [neg_add, zpow_add₀ ha0, zpow_neg_one, mul_comm]
        rw [← mul_assoc, hpow, show i + 1 + (k : ℤ) = i + ((k : ℤ) + 1) by ring]
      | pred k ih =>
        have hstep : h' (T.A (shift (i - 1, -(k : ℤ) - 1, 0) z)) =
            a * h' (T.B (shift (i - 1, -(k : ℤ) - 1, 0) z)) :=
          hABz (i - 1, -(k : ℤ) - 1, 0)
        simp only [shift, MeasurableEquiv.trans_apply, zpowME_zero] at hstep
        have hA_simp : T.A (zpowME T.A (i - 1) (zpowME T.B (-(k : ℤ) - 1) z)) =
            zpowME T.A i (zpowME T.B (-(k : ℤ) - 1) z) := by
          rw [← zpowME_one T.A, ← zpowME_add]
          congr 2; ring
        have hB_simp : T.B (zpowME T.A (i - 1) (zpowME T.B (-(k : ℤ) - 1) z)) =
            zpowME T.A (i - 1) (zpowME T.B (-(k : ℤ)) z) := by
          rw [← zpowME_one T.B, ← zpowME_comm T.commAB (i - 1) 1, ← zpowME_add]
          congr 3; ring
        rw [← hA_simp, hstep, hB_simp, ih (i - 1)]
        have hpow : a * a ^ (-(-(k : ℤ))) = a ^ (-(-(k : ℤ) - 1)) := by
          rw [show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring, neg_neg, zpow_add₀ ha0, zpow_one, mul_comm]
        rw [← mul_assoc, hpow, show i - 1 + -(k : ℤ) = i + (-(k : ℤ) - 1) by ring]
    -- Second: step by C
    intro i j n
    induction n generalizing i j with
    | zero =>
      simpa using hB_to_A i j
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hcommC : T.C (T.C^[k] (zpowME T.A i (zpowME T.B j z))) =
          T.C (shift (i, j, (k : ℤ)) z) := by
        simp only [shift, MeasurableEquiv.trans_apply]
        rw [← zpowME_coe_nat T.C k, zpowME_comm T.commBC j (k : ℤ),
          zpowME_comm T.commAC i (k : ℤ)]
      rw [hcommC, hCz (i, j, (k : ℤ))]
      have hAB_shift : T.A (T.B (shift (i, j, (k : ℤ)) z)) =
          T.C^[k] (zpowME T.A (i + 1) (zpowME T.B (j + 1) z)) := by
        simp only [shift, MeasurableEquiv.trans_apply]
        rw [← zpowME_one T.A, ← zpowME_one T.B]
        rw [← zpowME_comm T.commAB i 1, ← zpowME_add, ← zpowME_add]
        rw [zpowME_comm T.commBC (1 + j) (k : ℤ), zpowME_comm T.commAC (1 + i) (k : ℤ),
          zpowME_coe_nat]
        rw [add_comm 1 i, add_comm 1 j]
      rw [hAB_shift, ih (i + 1) (j + 1)]
      have hpow : c * (a ^ (-(j + 1)) * (c * a⁻¹) ^ k) = a ^ (-j) * (c * a⁻¹) ^ (k + 1) := by
        rw [neg_add, zpow_add₀ ha0, zpow_neg_one, pow_succ]
        ring
      rw [← mul_assoc, hpow]
      congr 2; push_cast; ring
  -- Step 3: For each δ > 0, m ≥ 1, H ≥ 1, bound the integrated capped jump count
  let F : ℕ → T.X → ℂ := fun N z => tripleAvg T f' g' h' N z
  have hF_meas : ∀ N, Measurable (F N) := fun N => by
    unfold F tripleAvg
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro n _
    exact ((hf'_meas.comp (T.A.measurable.iterate n)).mul
      (hg'_meas.comp (T.B.measurable.iterate n))).mul
      (hh'_meas.comp (T.C.measurable.iterate n))
  have hint_bound : ∀ (δ : ℝ), 0 < δ → ∀ (m H : ℕ), 0 < m → 0 < H →
      (m : ℝ)⁻¹ * ∫ z, (min m (disjointJumps δ H (fun N => F N z)) : ℝ) ∂T.μ ≤
        supCappedJumpMean δ m := by
    intro δ hδ m H hm hH
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hQ_pos : (0 : ℝ) < (IntSquare H 0 0).card := by
      rw [card_intSquare]; positivity
    -- Pointwise bound on the conull orbit set
    have hpt : ∀ᵐ z ∂T.μ,
        ((m : ℝ) * ((IntSquare H 0 0).card : ℝ))⁻¹ *
          ∑ p ∈ IntSquare H 0 0,
            (min m (disjointJumps δ H (fun N => F N (zpowME T.A p.1 (zpowME T.B p.2 z)))) : ℝ) ≤
          supCappedJumpMean δ m := by
      filter_upwards [h_orbit_id] with z hz
      let U : ℤ → ℤ → ℂ := fun x w =>
        ((c * a⁻¹) ^ w) * g' (zpowME T.A x (zpowME T.B (w - x) z))
      let V : ℤ → ℤ → ℂ := fun y w =>
        f' (zpowME T.A (w - y) (zpowME T.B y z))
      let b : ℤ → ℂ := fun t => h' (zpowME T.A t z)
      have hca_norm : ‖c * a⁻¹‖ = 1 := by simp [ha, hc]
      have hU : UnitBounded2 U := fun x w => by
        simp only [U, norm_mul, norm_zpow, hca_norm, one_zpow, one_mul]
        exact hg'_unit _
      have hV : UnitBounded2 V := fun y w => hf'_unit _
      have hb : UnitBounded1 b := fun t => hh'_unit _
      -- Compare triAvg U V b N x y with F N (A^x B^y z): they differ by a unit factor independent of N!
      have hjmp_eq : ∀ p ∈ IntSquare H 0 0,
          disjointJumps δ H (fun N => F N (zpowME T.A p.1 (zpowME T.B p.2 z))) =
          disjointJumps δ H (fun N => triAvg U V b N p.1 p.2) := by
        intro p _
        let ω : ℂ := (c * a⁻¹) ^ (p.1 + p.2) * (a ^ p.2)
        have hω_norm : ‖ω‖ = 1 := by
          simp only [ω, norm_mul, norm_zpow, hca_norm, ha, one_zpow, mul_one]
        have hfac : ∀ N : ℕ, triAvg U V b N p.1 p.2 = ω * F N (zpowME T.A p.1 (zpowME T.B p.2 z)) := by
          intro N
          unfold triAvg F tripleAvg
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          have h1 : zpowME T.A p.1 (zpowME T.B (p.1 + p.2 + (n : ℤ) - p.1) z) =
              T.B^[n] (zpowME T.A p.1 (zpowME T.B p.2 z)) := by
            rw [show p.1 + p.2 + (n : ℤ) - p.1 = (n : ℤ) + p.2 by ring, zpowME_add,
              zpowME_comm T.commAB p.1 (n : ℤ), zpowME_coe_nat]
          have h2 : zpowME T.A (p.1 + p.2 + (n : ℤ) - p.2) (zpowME T.B p.2 z) =
              T.A^[n] (zpowME T.A p.1 (zpowME T.B p.2 z)) := by
            rw [show p.1 + p.2 + (n : ℤ) - p.2 = (n : ℤ) + p.1 by ring, zpowME_add, zpowME_coe_nat]
          have h3 := hz p.1 p.2 n
          have hca0 : c * a⁻¹ ≠ 0 := by intro h0; rw [h0, norm_zero] at hca_norm; norm_num at hca_norm
          have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha; norm_num at ha
          simp only [U, V, b, h1, h2, h3, ω]
          rw [zpow_add₀ hca0, zpow_natCast]
          have hcancel : a ^ p.2 * a ^ (-p.2) = 1 := by rw [← zpow_add₀ ha0, add_neg_cancel, zpow_zero]
          calc
            (c * a⁻¹) ^ (p.1 + p.2) * (c * a⁻¹) ^ n * g' (T.B^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) *
                f' (T.A^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) * h' (zpowME T.A (p.1 + p.2 + 2 * (n : ℤ)) z)
              = ((c * a⁻¹) ^ (p.1 + p.2) * (a ^ p.2 * a ^ (-p.2))) * (c * a⁻¹) ^ n *
                  f' (T.A^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) *
                  g' (T.B^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) *
                  h' (zpowME T.A (p.1 + p.2 + 2 * (n : ℤ)) z) := by rw [hcancel]; ring
            _ = (c * a⁻¹) ^ (p.1 + p.2) * a ^ p.2 *
                  (f' (T.A^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) *
                    g' (T.B^[n] (zpowME T.A p.1 (zpowME T.B p.2 z))) *
                    (a ^ (-p.2) * (c * a⁻¹) ^ n * h' (zpowME T.A (p.1 + p.2 + 2 * (n : ℤ)) z))) := by ring
        have hdiff_norm : ∀ l r : ℕ,
            ‖triAvg U V b r p.1 p.2 - triAvg U V b l p.1 p.2‖ =
            ‖F r (zpowME T.A p.1 (zpowME T.B p.2 z)) - F l (zpowME T.A p.1 (zpowME T.B p.2 z))‖ := by
          intro l r
          rw [hfac r, hfac l, ← mul_sub, norm_mul, hω_norm, one_mul]
        apply le_antisymm <;> rw [le_disjointJumps_iff]
        · rcases le_disjointJumps_iff.mp le_rfl with ⟨l, r, hlr, hord, hjmp⟩
          exact ⟨l, r, hlr, hord, fun i => by rw [hdiff_norm]; exact hjmp i⟩
        · rcases le_disjointJumps_iff.mp le_rfl with ⟨l, r, hlr, hord, hjmp⟩
          exact ⟨l, r, hlr, hord, fun i => by rw [← hdiff_norm]; exact hjmp i⟩
      have hsum_eq :
          ((m : ℝ) * ((IntSquare H 0 0).card : ℝ))⁻¹ *
            ∑ p ∈ IntSquare H 0 0,
              (min m (disjointJumps δ H (fun N => F N (zpowME T.A p.1 (zpowME T.B p.2 z)))) : ℝ) =
          cappedJumpMean δ m H 0 0 U V b := by
        unfold cappedJumpMean
        congr 1
        exact Finset.sum_congr rfl fun p hp => by rw [hjmp_eq p hp]
      rw [hsum_eq]
      exact cappedJumpMean_le_sup δ m hH 0 0 hU hV hb
    -- Integrate hpt over z ∂T.μ
    let ψ : T.X → ℝ := fun z => (min m (disjointJumps δ H (fun N => F N z)) : ℝ)
    have hψ_meas : Measurable ψ := measurable_min_disjointJumps δ H m hF_meas
    have hψ_bound : ∀ z, ‖ψ z‖ ≤ (m : ℝ) := fun z => by
      dsimp only [ψ]
      rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    have hψ_int : Integrable ψ T.μ :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable (m : ℝ) (Eventually.of_forall hψ_bound)
    have hshift_int : ∀ p : ℤ × ℤ, Integrable (fun z => ψ (zpowME T.A p.1 (zpowME T.B p.2 z))) T.μ := by
      intro p
      let e : T.X ≃ᵐ T.X := (zpowME T.B p.2).trans (zpowME T.A p.1)
      have hmeas : Measurable (fun z => ψ (e z)) := hψ_meas.comp e.measurable
      exact Integrable.of_bound hmeas.aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun z => hψ_bound (e z))
    have hshift_eq : ∀ p : ℤ × ℤ,
        ∫ z, ψ (zpowME T.A p.1 (zpowME T.B p.2 z)) ∂T.μ = ∫ z, ψ z ∂T.μ := by
      intro p
      let e : T.X ≃ᵐ T.X := (zpowME T.B p.2).trans (zpowME T.A p.1)
      have hmp : MeasurePreserving e T.μ T.μ :=
        (zpowME_measurePreserving T.hA p.1).comp (zpowME_measurePreserving T.hB p.2)
      exact hmp.integral_comp e.measurableEmbedding ψ
    have hsum_int : ∀ S : Finset (ℤ × ℤ),
        Integrable (fun z => ∑ p ∈ S, ψ (zpowME T.A p.1 (zpowME T.B p.2 z))) T.μ ∧
        ∫ z, (∑ p ∈ S, ψ (zpowME T.A p.1 (zpowME T.B p.2 z))) ∂T.μ =
          (S.card : ℝ) * ∫ z, ψ z ∂T.μ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp [integrable_zero]
      | insert a s ha ih =>
        have hfun : (fun z => ∑ p ∈ insert a s, ψ (zpowME T.A p.1 (zpowME T.B p.2 z))) =
            fun z => ψ (zpowME T.A a.1 (zpowME T.B a.2 z)) +
              ∑ p ∈ s, ψ (zpowME T.A p.1 (zpowME T.B p.2 z)) := by
          ext z; exact Finset.sum_insert ha
        rw [hfun]
        refine ⟨(hshift_int a).add ih.1, ?_⟩
        rw [integral_add (hshift_int a) ih.1, hshift_eq a, ih.2, Finset.card_insert_of_notMem ha]
        push_cast; ring
    have hlhs_int : Integrable (fun z =>
        ((m : ℝ) * ((IntSquare H 0 0).card : ℝ))⁻¹ *
          ∑ p ∈ IntSquare H 0 0, ψ (zpowME T.A p.1 (zpowME T.B p.2 z))) T.μ :=
      (hsum_int (IntSquare H 0 0)).1.const_mul _
    have hineq := integral_mono_ae hlhs_int (integrable_const _) hpt
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, (hsum_int (IntSquare H 0 0)).2] at hineq
    have hsimp : ((m : ℝ) * ((IntSquare H 0 0).card : ℝ))⁻¹ *
        (((IntSquare H 0 0).card : ℝ) * ∫ z, ψ z ∂T.μ) =
        (m : ℝ)⁻¹ * ∫ z, ψ z ∂T.μ := by
      field_simp [hQ_pos.ne', hm_pos.ne']
    rwa [hsimp] at hineq
  -- Step 4: Send H → ∞, then m → ∞, then take countable union over δ = 1/(j+1)
  have hzero_inf : ∀ δ : ℝ, 0 < δ →
      T.μ {z : T.X | ∀ m : ℕ, ∃ H : ℕ, m ≤ disjointJumps δ H (fun N => F N z)} = 0 := by
    intro δ hδ
    let E_inf : Set T.X := {z : T.X | ∀ m : ℕ, ∃ H : ℕ, m ≤ disjointJumps δ H (fun N => F N z)}
    have hle_sup : ∀ m : ℕ, 0 < m → T.μ E_inf ≤ ENNReal.ofReal (supCappedJumpMean δ m) := by
      intro m hm
      let A : ℕ → Set T.X := fun H => {z : T.X | m ≤ disjointJumps δ H (fun N => F N z)}
      have hsub : E_inf ⊆ ⋃ H : ℕ, A H := fun z hz => Set.mem_iUnion.mpr (hz m)
      have hmono : Monotone A := fun H₁ H₂ hH z hz =>
        le_trans hz (disjointJumps_mono_horizon hH _)
      have hA_meas : ∀ H, MeasurableSet (A H) := fun H => measurableSet_le_disjointJumps δ H m hF_meas
      have hA_bound : ∀ H : ℕ, T.μ (A H) ≤ ENNReal.ofReal (supCappedJumpMean δ m) := by
        intro H
        by_cases hH : H = 0
        · subst hH
          have hempty : A 0 = ∅ := by
            ext z; simp only [A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
            have := disjointJumps_le_length δ 0 (fun N => F N z)
            omega
          rw [hempty, measure_empty]
          exact zero_le
        · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          let ψ : T.X → ℝ := fun z => (min m (disjointJumps δ H (fun N => F N z)) : ℝ)
          have hψ_meas : Measurable ψ := measurable_min_disjointJumps δ H m hF_meas
          have hψ_int : Integrable ψ T.μ := by
            refine Integrable.of_bound hψ_meas.aestronglyMeasurable (m : ℝ) (Eventually.of_forall fun z => ?_)
            dsimp only [ψ]
            rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
            exact min_le_left _ _
          have hmarkov : (m : ℝ) * (T.μ (A H)).toReal ≤ ∫ z, ψ z ∂T.μ := by
            calc (m : ℝ) * (T.μ (A H)).toReal
                = ∫ _z in A H, (m : ℝ) ∂T.μ := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
              _ ≤ ∫ z in A H, ψ z ∂T.μ := by
                  apply setIntegral_mono_on (integrableOn_const (measure_ne_top T.μ (A H)))
                    hψ_int.integrableOn (hA_meas H)
                  intro z hz
                  dsimp only [ψ, A] at hz ⊢
                  exact le_min le_rfl (Nat.cast_le.mpr hz)
              _ ≤ ∫ z, ψ z ∂T.μ := by
                  apply setIntegral_le_integral hψ_int
                  exact Eventually.of_forall fun z => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hreal : (T.μ (A H)).toReal ≤ supCappedJumpMean δ m := by
            calc (T.μ (A H)).toReal
                = (m : ℝ)⁻¹ * ((m : ℝ) * (T.μ (A H)).toReal) := by field_simp [hm_pos.ne']
              _ ≤ (m : ℝ)⁻¹ * ∫ z, ψ z ∂T.μ :=
                  mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hm_pos.le)
              _ ≤ supCappedJumpMean δ m := hint_bound δ hδ m H hm hHpos
          rw [← ENNReal.ofReal_toReal (measure_ne_top T.μ (A H))]
          exact ENNReal.ofReal_le_ofReal hreal
      calc T.μ E_inf ≤ T.μ (⋃ H : ℕ, A H) := measure_mono hsub
        _ = ⨆ H : ℕ, T.μ (A H) := hmono.measure_iUnion
        _ ≤ ENNReal.ofReal (supCappedJumpMean δ m) := iSup_le hA_bound
    have htoReal_zero : (T.μ E_inf).toReal ≤ 0 := by
      have htend : Tendsto (fun m : ℕ => supCappedJumpMean δ m) atTop (𝓝 0) := hfin δ hδ
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h1 := hle_sup m hm
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (supCappedJumpMean_nonneg δ m)] at h2
    have hzero : (T.μ E_inf).toReal = 0 := le_antisymm htoReal_zero ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top T.μ E_inf)
  have hbad_union : T.μ (⋃ j : ℕ,
      {z : T.X | ∀ m : ℕ, ∃ H : ℕ, m ≤ disjointJumps (1 / ((j : ℝ) + 1)) H (fun N => F N z)}) = 0 := by
    refine measure_iUnion_null fun j => hzero_inf (1 / ((j : ℝ) + 1)) (by positivity)
  have hconv_norm : ∀ᵐ z ∂T.μ, Converges (fun N => F N z) := by
    filter_upwards [compl_mem_ae_iff.mpr hbad_union] with z hz
    have hcauchy : CauchySeq (fun N => F N z) := by
      by_contra hnc
      obtain ⟨j, hj⟩ := not_cauchySeq_imp_unbounded_jumps hnc
      exact hz (Set.mem_iUnion.mpr ⟨j, hj⟩)
    exact cauchySeq_tendsto_of_complete hcauchy
  -- Step 5: Undo the normalization M^3
  filter_upwards [hconv_norm] with z ⟨L, hL⟩
  refine ⟨(M : ℂ) ^ 3 * L, ?_⟩
  have hscale : (fun N => tripleAvg T f g h N z) = fun N => (M : ℂ) ^ 3 * F N z := by
    ext N
    unfold F tripleAvg
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
    simp only [f', g', h']
    field_simp [hM0]
  rw [hscale]
  exact hL.const_mul ((M : ℂ) ^ 3)

/-- **Theorem 1.1 (`sc:ergodic`)**: Pointwise a.e. convergence of triple ergodic averages
for three commuting invertible measure-preserving maps on an arbitrary probability space
when `h ∘ A = h ∘ B` and `h ∘ C = h ∘ A ∘ B` almost everywhere, deduced unconditionally
from Theorem 1.2 (`sc:finite`). -/
theorem theorem_1_1_from_finite (T : CommutingTriple) (hfin : FiniteJumpEstimate)
    {f g h : T.X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g)
    (hh : BoundedMeasurable h)
    (hAB_eq : ∀ᵐ x ∂T.μ, h (T.A x) = h (T.B x))
    (hC_eq : ∀ᵐ x ∂T.μ, h (T.C x) = h (T.A (T.B x))) :
    ∀ᵐ x ∂T.μ, Converges (fun N => tripleAvg T f g h N x) :=
  ergodic_pointwise_twisted T hfin hf hg hh (a := 1) (c := 1) norm_one norm_one
    (by simpa using hAB_eq) (by simpa using hC_eq)

end ThreeCommuting
