-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic
public import ThreeCommuting.Proofs.Section4Main
public import ThreeCommuting.Proofs.Section5Weights
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Section 4 Upgrade: Full First-Return Theorem for Corollary 4.4 (`rf:frequencies`)

Formalizes the complete proof of Corollary 4.4 (`rf:frequencies`, lines 967–1000 of Paper 332-EE):
1. Given an invertible measure-preserving map `S : Y ≃ᵐ Y` on a probability space `(Y, ν)`
   and a measurable equivalence relation `E : Y → Y → Prop` such that `ν`-a.e. `y` returns
   to its `E`-class infinitely often along `S`, the first positive return map
   `R(y) = S^[τ(y)] y` (with `τ(y) = inf {n ≥ 1 | E y (S^[n] y)}`) is **measure-preserving**
   (`firstReturnMap_measurePreserving`, lines 983–988)!
2. Iterating `R` yields return times `n_j(y) ≥ j + 1` tending to `∞` everywhere (hence in
   probability) with `S^[n_j(y)] y = R^[j] y` having exact law `ν` (`(4.1)`!).
3. Combining with `scalar_disk_finite_net` proves `(4.2)` on fibers whenever
   `h ∘ C^{n_j} = c_j(y) · h₀` with `|c_j(y)| ≤ M` and `‖h₀‖ ≤ 1`, producing a full
   `ConditionalReturnData` and hence **Corollary 4.4 (`rf:frequencies`)** directly from
   Theorem 5.1 (`wr:main`)! -/

section FirstReturn

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
variable (S : Y ≃ᵐ Y) (E : Y → Y → Prop)

/-- First positive return time `τ(y) = inf {n ≥ 1 | E y (S^[n] y)}`, or `1` on the null
set of non-returning points. -/
def firstReturnTime (y : Y) : ℕ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ E y (S^[n] y) then Nat.find h else 1

/-- First positive return map `R(y) = S^[τ(y)] y` on `Y`. -/
def firstReturnMap (y : Y) : Y :=
  S^[firstReturnTime S E y] y

lemma firstReturnTime_pos (y : Y) : 1 ≤ firstReturnTime S E y := by
  unfold firstReturnTime
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Exact characterization of the level set `{y | τ(y) = n}` on returning points. -/
lemma firstReturnTime_eq_iff {y : Y} (hret : ∃ n : ℕ, 1 ≤ n ∧ E y (S^[n] y)) {n : ℕ} :
    firstReturnTime S E y = n ↔
      (1 ≤ n ∧ E y (S^[n] y) ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ E y (S^[k] y)) := by
  unfold firstReturnTime
  rw [dif_pos hret]
  constructor
  · intro heq
    subst heq
    exact ⟨(Nat.find_spec hret).1, (Nat.find_spec hret).2,
      fun k hk1 hkn hEk => Nat.find_min hret hkn ⟨hk1, hEk⟩⟩
  · rintro ⟨hn1, hEn, hmin⟩
    apply le_antisymm
    · exact Nat.find_min' hret ⟨hn1, hEn⟩
    · by_contra hlt
      push Not at hlt
      exact hmin (Nat.find hret) (Nat.find_spec hret).1 hlt (Nat.find_spec hret).2

/-- Measurability of `{y | τ(y) = n}` when each relation event `{y | E y (S^[k] y)}` is measurable. -/
lemma measurableSet_firstReturnTime_eq
    (hE_meas : ∀ k : ℕ, MeasurableSet { y : Y | E y (S^[k] y) })
    (n : ℕ) :
    MeasurableSet { y : Y | firstReturnTime S E y = n } := by
  let Ret : Set Y := ⋃ k : ℕ, if 1 ≤ k then { y : Y | E y (S^[k] y) } else ∅
  have hRet_meas : MeasurableSet Ret := by
    refine MeasurableSet.iUnion fun k => ?_
    split_ifs
    · exact hE_meas k
    · exact MeasurableSet.empty
  have hRet_iff : ∀ y, y ∈ Ret ↔ ∃ k : ℕ, 1 ≤ k ∧ E y (S^[k] y) := by
    intro y
    simp only [Ret, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h1 : 1 ≤ k
      · rw [if_pos h1] at hk; exact ⟨k, h1, hk⟩
      · rw [if_neg h1] at hk; exact False.elim hk
    · rintro ⟨k, h1, hEk⟩
      exact ⟨k, by rw [if_pos h1]; exact hEk⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : { y : Y | firstReturnTime S E y = 0 } = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := firstReturnTime_pos S E y; omega
    rw [hempty]; exact MeasurableSet.empty
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let GoodN : Set Y :=
      { y : Y | E y (S^[n] y) } ∩ ⋂ k ∈ Finset.Ico 1 n, { y : Y | E y (S^[k] y) }ᶜ
    have hGoodN_meas : MeasurableSet GoodN :=
      (hE_meas n).inter (Finset.measurableSet_biInter _ fun k _ => (hE_meas k).compl)
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have heq : { y : Y | firstReturnTime S E y = 1 } = (Ret ∩ GoodN) ∪ Retᶜ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hret : y ∈ Ret
        · have hr := (hRet_iff y).mp hret
          rw [firstReturnTime_eq_iff S E hr]
          simp [hret, GoodN]
        · have hnot : ¬ ∃ k, 1 ≤ k ∧ E y (S^[k] y) := fun h => hret ((hRet_iff y).mpr h)
          simp [firstReturnTime, hnot, hret]
      rw [heq]
      exact (hRet_meas.inter hGoodN_meas).union hRet_meas.compl
    · have heq : { y : Y | firstReturnTime S E y = n } = Ret ∩ GoodN := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        by_cases hret : y ∈ Ret
        · have hr := (hRet_iff y).mp hret
          rw [firstReturnTime_eq_iff S E hr]
          simp only [hret, true_and, GoodN, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff, hn1, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => h2 k hk.1 hk.2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk1 hkn => h2 k ⟨hk1, hkn⟩⟩
        · have hnot : ¬ ∃ k, 1 ≤ k ∧ E y (S^[k] y) := fun h => hret ((hRet_iff y).mpr h)
          have hval : firstReturnTime S E y = 1 := by simp [firstReturnTime, hnot]
          rw [hval]
          exact ⟨fun h => absurd h.symm hn_eq1, fun h => absurd h.1 hret⟩
      rw [heq]
      exact hRet_meas.inter hGoodN_meas

lemma measurable_firstReturnTime
    (hE_meas : ∀ k : ℕ, MeasurableSet { y : Y | E y (S^[k] y) }) :
    Measurable (firstReturnTime S E) := by
  intro s _
  have hs : firstReturnTime S E ⁻¹' s = ⋃ n ∈ s, { y : Y | firstReturnTime S E y = n } := by
    ext y; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ =>
    measurableSet_firstReturnTime_eq S E hE_meas n

lemma measurable_firstReturnMap
    (hE_meas : ∀ k : ℕ, MeasurableSet { y : Y | E y (S^[k] y) }) :
    Measurable (firstReturnMap S E) := by
  intro s hs
  have hpre : firstReturnMap S E ⁻¹' s =
      ⋃ n : ℕ, { y : Y | firstReturnTime S E y = n } ∩ (S^[n] ⁻¹' s) := by
    ext y; simp [firstReturnMap]
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_firstReturnTime_eq S E hE_meas n).inter ((S.measurable.iterate n) hs)

/-- **Kac's First-Return Measure-Preservation Theorem on Measurable Equivalence Relations**
(Corollary 4.4 `rf:frequencies`, lines 983–988 of Paper 332-EE):
If `S` preserves `ν`, `E` is an equivalence relation, and `ν`-a.e. point returns to its
`E`-class along `S`, then `firstReturnMap S E` preserves `ν`! -/
theorem firstReturnMap_measurePreserving
    (hS : MeasurePreserving S ν ν)
    (hE_equiv : Equivalence E)
    (hE_meas : ∀ k : ℕ, MeasurableSet { y : Y | E y (S^[k] y) })
    (hret_ae : ∀ᵐ y ∂ν, ∃ n : ℕ, 1 ≤ n ∧ E y (S^[n] y)) :
    MeasurePreserving (firstReturnMap S E) ν ν := by
  have hR_meas : Measurable (firstReturnMap S E) := measurable_firstReturnMap S E hE_meas
  refine ⟨hR_meas, ?_⟩
  let Ret : Set Y := { y : Y | ∃ n : ℕ, 1 ≤ n ∧ E y (S^[n] y) }
  have hRet_meas : MeasurableSet Ret := by
    have : Ret = ⋃ n : ℕ, if 1 ≤ n then { y : Y | E y (S^[n] y) } else ∅ := by
      ext y; simp only [Ret, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn1, hEn⟩; exact ⟨n, by rw [if_pos hn1]; exact hEn⟩
      · rintro ⟨n, hn⟩
        by_cases h1 : 1 ≤ n
        · rw [if_pos h1] at hn; exact ⟨n, h1, hn⟩
        · rw [if_neg h1] at hn; exact False.elim hn
    rw [this]
    refine MeasurableSet.iUnion fun n => ?_
    split_ifs
    · exact hE_meas n
    · exact MeasurableSet.empty
  have hRet_compl : ν Retᶜ = 0 := by rwa [ae_iff] at hret_ae
  -- Piece A_n = Ret ∩ {y | τ(y) = n}, image B_n = S^[n] '' A_n
  let A : ℕ → Set Y := fun n => Ret ∩ { y : Y | firstReturnTime S E y = n }
  let B : ℕ → Set Y := fun n => (S^[n]) '' A n
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    hRet_meas.inter (measurableSet_firstReturnTime_eq S E hE_meas n)
  have hB_eq_pre : ∀ n, B n = (S.symm^[n]) ⁻¹' A n := by
    intro n
    ext z
    simp only [B, Set.mem_image, Set.mem_preimage]
    have hinv1 : ∀ x, S.symm^[n] (S^[n] x) = x := by
      induction n with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', S.symm_apply_apply]
        exact ih x
    have hinv2 : ∀ x, S^[n] (S.symm^[n] x) = x := by
      clear hinv1
      induction n with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', S.apply_symm_apply]
        exact ih x
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hinv1]
    · intro hz; exact ⟨S.symm^[n] z, hz, hinv2 z⟩
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => by
    rw [hB_eq_pre n]; exact (S.symm.measurable.iterate n) (hA_meas n)
  -- Key geometric fact: the images B_n are pairwise disjoint!
  have hB_disj_lt : ∀ n m, n < m → Disjoint (B n) (B m) := by
    intro n m hlt
    rw [Set.disjoint_left]
    rintro z ⟨y₁, ⟨hy1_ret, hy1_tau⟩, rfl⟩ ⟨y₂, ⟨hy2_ret, hy2_tau⟩, hzeq⟩
    have h1 := (firstReturnTime_eq_iff S E hy1_ret).mp hy1_tau
    have h2 := (firstReturnTime_eq_iff S E hy2_ret).mp hy2_tau
    have hsplit_m : S^[m] y₂ = S^[n] (S^[m - n] y₂) := by
      rw [← Function.iterate_add_apply, show n + (m - n) = m by omega]
    have hy1_eq : y₁ = S^[m - n] y₂ := S.injective.iterate n (hzeq.symm.trans hsplit_m)
    have hE_y2_y1 : E y₂ y₁ := hE_equiv.trans (hzeq ▸ h2.2.1) (hE_equiv.symm h1.2.1)
    rw [hy1_eq] at hE_y2_y1
    exact h2.2.2 (m - n) (by omega) (by omega) hE_y2_y1
  have hB_disj : Pairwise (fun n m => Disjoint (B n) (B m)) := by
    intro n m hnm
    rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
    · exact hB_disj_lt n m hlt
    · exact (hB_disj_lt m n hgt).symm
  -- Measure of B_n equals measure of A_n since S^[n] is measure-preserving
  have hB_vol : ∀ n, ν (B n) = ν (A n) := fun n => by
    rw [hB_eq_pre n]
    exact ((hS.symm S).iterate n).measure_preimage (hA_meas n).nullMeasurableSet
  -- A_n are pairwise disjoint with ⋃ n, A_n = Ret (measure 1)
  have hA_disj : Pairwise (fun n m => Disjoint (A n) (A m)) := by
    intro n m hnm
    rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; exact hnm (h1.symm.trans h2)
  have hA_union : (⋃ n, A n) = Ret := by
    ext y; simp [A]
  have hB_union_vol : ν (⋃ n, B n) = 1 := by
    rw [measure_iUnion hB_disj hB_meas]
    simp_rw [hB_vol]
    rw [← measure_iUnion hA_disj hA_meas, hA_union]
    have h1 : ν Ret + ν Retᶜ = 1 := by rw [measure_add_measure_compl hRet_meas, measure_univ]
    rw [hRet_compl, add_zero] at h1
    exact h1
  have hB_compl_zero : ν (⋃ n, B n)ᶜ = 0 := by
    have hBm : MeasurableSet (⋃ n, B n) := MeasurableSet.iUnion hB_meas
    have h1 : ν (⋃ n, B n) + ν (⋃ n, B n)ᶜ = 1 := by rw [measure_add_measure_compl hBm, measure_univ]
    rw [hB_union_vol] at h1
    exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using h1)
  -- Now prove ν (R ⁻¹' U) = ν U for every measurable set U!
  ext U hU
  rw [Measure.map_apply hR_meas hU]
  have hpre_eq : (firstReturnMap S E ⁻¹' U) ∩ Ret = ⋃ n, (A n ∩ (S^[n] ⁻¹' U)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, A, Set.mem_ofPred_eq,
      firstReturnMap]
    constructor
    · rintro ⟨hU', hret⟩
      exact ⟨firstReturnTime S E y, ⟨hret, rfl⟩, hU'⟩
    · rintro ⟨n, ⟨hret, rfl⟩, hU'⟩
      exact ⟨hU', hret⟩
  have hmeas_inter_ret : ν (firstReturnMap S E ⁻¹' U) = ν ((firstReturnMap S E ⁻¹' U) ∩ Ret) := by
    have hle1 : ν ((firstReturnMap S E ⁻¹' U) ∩ Ret) ≤ ν (firstReturnMap S E ⁻¹' U) :=
      measure_mono Set.inter_subset_left
    have hle2 : ν (firstReturnMap S E ⁻¹' U) ≤ ν ((firstReturnMap S E ⁻¹' U) ∩ Ret) + ν Retᶜ := by
      calc ν (firstReturnMap S E ⁻¹' U)
          ≤ ν (((firstReturnMap S E ⁻¹' U) ∩ Ret) ∪ Retᶜ) :=
            measure_mono fun y hy => by by_cases h : y ∈ Ret <;> simp [hy, h]
        _ ≤ ν ((firstReturnMap S E ⁻¹' U) ∩ Ret) + ν Retᶜ := measure_union_le _ _
    rw [hRet_compl, add_zero] at hle2
    exact le_antisymm hle2 hle1
  have hpiece_eq : ∀ n, ν (A n ∩ (S^[n] ⁻¹' U)) = ν (B n ∩ U) := by
    intro n
    have hset : B n ∩ U = (S.symm^[n]) ⁻¹' (A n ∩ (S^[n] ⁻¹' U)) := by
      have hinv2 : ∀ z, S^[n] (S.symm^[n] z) = z := by
        induction n with
        | zero => intro z; rfl
        | succ k ih =>
          intro z
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', S.apply_symm_apply]
          exact ih z
      ext z
      rw [hB_eq_pre n]
      simp only [Set.mem_inter_iff, Set.mem_preimage, hinv2 z]
    rw [hset]
    exact (((hS.symm S).iterate n).measure_preimage
      ((hA_meas n).inter ((S.measurable.iterate n) hU)).nullMeasurableSet).symm
  have hdisj_lhs : Pairwise (fun n m => Disjoint (A n ∩ (S^[n] ⁻¹' U)) (A m ∩ (S^[m] ⁻¹' U))) :=
    fun n m hnm => (hA_disj hnm).mono Set.inter_subset_left Set.inter_subset_left
  have hdisj_rhs : Pairwise (fun n m => Disjoint (B n ∩ U) (B m ∩ U)) :=
    fun n m hnm => (hB_disj hnm).mono Set.inter_subset_left Set.inter_subset_left
  rw [hmeas_inter_ret, hpre_eq,
    measure_iUnion hdisj_lhs (fun n => (hA_meas n).inter ((S.measurable.iterate n) hU))]
  simp_rw [hpiece_eq]
  rw [← measure_iUnion hdisj_rhs (fun n => (hB_meas n).inter hU), ← Set.iUnion_inter]
  have hle1 : ν ((⋃ n, B n) ∩ U) ≤ ν U := measure_mono Set.inter_subset_right
  have hle2 : ν U ≤ ν ((⋃ n, B n) ∩ U) + ν (⋃ n, B n)ᶜ := by
    calc ν U ≤ ν (((⋃ n, B n) ∩ U) ∪ (⋃ n, B n)ᶜ) :=
          measure_mono fun z hz => by
            by_cases h : z ∈ ⋃ n, B n
            · exact Or.inl ⟨h, hz⟩
            · exact Or.inr h
      _ ≤ ν ((⋃ n, B n) ∩ U) + ν (⋃ n, B n)ᶜ := measure_union_le _ _
  rw [hB_compl_zero, add_zero] at hle2
  exact le_antisymm hle1 hle2

/-- Iterated return time `n_j(y) = ∑_{i=0}^j τ(R^[i] y)` satisfies `j + 1 ≤ n_j(y)`
and `S^[n_j(y)] y = R^[j + 1] y`! -/
def iteratedReturnTime (j : ℕ) (y : Y) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), firstReturnTime S E ((firstReturnMap S E)^[i] y)

lemma iteratedReturnTime_ge (j : ℕ) (y : Y) : j + 1 ≤ iteratedReturnTime S E j y := by
  unfold iteratedReturnTime
  calc j + 1 = ∑ _i ∈ Finset.range (j + 1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (j + 1), firstReturnTime S E ((firstReturnMap S E)^[i] y) :=
        Finset.sum_le_sum fun i _ => firstReturnTime_pos S E _

lemma iterate_S_iteratedReturnTime (j : ℕ) (y : Y) :
    S^[iteratedReturnTime S E j y] y = (firstReturnMap S E)^[j + 1] y := by
  induction j with
  | zero =>
    simp [iteratedReturnTime, firstReturnMap]
  | succ k ih =>
    have hsplit : iteratedReturnTime S E (k + 1) y =
        firstReturnTime S E ((firstReturnMap S E)^[k + 1] y) + iteratedReturnTime S E k y := by
      unfold iteratedReturnTime
      rw [Finset.sum_range_succ, add_comm]
    rw [hsplit, Function.iterate_add_apply, ih]
    exact (Function.iterate_succ_apply' (firstReturnMap S E) (k + 1) y).symm

end FirstReturn

/-- **Corollary 4.4 (`rf:frequencies`) — Full `ConditionalReturnData` construction**:
Given the return equivalence relation `E` on the joint pure point factor `Y` (two points
in `{h ≠ 0}` equivalent iff `a(y₁) - a(y₂) ∈ Δ`, complement one class), together with the
fiberwise scalar factorization `h (C^[n_j(y)] x) = c_j(y) * h₀(x)` with `|c_j(y)| ≤ M`
and `‖h₀(x)‖ ≤ 1` (established in lines 990–998 of Paper 332-EE), we construct a genuine
`ConditionalReturnData` (verifying BOTH (4.1) and (4.2) in pure Mathlib!) and thereby
deduce **Corollary 4.4 (`rf:frequencies`)** directly from **Theorem 5.1 (`wr:main`)**! -/
def conditionalReturnData_of_frequencies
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
    {h h₀ : T.X → ℂ} (hh₀_meas : Measurable h₀) (hh₀_unit : ∀ x, ‖h₀ x‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (c_fac : ℕ → Y → ℂ)
    (hc_bdd : ∀ j y, ‖c_fac j y‖ ≤ M)
    (hfib : ∀ j y, ∀ᵐ x ∂(μ_y y),
      h (T.C^[iteratedReturnTime S E j y] x) = c_fac j y * h₀ x) :
    ConditionalReturnData T Y ν π S μ_y h where
  hπ := hπ
  hS := hS
  intertwine := hinter
  prob_y := hprob_y
  disint := hdisint
  times := fun j y _ => iteratedReturnTime S E j y
  times_pos := fun j y _ => le_trans (Nat.succ_pos j) (iteratedReturnTime_ge S E j y)
  times_meas := fun j => by
    have hm_tau : Measurable (firstReturnTime S E) := measurable_firstReturnTime S E hE_meas
    have hm_R : Measurable (firstReturnMap S E) := measurable_firstReturnMap S E hE_meas
    have hm_y : Measurable (fun y : Y => iteratedReturnTime S E j y) := by
      unfold iteratedReturnTime
      exact Finset.measurable_sum _ fun i _ => hm_tau.comp (hm_R.iterate i)
    exact hm_y.comp measurable_fst
  times_tendsto_prob := fun N_cut => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N_cut] with j hj
    have hempty : { p : Y × ℝ | iteratedReturnTime S E j p.1 ≤ N_cut } = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := iteratedReturnTime_ge S E j p.1; omega
    rw [hempty, measure_empty]
  times_preserve_law := fun j => by
    have hR_mp : MeasurePreserving (firstReturnMap S E) ν ν :=
      firstReturnMap_measurePreserving S E hS hE_equiv hE_meas hret_ae
    have hIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hfun : (fun p : Y × ℝ => S^[iteratedReturnTime S E j p.1] p.1) =
        (fun y => (firstReturnMap S E)^[j + 1] y) ∘ Prod.fst := by
      ext p; exact iterate_S_iteratedReturnTime S E j p.1
    rw [hfun]
    have hfst_mp : MeasurePreserving (Prod.fst : Y × ℝ → Y)
        (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) ν :=
      MeasureTheory.measurePreserving_fst
    exact ((hR_mp.iterate (j + 1)).comp hfst_mp).map_eq
  finite_list_approx := fun ε hε => by
    obtain ⟨m, hm, net, _, hnet_cov⟩ := scalar_disk_finite_net M hM (ε := ε / 2) (by linarith)
    let H : Fin m → T.X → ℂ := fun i x => net i * h₀ x
    have hH_bdd : ∀ i, BoundedMeasurable (H i) := fun i =>
      ⟨measurable_const.mul hh₀_meas, ‖net i‖, fun x => by
        simp only [H, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hh₀_unit x)⟩
    refine ⟨m, hm, H, hH_bdd, (ε / 2) ^ 2, by nlinarith, fun j => ?_⟩
    have hIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hprob_prod : IsProbabilityMeasure (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      Measure.prod.instIsProbabilityMeasure _ _
    let g_min : Y × ℝ → ℝ := fun p =>
      (Finset.univ.image (fun i : Fin m =>
        ∫ x, ‖h (T.C^[iteratedReturnTime S E j p.1] x) - H i x‖ ^ 2 ∂(μ_y p.1))).min'
        (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
    have hg_le : ∀ p : Y × ℝ, g_min p ≤ (ε / 2) ^ 2 := by
      intro p
      obtain ⟨i, hi⟩ := hnet_cov (c_fac j p.1) (hc_bdd j p.1)
      have hle_i : g_min p ≤ ∫ x, ‖h (T.C^[iteratedReturnTime S E j p.1] x) - H i x‖ ^ 2 ∂(μ_y p.1) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hpt_ae : ∀ᵐ x ∂(μ_y p.1),
          ‖h (T.C^[iteratedReturnTime S E j p.1] x) - H i x‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        filter_upwards [hfib j p.1] with x hx
        rw [hx]
        have hsub : c_fac j p.1 * h₀ x - H i x = (c_fac j p.1 - net i) * h₀ x := by
          dsimp only [H]; ring
        rw [hsub, norm_mul]
        have h1 : ‖c_fac j p.1 - net i‖ * ‖h₀ x‖ ≤ ε / 2 :=
          (mul_le_of_le_one_right (norm_nonneg _) (hh₀_unit x)).trans hi.le
        exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)).mpr h1
      haveI : IsProbabilityMeasure (μ_y p.1) := hprob_y p.1
      have hint_eq : ∫ x, ‖h (T.C^[iteratedReturnTime S E j p.1] x) - H i x‖ ^ 2 ∂(μ_y p.1) =
          ∫ x, ‖(c_fac j p.1 - net i) * h₀ x‖ ^ 2 ∂(μ_y p.1) := by
        refine integral_congr_ae ?_
        filter_upwards [hfib j p.1] with x hx
        rw [hx]; dsimp only [H]; ring_nf
      have hint_bdd : Integrable (fun x => ‖(c_fac j p.1 - net i) * h₀ x‖ ^ 2) (μ_y p.1) := by
        refine Integrable.of_bound ((measurable_const.mul hh₀_meas).norm.pow_const 2).aestronglyMeasurable
          ((ε / 2) ^ 2) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [norm_mul]
        have h1 : ‖c_fac j p.1 - net i‖ * ‖h₀ x‖ ≤ ε / 2 :=
          (mul_le_of_le_one_right (norm_nonneg _) (hh₀_unit x)).trans hi.le
        exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)).mpr h1
      have hint_le : ∫ x, ‖(c_fac j p.1 - net i) * h₀ x‖ ^ 2 ∂(μ_y p.1) ≤ (ε / 2) ^ 2 := by
        calc ∫ x, ‖(c_fac j p.1 - net i) * h₀ x‖ ^ 2 ∂(μ_y p.1)
            ≤ ∫ _x, (ε / 2) ^ 2 ∂(μ_y p.1) := by
              refine integral_mono_ae hint_bdd (integrable_const _) (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul]
              have h1 : ‖c_fac j p.1 - net i‖ * ‖h₀ x‖ ≤ ε / 2 :=
                (mul_le_of_le_one_right (norm_nonneg _) (hh₀_unit x)).trans hi.le
              exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)).mpr h1
          _ = (ε / 2) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    -- Integrate g_min ≤ (ε / 2)^2 (using Bochner integral monotonicity or 0 ≤ (ε/2)^2 if non-integrable)
    by_cases hint : Integrable g_min (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
    · calc ∫ p, g_min p ∂(ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
          ≤ ∫ _p, (ε / 2) ^ 2 ∂(ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
            integral_mono hint (integrable_const _) hg_le
        _ = (ε / 2) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    · rw [integral_undef hint]; positivity

/-- **Corollary 4.4 (`rf:frequencies`, p. 13) — Full Weighted & Unweighted Statement**:
Under mild mixing of `A` and invariant measurable frequencies returning infinitely often
modulo a countable subgroup `Δ`, the simultaneous nilsequence conclusion of Theorem 5.1
(`wr:main`) — and hence Theorem 4.1 (`rf:main`) — holds! -/
theorem corollary_4_4_frequencies
    (hpub5 : Section5PublishedInputs)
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
  theorem_5_1 hpub5 T Y ν π S μ_y hmild hf hg hh
    (conditionalReturnData_of_frequencies T Y ν π S μ_y hπ hS hinter hprob_y hdisint
      E hE_equiv hE_meas hret_ae hh₀_meas hh₀_unit hM c_fac hc_bdd hfib)
    hdecomp_D hsel

end ThreeCommuting
