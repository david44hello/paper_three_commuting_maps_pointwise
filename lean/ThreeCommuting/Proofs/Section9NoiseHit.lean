-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped Classical

namespace ThreeCommuting

/-! ### Section 9: Difference Hitting Lemma (Lemma 9.1 `sc:noisehit`)

Formalizes the core dimension-independent gap-splitting & Cauchy–Schwarz
engine of Lemma 9.1 (`sc:noisehit`, lines 1717–1790 of Paper 332-EE):
given any finite ordered scale set `Fin K`, a probability distribution `ν` on `Fin K`,
a random interval `I` satisfying `Pr(t ∈ I) ≤ h` for every `t : Fin K`, and the
hypercontractive decoupling inequality (9.1)
  `Pr(E ∧ T ∈ D) ≤ C * Pr(E)^(1/2) * ν(D)^(1 - 1/q)`
with `q ∈ (2, 3)`, we prove the dimension-independent bound
  `Pr(T ∈ I) ≤ (1 + C) * h^κ`
with `κ = (1/2) * (1/2 - 1/q) > 0` (100% pure Mathlib, zero external axioms!). -/

/-- A (possibly empty) interval in a finite linearly ordered set `Fin K`:
either `none` (empty) or `some (l, r)` with `l ≤ r`, representing `{t : Fin K | l ≤ t ∧ t ≤ r}`. -/
def memFinInterval {K : ℕ} (I : Option (Fin K × Fin K)) (t : Fin K) : Prop :=
  match I with
  | none => False
  | some (l, r) => l ≤ t ∧ t ≤ r

/-- **Greedy pivot partition of a finite probability distribution** (Lemma 9.1, lines 1776–1781):
Given nonnegative weights `w : Fin K → ℝ` with `∑ t, w t ≤ 1` and threshold `0 < b`,
there exists a subset `P : Finset (Fin K)` of at most `1 / b` pivot points and a pairwise
disjoint family `gaps` of subsets of `Fin K`, each of weight `≤ b`, such that every
nonempty interval in `Fin K` either contains a pivot `p ∈ P` or is contained in a
unique gap `G ∈ gaps`! -/
lemma exists_greedy_pivots {K : ℕ} (w : Fin K → ℝ) (hw_nn : ∀ t, 0 ≤ w t)
    (hw_sum : ∑ t : Fin K, w t ≤ 1) {b : ℝ} (hb : 0 < b) :
    ∃ (P : Finset (Fin K)) (gaps : Finset (Finset (Fin K))),
      (P.card : ℝ) ≤ 1 / b ∧
      (∀ G ∈ gaps, ∑ t ∈ G, w t ≤ b) ∧
      ((gaps : Set (Finset (Fin K))).PairwiseDisjoint id) ∧
      (∀ I : Option (Fin K × Fin K),
        (∃ t : Fin K, memFinInterval I t) →
        (∃ p ∈ P, memFinInterval I p) ∨
        (∃ G ∈ gaps, ∀ t : Fin K, memFinInterval I t → t ∈ G)) := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ K),
      ∃ (P : Finset (Fin K)) (gaps : Finset (Finset (Fin K))) (cur : Finset (Fin K)),
        (∀ p ∈ P, p.val < m) ∧
        (∀ G ∈ gaps, ∀ t ∈ G, t.val < m) ∧
        (∀ G ∈ gaps, ∀ t ∈ G, ∃ p ∈ P, t < p) ∧
        (∀ t ∈ cur, t.val < m) ∧
        (∀ G ∈ gaps, ∑ t ∈ G, w t ≤ b) ∧
        (∑ t ∈ cur, w t ≤ b) ∧
        ((P.card : ℝ) * b + ∑ t ∈ cur, w t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin K => t.val < m), w t) ∧
        ((gaps : Set (Finset (Fin K))).PairwiseDisjoint id) ∧
        (∀ G ∈ gaps, Disjoint G cur) ∧
        (∀ (l r : Fin K), l ≤ r → r.val < m →
          (∃ p ∈ P, l ≤ p ∧ p ≤ r) ∨
          (∃ G ∈ gaps, ∀ t : Fin K, l ≤ t → t ≤ r → t ∈ G) ∨
          (∀ t : Fin K, l ≤ t → t ≤ r → t ∈ cur)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp [hb.le], by simp,
        by simp, by simp, fun l r _ hr => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, gaps, cur, hPm, hgm, hg_lt_P, hcm, hg_wt, hc_wt, hP_cost, hg_disj, hg_cur, hcov⟩ :=
        ih (Nat.le_of_succ_le hm)
      let t_new : Fin K := ⟨m, hm⟩
      have ht_not_cur : t_new ∉ cur := fun h => by have h1 := hcm t_new h; dsimp only [t_new] at h1; omega
      have ht_not_P : t_new ∉ P := fun h => by have h1 := hPm t_new h; dsimp only [t_new] at h1; omega
      have ht_not_g : ∀ G ∈ gaps, t_new ∉ G := fun G hG h => by
        have h1 := hgm G hG t_new h; dsimp only [t_new] at h1; omega
      have hfilt_succ : Finset.univ.filter (fun t : Fin K => t.val < m + 1) =
          insert t_new (Finset.univ.filter (fun t : Fin K => t.val < m)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t_new]
        omega
      have ht_not_filt : t_new ∉ Finset.univ.filter (fun t : Fin K => t.val < m) := by
        simp [t_new]
      by_cases hreach : b ≤ (∑ t ∈ cur, w t) + w t_new
      · -- Place pivot at t_new, freeze cur into gaps (if nonempty), reset cur' = ∅!
        let P' := insert t_new P
        let gaps' := if cur.Nonempty then insert cur gaps else gaps
        refine ⟨P', gaps', ∅, ?_, ?_, ?_, by simp, ?_, by simp [hb.le], ?_, ?_, by simp, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt (hPm p hp')
        · intro G hG t ht
          dsimp only [gaps'] at hG
          split_ifs at hG with hne
          · rcases Finset.mem_insert.mp hG with rfl | hG'
            · exact Nat.lt_succ_of_lt (hcm t ht)
            · exact Nat.lt_succ_of_lt (hgm G hG' t ht)
          · exact Nat.lt_succ_of_lt (hgm G hG t ht)
        · intro G hG t ht
          dsimp only [gaps'] at hG
          split_ifs at hG with hne
          · rcases Finset.mem_insert.mp hG with rfl | hG'
            · exact ⟨t_new, Finset.mem_insert_self _ _, hcm t ht⟩
            · obtain ⟨p, hp, htp⟩ := hg_lt_P G hG' t ht
              exact ⟨p, Finset.mem_insert_of_mem hp, htp⟩
          · obtain ⟨p, hp, htp⟩ := hg_lt_P G hG t ht
            exact ⟨p, Finset.mem_insert_of_mem hp, htp⟩
        · intro G hG
          dsimp only [gaps'] at hG
          split_ifs at hG with hne
          · rcases Finset.mem_insert.mp hG with rfl | hG'
            · exact hc_wt
            · exact hg_wt G hG'
          · exact hg_wt G hG
        · -- Cost invariant: (|P'| * b) + 0 = (|P| * b) + b ≤ (|P| * b) + (∑ cur + w t_new) ≤ ∑_{t < m+1} w t!
          rw [Finset.sum_empty, add_zero, Finset.card_insert_of_notMem ht_not_P,
            hfilt_succ, Finset.sum_insert ht_not_filt]
          push_cast
          linarith
        · dsimp only [gaps']
          split_ifs with hne
          · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
            exact ⟨hg_disj, fun G hG _ => (hg_cur G hG).symm⟩
          · exact hg_disj
        · intro l r hlr hrm
          by_cases hr_eq : r = t_new
          · subst hr_eq
            exact Or.inl ⟨t_new, Finset.mem_insert_self _ _, hlr, le_rfl⟩
          · have hr_lt : r.val < m := by
              have : r.val ≠ m := fun h => hr_eq (Fin.ext h)
              omega
            rcases hcov l r hlr hr_lt with ⟨p, hp, h1, h2⟩ | ⟨G, hG, hsub⟩ | hcur
            · exact Or.inl ⟨p, Finset.mem_insert_of_mem hp, h1, h2⟩
            · refine Or.inr (Or.inl ⟨G, ?_, hsub⟩)
              dsimp only [gaps']; split_ifs
              · exact Finset.mem_insert_of_mem hG
              · exact hG
            · refine Or.inr (Or.inl ⟨cur, ?_, hcur⟩)
              have hne : cur.Nonempty := ⟨l, hcur l le_rfl hlr⟩
              dsimp only [gaps']; rw [if_pos hne]
              exact Finset.mem_insert_self _ _
      · -- Add t_new to cur
        let cur' := insert t_new cur
        refine ⟨P, gaps, cur', ?_, ?_, hg_lt_P, ?_, hg_wt, ?_, ?_, hg_disj, ?_, ?_⟩
        · intro p hp; exact Nat.lt_succ_of_lt (hPm p hp)
        · intro G hG t ht; exact Nat.lt_succ_of_lt (hgm G hG t ht)
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt (hcm t ht')
        · rw [Finset.sum_insert ht_not_cur]; linarith
        · rw [Finset.sum_insert ht_not_cur, hfilt_succ, Finset.sum_insert ht_not_filt]
          linarith
        · intro G hG
          rw [Finset.disjoint_insert_right]
          exact ⟨ht_not_g G hG, hg_cur G hG⟩
        · intro l r hlr hrm
          by_cases hr_eq : r = t_new
          · by_cases hl_eq : l = t_new
            · refine Or.inr (Or.inr fun t h1 h2 => ?_)
              have ht_eq : t = t_new := le_antisymm (hr_eq ▸ h2) (hl_eq ▸ h1)
              rw [ht_eq]; exact Finset.mem_insert_self _ _
            · have hm_pos : 0 < m := by
                have : l.val ≠ m := fun h => hl_eq (Fin.ext h)
                have : l.val ≤ r.val := hlr
                have : r.val = m := congrArg Fin.val hr_eq
                omega
              let rprev : Fin K := ⟨m - 1, by omega⟩
              have hl_le : l ≤ rprev := by
                change l.val ≤ m - 1
                have hl_ne : l.val ≠ m := fun h => hl_eq (Fin.ext h)
                have hlr' : l.val ≤ r.val := hlr
                have hr_val : r.val = m := congrArg Fin.val hr_eq
                omega
              have hrprev_lt : rprev.val < m := by
                change m - 1 < m; omega
              rcases hcov l rprev hl_le hrprev_lt with ⟨p, hp, h1, h2⟩ | ⟨G, hG, hsub⟩ | hcur
              · refine Or.inl ⟨p, hp, h1, le_trans h2 ?_⟩
                show m - 1 ≤ r.val
                have : r.val = m := congrArg Fin.val hr_eq; omega
              · -- Since l ∈ G, hg_lt_P gives p ∈ P with l < p < m = r.val, so l ≤ p ≤ r!
                obtain ⟨p, hp, hlp⟩ := hg_lt_P G hG l (hsub l le_rfl hl_le)
                refine Or.inl ⟨p, hp, hlp.le, ?_⟩
                show p.val ≤ r.val
                have hp_lt : p.val < m := hPm p hp
                have hr_val : r.val = m := congrArg Fin.val hr_eq
                omega
              · refine Or.inr (Or.inr fun t h1 h2 => ?_)
                by_cases ht_eq : t = t_new
                · rw [ht_eq]; exact Finset.mem_insert_self _ _
                · have ht_le : t ≤ rprev := by
                    show t.val ≤ m - 1
                    have : t.val ≠ m := fun h => ht_eq (Fin.ext h)
                    have : t.val ≤ r.val := h2
                    have : r.val = m := congrArg Fin.val hr_eq
                    omega
                  exact Finset.mem_insert_of_mem (hcur t h1 ht_le)
          · have hr_lt : r.val < m := by
              have : r.val ≠ m := fun h => hr_eq (Fin.ext h)
              omega
            rcases hcov l r hlr hr_lt with ⟨p, hp, h1, h2⟩ | ⟨G, hG, hsub⟩ | hcur
            · exact Or.inl ⟨p, hp, h1, h2⟩
            · exact Or.inr (Or.inl ⟨G, hG, hsub⟩)
            · exact Or.inr (Or.inr fun t h1 h2 => Finset.mem_insert_of_mem (hcur t h1 h2))
  obtain ⟨P, gaps, cur, _, _, _, _, hg_wt, hc_wt, hP_cost, hg_disj, hg_cur, hcov⟩ := hrec K le_rfl
  let gaps_final := if cur.Nonempty then insert cur gaps else gaps
  refine ⟨P, gaps_final, ?_, ?_, ?_, ?_⟩
  · have hfilt_univ : Finset.univ.filter (fun t : Fin K => t.val < K) = Finset.univ := by
      ext t; simp [t.isLt]
    rw [hfilt_univ] at hP_cost
    have hcur_nn : 0 ≤ ∑ t ∈ cur, w t := Finset.sum_nonneg fun t _ => hw_nn t
    have hPb : (P.card : ℝ) * b ≤ 1 := by linarith
    exact (le_div_iff₀ hb).mpr hPb
  · intro G hG
    dsimp only [gaps_final] at hG
    split_ifs at hG with hne
    · rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact hc_wt
      · exact hg_wt G hG'
    · exact hg_wt G hG
  · dsimp only [gaps_final]
    split_ifs with hne
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hg_disj, fun G hG _ => (hg_cur G hG).symm⟩
    · exact hg_disj
  · intro I ⟨t₀, ht₀⟩
    cases I with
    | none => exact False.elim ht₀
    | some lr =>
      rcases lr with ⟨l, r⟩
      have hlr : l ≤ r := le_trans ht₀.1 ht₀.2
      rcases hcov l r hlr r.isLt with ⟨p, hp, h1, h2⟩ | ⟨G, hG, hsub⟩ | hcur
      · exact Or.inl ⟨p, hp, h1, h2⟩
      · refine Or.inr ⟨G, ?_, fun t ht => hsub t ht.1 ht.2⟩
        dsimp only [gaps_final]; split_ifs
        · exact Finset.mem_insert_of_mem hG
        · exact hG
      · refine Or.inr ⟨cur, ?_, fun t ht => hcur t ht.1 ht.2⟩
        have hne : cur.Nonempty := ⟨t₀, hcur t₀ ht₀.1 ht₀.2⟩
        dsimp only [gaps_final]; rw [if_pos hne]
        exact Finset.mem_insert_self _ _

/-- **Lemma 9.1 (`sc:noisehit`, Difference Hitting Lemma — gap-splitting & Cauchy–Schwarz bound)**:
Given a probability space `(Ω, μ)`, a scale variable `T : Ω → Fin K` with law `ν` (`ν(D) = μ.real {ω | T ω ∈ D}`),
a random interval `I : Ω → Option (Fin K × Fin K)` with `μ.real {ω | memFinInterval (I ω) t} ≤ h`
for every `t : Fin K`, and the hypercontractive decoupling inequality (9.1)
  `μ.real (E ∩ {ω | T ω ∈ D}) ≤ C * (μ.real E)^(1/2) * (ν D)^(1 - 1/q)`
for `q ∈ (2, 3)` and events `E` measurable in `I`, we prove the dimension-independent bound
  `μ.real {ω | memFinInterval (I ω) (T ω)} ≤ (1 + C) * h ^ ((1 / 2) * (1 / 2 - 1 / q))`! -/
theorem lemma_9_1_difference_hitting_from_decoupling {Ω : Type*} [MeasurableSpace Ω]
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
      (1 + C) * h ^ ((1 / 2 : ℝ) * (1 / 2 - 1 / q)) := by
  let b : ℝ := Real.sqrt h
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hh0
  have hb_le1 : b ≤ 1 := (Real.sqrt_le_sqrt hh1.le).trans_eq Real.sqrt_one
  let w : Fin K → ℝ := fun t => μ.real { ω | T ω = t }
  have hw_nn : ∀ t, 0 ≤ w t := fun t => measureReal_nonneg
  have hw_sum_eq : ∀ G : Finset (Fin K), ∑ t ∈ G, w t = μ.real { ω | T ω ∈ G } := by
    intro G
    have hdisj : (G : Set (Fin K)).PairwiseDisjoint (fun t => { ω | T ω = t }) := by
      intro t₁ _ t₂ _ hne
      change Disjoint { ω | T ω = t₁ } { ω | T ω = t₂ }
      rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hmeas : ∀ t ∈ G, MeasurableSet { ω | T ω = t } := fun t _ => hT (measurableSet_singleton t)
    have hun : { ω | T ω ∈ G } = ⋃ t ∈ G, { ω | T ω = t } := by ext ω; simp
    rw [hun, measureReal_def, measure_biUnion_finset hdisj hmeas,
      ENNReal.toReal_sum (fun t _ => measure_ne_top μ _)]
    rfl
  have hw_sum_le : ∑ t : Fin K, w t ≤ 1 := by
    rw [hw_sum_eq Finset.univ]
    have huniv : { ω | T ω ∈ (Finset.univ : Finset (Fin K)) } = Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]
  obtain ⟨P, gaps, hP_card, hg_wt, hg_disj, hcov⟩ := exists_greedy_pivots w hw_nn hw_sum_le hb_pos
  -- Cover {ω | T ω ∈ I ω} by (⋃ p ∈ P, {p ∈ I ω}) ∪ (⋃ G ∈ gaps, E G ∩ {T ω ∈ G})
  let E : Finset (Fin K) → Set Ω := fun G =>
    { ω | (∃ t, memFinInterval (I ω) t) ∧ ∀ t, memFinInterval (I ω) t → t ∈ G }
  have hsub : { ω | memFinInterval (I ω) (T ω) } ⊆
      (⋃ p ∈ P, { ω | memFinInterval (I ω) p }) ∪
      (⋃ G ∈ gaps, E G ∩ { ω | T ω ∈ G }) := by
    intro ω hω
    rcases hcov (I ω) ⟨T ω, hω⟩ with ⟨p, hp, hpI⟩ | ⟨G, hG, hGI⟩
    · exact Or.inl (Set.mem_biUnion hp hpI)
    · exact Or.inr (Set.mem_biUnion hG ⟨⟨⟨T ω, hω⟩, hGI⟩, hGI (T ω) hω⟩)
  have hle_union : μ.real { ω | memFinInterval (I ω) (T ω) } ≤
      (∑ p ∈ P, μ.real { ω | memFinInterval (I ω) p }) +
      (∑ G ∈ gaps, μ.real (E G ∩ { ω | T ω ∈ G })) := by
    have h1 : μ { ω | memFinInterval (I ω) (T ω) } ≤
        (∑ p ∈ P, μ { ω | memFinInterval (I ω) p }) +
        (∑ G ∈ gaps, μ (E G ∩ { ω | T ω ∈ G })) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)))
    have hne1 : (∑ p ∈ P, μ { ω | memFinInterval (I ω) p }) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun p _ => measure_ne_top μ _
    have hne2 : (∑ G ∈ gaps, μ (E G ∩ { ω | T ω ∈ G })) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun G _ => measure_ne_top μ _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h1
    rw [ENNReal.toReal_add hne1 hne2,
      ENNReal.toReal_sum (fun p _ => measure_ne_top μ _),
      ENNReal.toReal_sum (fun G _ => measure_ne_top μ _)] at h2
    exact h2
  -- Term 1: pivot hitting probability ≤ |P| * h ≤ h / b = √h
  have hterm1 : ∑ p ∈ P, μ.real { ω | memFinInterval (I ω) p } ≤ b := by
    calc ∑ p ∈ P, μ.real { ω | memFinInterval (I ω) p }
        ≤ ∑ _p ∈ P, h := Finset.sum_le_sum fun p _ => hpoint p
      _ = (P.card : ℝ) * h := by simp
      _ ≤ (1 / b) * h := mul_le_mul_of_nonneg_right hP_card hh0.le
      _ = b := by
          have hb2 : b * b = h := Real.mul_self_sqrt hh0.le
          field_simp [hb_pos.ne']
          linarith
  -- Term 2: gap hitting probability ≤ C * b^(1/2 - 1/q) by decoupling (9.1) + Cauchy–Schwarz!
  have hα_pos : 0 < (1 / 2 : ℝ) - 1 / q := by
    have : 1 / q < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
    linarith
  have hE_disj : (gaps : Set (Finset (Fin K))).PairwiseDisjoint E := by
    intro G₁ hG₁ G₂ hG₂ hne
    change Disjoint (E G₁) (E G₂)
    rw [Set.disjoint_left]
    rintro ω ⟨⟨t, ht⟩, h1⟩ ⟨_, h2⟩
    exact Finset.disjoint_left.mp (hg_disj hG₁ hG₂ hne) (h1 t ht) (h2 t ht)
  have hE_sum_le : ∑ G ∈ gaps, μ.real (E G) ≤ 1 := by
    have heq : ∑ G ∈ gaps, μ.real (E G) = μ.real (⋃ G ∈ gaps, E G) := by
      rw [measureReal_def, measure_biUnion_finset hE_disj (fun G _ => hI_sub G),
        ENNReal.toReal_sum (fun G _ => measure_ne_top μ _)]
      rfl
    rw [heq]
    have hle1 : μ (⋃ G ∈ gaps, E G) ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hG_sum_le : ∑ G ∈ gaps, μ.real { ω | T ω ∈ G } ≤ 1 := by
    have hT_disj : (gaps : Set (Finset (Fin K))).PairwiseDisjoint (fun G => { ω | T ω ∈ G }) := by
      intro G₁ hG₁ G₂ hG₂ hne
      change Disjoint { ω | T ω ∈ G₁ } { ω | T ω ∈ G₂ }
      rw [Set.disjoint_left]; intro ω h1 h2
      exact Finset.disjoint_left.mp (hg_disj hG₁ hG₂ hne) h1 h2
    have hT_meas : ∀ G ∈ gaps, MeasurableSet { ω | T ω ∈ G } := fun G _ =>
      hT (Finset.measurableSet G)
    have heq : ∑ G ∈ gaps, μ.real { ω | T ω ∈ G } = μ.real (⋃ G ∈ gaps, { ω | T ω ∈ G }) := by
      rw [measureReal_def, measure_biUnion_finset hT_disj hT_meas,
        ENNReal.toReal_sum (fun G _ => measure_ne_top μ _)]
      rfl
    rw [heq]
    have hle1 : μ (⋃ G ∈ gaps, { ω | T ω ∈ G }) ≤ 1 := by
      rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hterm2 : ∑ G ∈ gaps, μ.real (E G ∩ { ω | T ω ∈ G }) ≤ C * b ^ ((1 / 2 : ℝ) - 1 / q) := by
    have hstep : ∀ G ∈ gaps,
        μ.real (E G ∩ { ω | T ω ∈ G }) ≤
          C * b ^ ((1 / 2 : ℝ) - 1 / q) *
            (Real.sqrt (μ.real (E G)) * Real.sqrt (μ.real { ω | T ω ∈ G })) := by
      intro G hG
      have hd := hdecouple G
      have hG_le_b : μ.real { ω | T ω ∈ G } ≤ b := by
        rw [← hw_sum_eq G]; exact hg_wt G hG
      have hsplit_pow : (μ.real { ω | T ω ∈ G }) ^ (1 - 1 / q : ℝ) =
          (μ.real { ω | T ω ∈ G }) ^ (1 / 2 : ℝ) *
            (μ.real { ω | T ω ∈ G }) ^ ((1 / 2 : ℝ) - 1 / q) := by
        by_cases h0 : μ.real { ω | T ω ∈ G } = 0
        · rw [h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))]
          congr 1; ring
      have hpow_le : (μ.real { ω | T ω ∈ G }) ^ ((1 / 2 : ℝ) - 1 / q) ≤ b ^ ((1 / 2 : ℝ) - 1 / q) :=
        Real.rpow_le_rpow measureReal_nonneg hG_le_b hα_pos.le
      have hhd : μ.real (E G ∩ { ω | T ω ∈ G }) ≤
          C * (μ.real (E G)) ^ (1 / 2 : ℝ) *
            ((μ.real { ω | T ω ∈ G }) ^ (1 / 2 : ℝ) * (μ.real { ω | T ω ∈ G }) ^ ((1 / 2 : ℝ) - 1 / q)) := by
        rw [← hsplit_pow]; exact hd
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      calc μ.real (E G ∩ { ω | T ω ∈ G })
          ≤ C * (μ.real (E G)) ^ (1 / 2 : ℝ) *
              ((μ.real { ω | T ω ∈ G }) ^ (1 / 2 : ℝ) * (μ.real { ω | T ω ∈ G }) ^ ((1 / 2 : ℝ) - 1 / q)) := hhd
        _ ≤ C * (μ.real (E G)) ^ (1 / 2 : ℝ) *
              ((μ.real { ω | T ω ∈ G }) ^ (1 / 2 : ℝ) * b ^ ((1 / 2 : ℝ) - 1 / q)) := by
            gcongr
        _ = C * b ^ ((1 / 2 : ℝ) - 1 / q) *
              ((μ.real (E G)) ^ (1 / 2 : ℝ) * (μ.real { ω | T ω ∈ G }) ^ (1 / 2 : ℝ)) := by ring
    -- Apply Cauchy–Schwarz: ∑ √(a_G) √(b_G) ≤ √(∑ a_G) √(∑ b_G) ≤ 1!
    have hcs : ∑ G ∈ gaps, Real.sqrt (μ.real (E G)) * Real.sqrt (μ.real { ω | T ω ∈ G }) ≤ 1 := by
      have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq gaps
        (fun G => Real.sqrt (μ.real (E G))) (fun G => Real.sqrt (μ.real { ω | T ω ∈ G }))
      have hsq1 : ∑ G ∈ gaps, (Real.sqrt (μ.real (E G))) ^ 2 = ∑ G ∈ gaps, μ.real (E G) :=
        Finset.sum_congr rfl fun G _ => Real.sq_sqrt measureReal_nonneg
      have hsq2 : ∑ G ∈ gaps, (Real.sqrt (μ.real { ω | T ω ∈ G })) ^ 2 =
          ∑ G ∈ gaps, μ.real { ω | T ω ∈ G } :=
        Finset.sum_congr rfl fun G _ => Real.sq_sqrt measureReal_nonneg
      rw [hsq1, hsq2] at hcs_sq
      have hprod_le1 : (∑ G ∈ gaps, μ.real (E G)) * (∑ G ∈ gaps, μ.real { ω | T ω ∈ G }) ≤ 1 := by
        calc (∑ G ∈ gaps, μ.real (E G)) * (∑ G ∈ gaps, μ.real { ω | T ω ∈ G })
            ≤ 1 * 1 := mul_le_mul hE_sum_le hG_sum_le
              (Finset.sum_nonneg fun _ _ => measureReal_nonneg) zero_le_one
          _ = 1 := one_mul 1
      have hsq_le1 : (∑ G ∈ gaps, Real.sqrt (μ.real (E G)) * Real.sqrt (μ.real { ω | T ω ∈ G })) ^ 2 ≤ 1 ^ 2 := by
        linarith
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        zero_le_one).mp hsq_le1
    calc ∑ G ∈ gaps, μ.real (E G ∩ { ω | T ω ∈ G })
        ≤ ∑ G ∈ gaps, C * b ^ ((1 / 2 : ℝ) - 1 / q) *
            (Real.sqrt (μ.real (E G)) * Real.sqrt (μ.real { ω | T ω ∈ G })) :=
          Finset.sum_le_sum hstep
      _ = C * b ^ ((1 / 2 : ℝ) - 1 / q) *
            ∑ G ∈ gaps, Real.sqrt (μ.real (E G)) * Real.sqrt (μ.real { ω | T ω ∈ G }) := by
          rw [← Finset.mul_sum]
      _ ≤ C * b ^ ((1 / 2 : ℝ) - 1 / q) * 1 :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = C * b ^ ((1 / 2 : ℝ) - 1 / q) := mul_one _
  -- Finally, b = h^(1/2) ≤ b^(1/2 - 1/q) = h^((1/2)*(1/2 - 1/q)) since b ≤ 1 and 1/2 - 1/q ≤ 1!
  have hb_rpow : b ^ ((1 / 2 : ℝ) - 1 / q) = h ^ ((1 / 2 : ℝ) * (1 / 2 - 1 / q)) := by
    dsimp only [b]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh0.le]
  have hb_le_pow : b ≤ b ^ ((1 / 2 : ℝ) - 1 / q) := by
    have hexp_le : (1 / 2 : ℝ) - 1 / q ≤ 1 := by
      have : 0 < 1 / q := by positivity
      linarith
    calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
      _ ≤ b ^ ((1 / 2 : ℝ) - 1 / q) := Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 hexp_le
  rw [← hb_rpow]
  linarith

end ThreeCommuting
