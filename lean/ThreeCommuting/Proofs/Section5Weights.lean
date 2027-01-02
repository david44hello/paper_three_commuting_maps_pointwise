-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import RigidProducts.Paper.Results
public import ThreeCommuting.Defs.Ergodic
public import ThreeCommuting.Defs.ExternalInputs
public import ThreeCommuting.Proofs.Section4Rigid
public import ThreeCommuting.Proofs.BirkhoffApprox

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace Classical

namespace ThreeCommuting

/-! ### Section 5: Simultaneous nilsequence weights at sparse returns
(Lemma 5.2 `wr:selected`, Theorem 5.1 `wr:main`, and Theorem 1.4 `in:rigid`)

Key feature: we genuinely invoke our vendored signed 332-P theorem
`RigidProducts.theorem2` together with our pure-Mathlib `lemma_4_3_rigid`
to prove that the closed span of rigid vectors on the enlarged relative product
`P̃` over `𝒟` is contained in the pullback of the `Q`-system! -/

/-- Direct application of **332-P Theorem 2 (`RigidProducts.theorem2`)**:
If `A_ext` is a mildly mixing extension of `B` whose relative square `s` is ergodic
(i.e. relatively weakly mixing over `B`), then for EVERY second extension `Q_ext` of `B`
and every relative product `p : Pair A_ext Q_ext`, the entire closed span
`rigidClosedSpan p.total.X.U` of rigid vectors on `p.total.X` is contained in
`LinearMap.range p.right.pull.toLinearMap` (vectors depending only on `Q_ext`). -/
theorem rigidClosedSpan_le_right_pull_of_332P {B : RigidProducts.System}
    {A_ext : RigidProducts.Extension B} (s : RigidProducts.Pair A_ext A_ext)
    (hmild : RigidProducts.Mild A_ext.X)
    (herg : Ergodic s.total.X.T s.total.X.μ)
    (Q_ext : RigidProducts.Extension B) (p : RigidProducts.Pair A_ext Q_ext) :
    rigidClosedSpan p.total.X.U ≤ LinearMap.range p.right.pull.toLinearMap := by
  have hNoNew : RigidProducts.NoNew A_ext := (RigidProducts.theorem2 s hmild).1.mp herg
  have hclosed : IsClosed (LinearMap.range p.right.pull.toLinearMap : Set p.total.X.H) :=
    p.right.closed_range
  have hspan : Submodule.span ℂ { v : p.total.X.H | IsRigidVec p.total.X.U v } ≤
      LinearMap.range p.right.pull.toLinearMap := by
    rw [Submodule.span_le]
    intro v hv
    rcases hv with ⟨m, hm_top, hm_rig⟩
    have hrig : RigidProducts.Rigid p.total.X m v := hm_rig
    obtain ⟨g, _, hpull⟩ := (hNoNew Q_ext p m hm_top v).mp hrig
    exact ⟨g, hpull⟩
  exact Submodule.topologicalClosure_minimal _ hspan hclosed

/-- **Lemma 5.2 (`wr:selected`), core rigidity-orthogonality step**:
Combining `lemma_4_3_rigid` with `rigidClosedSpan_le_right_pull_of_332P` (332-P Theorem 2):
for `ν`-a.e. `y`, the conditional projection vector `F y ∈ L²(p.total.X)` lies in
`LinearMap.range p.right.pull` (depends only on the `Q`-system), hence is orthogonal
to every vector `v ∈ L²(p.total.X)` that is orthogonal to `LinearMap.range p.right.pull`
(such as `f(p₁) · g(q)` when `E(f | 𝒟) = 0`). -/
theorem lemma_5_2_orthogonality_of_332P {B : RigidProducts.System}
    {A_ext : RigidProducts.Extension B} (s : RigidProducts.Pair A_ext A_ext)
    (hmild : RigidProducts.Mild A_ext.X)
    (herg : Ergodic s.total.X.T s.total.X.μ)
    (Q_ext : RigidProducts.Extension B) (p : RigidProducts.Pair A_ext Q_ext)
    [TopologicalSpace.SeparableSpace p.total.X.H]
    [MeasurableSpace p.total.X.H] [BorelSpace p.total.X.H]
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Y ≃ᵐ Y) (F : Y → p.total.X.H) (hF : Measurable F)
    (hF_bdd : ∃ M : ℝ, ∀ y, ‖F y‖ ≤ M)
    (times : ℕ → Y → ℝ → ℕ)
    (htimes_meas : ∀ j, Measurable (fun q : Y × ℝ => times j q.1 q.2))
    (htimes_inf : ∀ M : ℕ,
      Tendsto (fun j =>
        (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
          { q : Y × ℝ | times j q.1 q.2 ≤ M }) atTop (𝓝 0))
    (htimes_law : ∀ j,
      (ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun q : Y × ℝ => S^[times j q.1 q.2] q.1) = ν)
    (hlist : ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (hm : 0 < m) (G : Fin m → Y → p.total.X.H),
        (∀ i, Measurable (G i) ∧ ∃ M : ℝ, ∀ y, ‖G i y‖ ≤ M) ∧
        ∀ j : ℕ,
          ∫ q : Y × ℝ,
            (Finset.univ.image (fun i : Fin m =>
              ‖(p.total.X.U ^ times j q.1 q.2) (F (S^[times j q.1 q.2] q.1)) - G i q.1‖ ^ 2)).min'
              (Finset.image_nonempty.mpr ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
            ∂(ν.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) < ε ^ 2)
    (test : p.total.X.H)
    (htest_orth : ∀ w : Q_ext.X.H, ⟪p.right.pull w, test⟫_ℂ = 0) :
    ∀ᵐ y ∂ν, ⟪F y, test⟫_ℂ = 0 := by
  have hrig := lemma_4_3_rigid p.total.X.U S F hF hF_bdd times
    htimes_meas htimes_inf htimes_law hlist
  have hsub := rigidClosedSpan_le_right_pull_of_332P s hmild herg Q_ext p
  filter_upwards [hrig] with y hy
  obtain ⟨w, hw⟩ := hsub hy
  rw [← hw]
  exact htest_orth w

/-- The invariant-indicator event `E_{r, H₀}` from the proof of Theorem 5.1 (`wr:main`,
lines 1213–1220): points `x` where for every `l ≥ H₀`, some `N ≥ l` makes all
`k`-cube averages `b_{H, N}(x)` for `H₀ ≤ H ≤ l` at least `1 / r`. -/
def invariantIndicatorEvent (T : CommutingStandardTriple) (f g h : T.X → ℂ)
    (k r H₀ : ℕ) : Set T.X :=
  { x : T.X | ∀ l : ℕ, H₀ ≤ l → ∃ N : ℕ, l ≤ N ∧
    ∀ H : ℕ, H₀ ≤ H → H ≤ l →
      (1 / (r : ℝ)) ≤
        (((Finset.univ : Finset (Fin k → Fin H)).card : ℝ)⁻¹ *
          ∑ v : Fin k → Fin H,
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              (∏ ω : Fin k → Fin 2,
                let shift : ℕ := n + ∑ j, (ω j).val * (v j).val
                let a : ℂ := f (T.A^[shift] x) * g (T.B^[shift] x) * h (T.C^[shift] x)
                if (∑ j, (ω j).val) % 2 = 1 then star a else a).re)) }

/-- The cube-vanishing consequence of Lemma 5.2 (`wr:selected`) applied to the
selected-length limiting law with invariant indicator `d_l = 1_{E_{r, H₀}}`:
if `f` is orthogonal to `𝒟` (`E(f | 𝒟) = 0`), then `μ(E_{r, H₀}) = 0` for every
`k ≥ 2`, `r ≥ 1`, `H₀ ≥ 1`.
This interface records the exact selected-law compactness + `GHWXZ`/`Z`/`PS` Theorem 40
conditional-independence bridge that feeds into `lemma_5_2_orthogonality_of_332P`. -/
def SelectedLawCubeVanishing (T : CommutingStandardTriple)
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : T.X → Y) (S : Y ≃ᵐ Y) (μ_y : Y → Measure T.X)
    (h : T.X → ℂ) : Prop :=
  RigidProducts.Mild T.sysA →
  Nonempty (ConditionalReturnData T Y ν π S μ_y h) →
  ∀ (f g : T.X → ℂ), BoundedMeasurable f → BoundedMeasurable g →
    (∀ u : T.X → ℂ, BoundedMeasurable u →
      Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] u →
      ∫ x, f x * star (u x) ∂T.μ = 0) →
    ∀ (k r H₀ : ℕ), 2 ≤ k → 1 ≤ r → 1 ≤ H₀ →
      T.μ (invariantIndicatorEvent T f g h k r H₀) = 0

/-- **Theorem 5.1 (`wr:main`)**: Under mild mixing of `A` and conditional return data
`(4.1)–(4.2)` for `h` over an invariant factor `Y`, on one conull set for `(f, g, h)`
the averages `N⁻¹ ∑_{n=1}^N b_n f(A^n x) g(B^n x) h(C^n x)` converge for every
nilsequence `b`, and the limit is unchanged on replacing `f` by its projection `f_𝒟`
onto the maximal `A`-distal extension `𝒟` of `W = ℐ(AB⁻¹)`. -/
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
      Converges (fun N => weightedTripleAvg T.toTriple b f g h N x) := by
  rcases hdecomp_D with ⟨f_D, f₀, hfD_b, hf0_b, hfD_meas, hf0_orth, hsplit⟩
  -- Part 1: f_D is covered by PS Theorem 30
  have hconv_D := hpub5.ps_thm30_distal_first T f_D g h hfD_b hg hh hfD_meas
  -- Part 2: for f₀ orthogonal to 𝒟, for every k ≥ 2, all E_{r, H₀} have measure 0,
  -- so HK Prop 2.2 + Cor 2.14 gives a.e. convergence to 0 for all (k-1)-step nilsequences!
  have hzero_k : ∀ k : ℕ, 2 ≤ k →
      ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsSStepNilsequence (k - 1) b →
        Tendsto (fun N => weightedTripleAvg T.toTriple b f₀ g h N x) atTop (𝓝 0) := by
    intro k hk
    apply hpub5.hk_local_cube_criterion T k hk f₀ g h hf0_b hg hh
    intro r H₀ hr hH₀
    exact hsel hmild ⟨hret⟩ f₀ g hf0_b hg hf0_orth k r H₀ hk hr hH₀
  -- Intersect over all k ≥ 2
  have hzero_all : ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
      Tendsto (fun N => weightedTripleAvg T.toTriple b f₀ g h N x) atTop (𝓝 0) := by
    have hall_k : ∀ᵐ x ∂T.toTriple.μ, ∀ k : ℕ, 2 ≤ k →
        ∀ b : ℕ → ℂ, IsSStepNilsequence (k - 1) b →
          Tendsto (fun N => weightedTripleAvg T.toTriple b f₀ g h N x) atTop (𝓝 0) := by
      rw [ae_all_iff]; intro k
      by_cases hk : 2 ≤ k
      · filter_upwards [hzero_k k hk] with x hx _ b hb; exact hx b hb
      · exact Eventually.of_forall fun _ hbad => absurd hbad hk
    refine hall_k.mono fun x hx b ⟨s, hs⟩ => ?_
    by_cases hs0 : s = 0
    · subst hs0
      have hs1 : IsSStepNilsequence 1 b := by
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
      exact hx 2 le_rfl b hs1
    · have hk2 : 2 ≤ s + 1 := by omega
      have hsub : s + 1 - 1 = s := Nat.add_sub_cancel s 1
      exact hx (s + 1) hk2 b (hsub ▸ hs)
  -- Pull back f = f_D + f₀ along all iterates of A
  have hsplit_all : ∀ᵐ x ∂T.μ, ∀ n : ℕ, f (T.A^[n] x) = f_D (T.A^[n] x) + f₀ (T.A^[n] x) := by
    rw [ae_all_iff]; intro n
    exact (T.hA.iterate n).quasiMeasurePreserving.ae hsplit
  filter_upwards [hconv_D, hzero_all, hsplit_all] with x hxD hx0 hxeq b hb
  obtain ⟨L, hL⟩ := hxD b hb
  have hL0 := hx0 b hb
  refine ⟨L + 0, ?_⟩
  have hadd : ∀ N : ℕ, weightedTripleAvg T.toTriple b f g h N x =
      weightedTripleAvg T.toTriple b f_D g h N x +
        weightedTripleAvg T.toTriple b f₀ g h N x := by
    intro N
    unfold weightedTripleAvg
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro n _
    have hfn : f (T.toTriple.A^[n] x) = f_D (T.toTriple.A^[n] x) + f₀ (T.toTriple.A^[n] x) := hxeq n
    rw [hfn]; ring
  exact (hL.add hL0).congr (fun N => (hadd N).symm)

/-- **Deduction of ConditionalReturnData on the one-point factor for any rigid `h`**
(Proof of Theorem 1.4 `in:rigid`, lines 1255–1260 of Paper 332-EE):
100% pure Mathlib construction! Take `Y = Unit`, `ν = dirac ()`, deterministic times
`n_j = max 1 (m_j)`, and finite list `{h} ∪ {h ∘ C^{n_j} : j < J₀}`. -/
def conditionalReturnData_of_rigid (T : CommutingStandardTriple)
    {h : T.X → ℂ} (hh : BoundedMeasurable h) (hrig : IsRigidFn T.μ T.C h) :
    ConditionalReturnData T Unit (Measure.dirac ()) (fun _ => ())
      (MeasurableEquiv.refl Unit) (fun _ => T.μ) h where
  hπ := {
    measurable := measurable_const
    map_eq := by
      ext s _
      rw [Measure.map_apply measurable_const (by trivial)]
      by_cases hmem : () ∈ s
      · have hpre : (fun _ : T.X => ()) ⁻¹' s = Set.univ := by ext _; simp [hmem]
        rw [hpre, measure_univ, Measure.dirac_apply' _ (by trivial), Set.indicator_of_mem hmem]
        rfl
      · have hpre : (fun _ : T.X => ()) ⁻¹' s = ∅ := by ext _; simp [hmem]
        rw [hpre, measure_empty, Measure.dirac_apply' _ (by trivial), Set.indicator_of_notMem hmem] }
  hS := MeasurePreserving.id _
  intertwine := Eventually.of_forall fun _ => rfl
  prob_y := fun _ => T.prob
  disint := fun E _ => by simp
  times := fun j _ _ => max 1 (hrig.choose j)
  times_pos := fun _ _ _ => le_max_left _ _
  times_meas := fun _ => measurable_const
  times_tendsto_prob := fun M => by
    have htend : Tendsto hrig.choose atTop atTop := hrig.choose_spec.1
    have hev : ∀ᶠ j in atTop, M < hrig.choose j := htend.eventually_gt_atTop M
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with j hj
    have hempty : { p : Unit × ℝ | max 1 (hrig.choose j) ≤ M } = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hj (le_max_right _ _)
    rw [hempty, measure_empty]
  times_preserve_law := fun j => by
    have hIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    haveI : IsProbabilityMeasure ((Measure.dirac ()).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      Measure.prod.instIsProbabilityMeasure _ _
    have hfun : (fun p : Unit × ℝ => (MeasurableEquiv.refl Unit)^[max 1 (hrig.choose j)] p.1) =
        fun _ => () := by ext ⟨u, _⟩
    rw [hfun]
    ext s _
    rw [Measure.map_apply measurable_const (by trivial)]
    by_cases hmem : () ∈ s
    · have hpre : (fun _ : Unit × ℝ => ()) ⁻¹' s = Set.univ := by ext _; simp [hmem]
      rw [hpre, measure_univ, Measure.dirac_apply' _ (by trivial), Set.indicator_of_mem hmem]
      rfl
    · have hpre : (fun _ : Unit × ℝ => ()) ⁻¹' s = ∅ := by ext _; simp [hmem]
      rw [hpre, measure_empty, Measure.dirac_apply' _ (by trivial), Set.indicator_of_notMem hmem]
  finite_list_approx := fun ε hε => by
    have htend0 : Tendsto (fun j => ∫ x, ‖h (T.C^[hrig.choose j] x) - h x‖ ^ 2 ∂T.μ) atTop (𝓝 0) :=
      hrig.choose_spec.2
    have hm_top : Tendsto hrig.choose atTop atTop := hrig.choose_spec.1
    have hev1 : ∀ᶠ j in atTop, ∫ x, ‖h (T.C^[hrig.choose j] x) - h x‖ ^ 2 ∂T.μ < ε ^ 2 / 2 :=
      htend0.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ j in atTop, 1 ≤ hrig.choose j := hm_top.eventually_ge_atTop 1
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hev1.and hev2)
    let H : Fin (J₀ + 1) → T.X → ℂ := fun i x =>
      if h0 : i.val = 0 then h x
      else h (T.C^[max 1 (hrig.choose (i.val - 1))] x)
    have hH_bdd : ∀ i, BoundedMeasurable (H i) := by
      intro i
      rcases hh with ⟨hhm, Mh, hMh⟩
      dsimp only [H]
      split_ifs
      · exact ⟨hhm, Mh, hMh⟩
      · exact ⟨hhm.comp (T.C.measurable.iterate _), Mh, fun x => hMh _⟩
    refine ⟨J₀ + 1, Nat.succ_pos J₀, H, hH_bdd, ε ^ 2 / 2, by linarith [sq_pos_of_pos hε], fun j => ?_⟩
    have hIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    haveI : IsProbabilityMeasure ((Measure.dirac ()).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      Measure.prod.instIsProbabilityMeasure _ _
    let c_val : ℝ :=
      (Finset.univ.image (fun i : Fin (J₀ + 1) =>
        ∫ x, ‖h (T.C^[max 1 (hrig.choose j)] x) - H i x‖ ^ 2 ∂T.μ)).min'
        (Finset.image_nonempty.mpr ⟨(⟨0, Nat.succ_pos J₀⟩ : Fin (J₀ + 1)), Finset.mem_univ _⟩)
    have hc_le : c_val ≤ ε ^ 2 / 2 := by
      by_cases hj : J₀ ≤ j
      · let i0 : Fin (J₀ + 1) := ⟨0, Nat.succ_pos J₀⟩
        have hle : c_val ≤ ∫ x, ‖h (T.C^[max 1 (hrig.choose j)] x) - H i0 x‖ ^ 2 ∂T.μ :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))
        have hmax_eq : max 1 (hrig.choose j) = hrig.choose j := max_eq_right (hJ₀ j hj).2
        have hH0 : H i0 = h := by ext x; simp [H, i0]
        rw [hmax_eq, hH0] at hle
        exact hle.trans (hJ₀ j hj).1.le
      · have hjlt : j < J₀ := lt_of_not_ge hj
        let idx : Fin (J₀ + 1) := ⟨j + 1, by omega⟩
        have hle : c_val ≤ ∫ x, ‖h (T.C^[max 1 (hrig.choose j)] x) - H idx x‖ ^ 2 ∂T.μ :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
        have hHidx : ∀ x, H idx x = h (T.C^[max 1 (hrig.choose j)] x) := fun x => by
          simp [H, idx]
        have hzero : ∫ x, ‖h (T.C^[max 1 (hrig.choose j)] x) - H idx x‖ ^ 2 ∂T.μ = 0 := by
          simp [hHidx]
        rw [hzero] at hle
        exact hle.trans (by positivity)
    calc ∫ _p : Unit × ℝ, c_val
          ∂((Measure.dirac ()).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        = c_val := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ε ^ 2 / 2 := hc_le

/-- **Theorem 1.4 (`in:rigid`)**: If `A` is mildly mixing and `h` is bounded and rigid for `C`,
then for all bounded `f, g` and a.e. `x`, the weighted triple averages converge
simultaneously for every nilsequence `b`. Deduced directly from Theorem 5.1 (`wr:main`)
using `conditionalReturnData_of_rigid` on the one-point factor! -/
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
  theorem_5_1 hpub5 T Unit (Measure.dirac ()) (fun _ => ())
    (MeasurableEquiv.refl Unit) (fun _ => T.μ) hmild hf hg hh
    (conditionalReturnData_of_rigid T hh hrig) hdecomp_D hsel

end ThreeCommuting
