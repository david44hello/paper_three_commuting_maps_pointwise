-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ThreeCommuting.Defs.Ergodic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Finset

namespace ThreeCommuting

/-! ### Published external theorems used as typed hypotheses (ZERO `axiom`s)

Every field in the structures below is a published or publicly posted theorem of
other authors cited in Paper 332-EE (Sections 1, 3, 4, 5, 6, 8), with exact
citation and source location. No step argued by Paper 332-EE itself appears here. -/

/-- Guo–Xiao–Zhang (2026), Theorem 1.1 / van Doorn–Durcik–Roos–Slavíková–Thiele (2026):
pointwise a.e. convergence of bilinear ergodic averages for two commuting
measure-preserving transformations on an arbitrary probability space. -/
structure GXZBilinearInput : Prop where
  converges_ae :
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (A B : X ≃ᵐ X), MeasurePreserving A μ μ → MeasurePreserving B μ μ →
      (∀ x, A (B x) = B (A x)) →
      ∀ (f g : X → ℂ), BoundedMeasurable f → BoundedMeasurable g →
        ∀ᵐ x ∂μ, Converges (fun N =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (A^[n] x) * g (B^[n] x))

/-- Published inputs from Paik–Shmalo (2026) (`PS`), Host–Kra (2005, 2009) (`HK05`, `HK`),
and Chu–Frantzikinakis–Host (2011) (`CFH`) used in Section 3 (Lemma 3.2 and Theorem 3.1).
Each field corresponds to one explicit cited proposition/theorem in Section 3. -/
structure Section3PublishedInputs : Prop where
  /-- `PS` Theorem 30 at length 3 (with `GXZ` 1.1): if `h` is measurable with respect to
  the box factor `𝒵_{A T⁻¹, B T⁻¹, T^{[r]}}`, then the weighted averages
  `N⁻¹ ∑ w_n f(A^n x) g(B^n x) h(T^n x)` converge a.e. simultaneously for all nilsequences. -/
  ps_thm30_box :
    ∀ (T : CommutingStandardTriple) (r : ℕ), 1 ≤ r →
      ∀ (f g h : T.X → ℂ), BoundedMeasurable f → BoundedMeasurable g →
        BoundedMeasurable h →
        Measurable[boxFactor T.μ (boxDirections T.A T.B T.C r)] h →
        ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
          Converges (fun N => weightedTripleAvg T.toTriple w f g h N x)
  /-- `PS` §10.1, §10.5, §10.6, (19) + `HK` Prop. 2.2 & Cor. 2.14:
  if `h` is `D`-invariant and orthogonal to `𝒵_{A T⁻¹, B T⁻¹, T^{[s+1]}}` (`T = AB`),
  and if unweighted triple averages of `(f, g, H_u)` converge a.e. for every `u ∈ ℤ^{s+1}`
  (where `H_u = ∏_{ε ∈ {0,1}^{s+1}} 𝒞^{|ε|}(h ∘ T^{ε·u})` is still `D`-invariant),
  then the `s`-step nilsequence weighted averages converge to `0` a.e. simultaneously
  for all `s`-step nilsequences `w`. -/
  ps_hk_zero_seminorm_criterion :
    ∀ (T : CommutingStandardTriple) (s : ℕ), 1 ≤ s →
      ∀ (f g h₀ : T.X → ℂ), BoundedMeasurable f → BoundedMeasurable g →
        BoundedMeasurable h₀ →
        boxSeminormPow T.μ (boxDirections T.A T.B T.C (s + 1)) h₀ = 0 →
        (∀ (u : Fin (s + 1) → ℤ),
          ∀ᵐ x ∂T.μ, Converges (fun N =>
            (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              ∏ ε : Fin (s + 1) → Fin 2,
                let shift : ℤ := ∑ j, (ε j : ℤ) * u j
                let term : ℂ :=
                  f ((T.A.toEquiv ^ ((n : ℤ) + shift)) x) *
                  g ((T.B.toEquiv ^ ((n : ℤ) + shift)) x) *
                  h₀ ((T.C.toEquiv ^ ((n : ℤ) + shift)) x)
                if (∑ j, (ε j).val) % 2 = 1 then star term else term)) →
        ∀ᵐ x ∂T.μ, ∀ w : ℕ → ℂ, IsSStepNilsequence s w →
          Tendsto (fun N => weightedTripleAvg T.toTriple w f g h₀ N x) atTop (𝓝 0)
  /-- `PS` §10.6: projecting a `D`-invariant (or `ℱ`-measurable) bounded function `h`
  inside `ℐ(D)` (or an invariant factor `ℱ`) onto `𝒵_{A C⁻¹, B C⁻¹, C^{[r]}}` splits
  `h = h_proj + h₀` where `h_proj` is measurable for the box factor on `X` and `h₀`
  remains `D`-invariant (or `ℱ`-measurable) with zero box seminorm. -/
  ps_box_decomp :
    ∀ (T : CommutingStandardTriple) (F : MeasurableSpace T.X),
      F ≤ T.meas →
      (let eA := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.A
       let eB := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.B
       let eC := @MeasurableEquiv.toEquiv T.X T.X T.meas T.meas T.C
       ∀ s, MeasurableSet[F] s →
        MeasurableSet[F] (eA ⁻¹' s) ∧ MeasurableSet[F] (eA.symm ⁻¹' s) ∧
        MeasurableSet[F] (eB ⁻¹' s) ∧ MeasurableSet[F] (eB.symm ⁻¹' s) ∧
        MeasurableSet[F] (eC ⁻¹' s) ∧ MeasurableSet[F] (eC.symm ⁻¹' s)) →
      ∀ (r : ℕ), 1 ≤ r →
      ∀ (h : T.X → ℂ), @BoundedMeasurable T.X T.meas h → Measurable[F] h →
        ∃ (h_proj h₀ : T.X → ℂ),
          @BoundedMeasurable T.X T.meas h_proj ∧ @BoundedMeasurable T.X T.meas h₀ ∧
          Measurable[@boxFactor T.X T.meas T.μ (@boxDirections T.X T.meas T.A T.B T.C r)] h_proj ∧
          Measurable[F] h₀ ∧
          @boxSeminormPow T.X T.meas T.μ (@boxDirections T.X T.meas T.A T.B T.C r) h₀ = 0 ∧
          (∀ᵐ x ∂T.μ, h x = h_proj x + h₀ x)
  /-- `PS` (17)–(18), (43)–(44) + `CFH` Prop. 3.1: coupling the ratio box squares for
  dual functions `d_i` of `𝒞_i` and joint eigenfunctions `g_i` of `(D, E_i)` reduces
  simultaneous nilsequence convergence for `h_i ∈ 𝒴_i ∨ 𝒞_i` to Lemma 3.2 (`sb:weighted`)
  on a single `D`-eigenfunction at third map `A ∘ B` on the coupled standard probability space. -/
  ps_cfh_coupled_squares :
    (∀ (T' : CommutingStandardTriple) (f' g' h' : T'.X → ℂ) (a : ℂ),
      BoundedMeasurable f' → BoundedMeasurable g' → BoundedMeasurable h' →
      ‖a‖ = 1 → (∀ x, h' (T'.mapD x) = a * h' x) →
      ∀ᵐ x ∂T'.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N =>
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            w n * f' (T'.A^[n] x) * g' (T'.B^[n] x) * h' (T'.mapT^[n] x))) →
    ∀ {q : ℕ} (M : CommutingMultiSystem q) (f g : M.X → ℂ) (h : Fin q → M.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g →
      (∀ i, BoundedMeasurable (h i) ∧
        Measurable[jointPurePointFactor M.μ M.mapD (M.mapE i) ⊔
          directionalBoxFactor M.μ M.A M.B (M.S i)] (h i)) →
      ∀ᵐ x ∂M.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N => weightedMultiAvg M.A M.B M.S w f g h N x)
  /-- `PS` Theorem 48 (joining theorem for separate distal extensions):
  given simultaneous nilsequence convergence for every multi-system with restricted
  observables in `𝒴_i ∨ 𝒞_i`, the same holds with each `h_i` in the maximal
  `S_i`-distal extension `ℳ_i` of `𝒴_i ∨ 𝒞_i`. -/
  ps_thm48_distal_lift :
    (∀ {q : ℕ} (M : CommutingMultiSystem q) (f g : M.X → ℂ) (h : Fin q → M.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g →
      (∀ i, BoundedMeasurable (h i) ∧
        Measurable[jointPurePointFactor M.μ M.mapD (M.mapE i) ⊔
          directionalBoxFactor M.μ M.A M.B (M.S i)] (h i)) →
      ∀ᵐ x ∂M.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N => weightedMultiAvg M.A M.B M.S w f g h N x)) →
    ∀ {q : ℕ} (M : CommutingMultiSystem q) (f g : M.X → ℂ) (h : Fin q → M.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g →
      (∀ i, BoundedMeasurable (h i) ∧
        Measurable[maxDistalExt M.μ (M.S i)
          (jointPurePointFactor M.μ M.mapD (M.mapE i) ⊔
            directionalBoxFactor M.μ M.A M.B (M.S i))] (h i)) →
      ∀ᵐ x ∂M.μ, ∀ w : ℕ → ℂ, IsNilsequence w →
        Converges (fun N => weightedMultiAvg M.A M.B M.S w f g h N x)

/-- Published inputs from Host–Kra (2005, 2009), Chu–Frantzikinakis–Host (2011),
Paik–Shmalo (2026) (`PS` Theorem 30, §10, Theorem 40), `GHWXZ` §2, and Ziegler (`Z` A.1)
used in Section 5 (Theorem 5.1 `wr:main` and Lemma 5.2 `wr:selected`). -/
structure Section5PublishedInputs : Prop where
  /-- `PS` Theorem 30 at length 3 applied to `f` projected onto the maximal `A`-distal
  extension `𝒟` of `W = ℐ(AB⁻¹)` (Section 5, lines 1200–1204). -/
  ps_thm30_distal_first :
    ∀ (T : CommutingStandardTriple) (f g h : T.X → ℂ),
      BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
      Measurable[maxDistalExt T.μ T.A (invariantSigma T.mapD)] f →
      ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsNilsequence b →
        Converges (fun N => weightedTripleAvg T.toTriple b f g h N x)
  /-- `HK` Proposition 2.2 & Corollary 2.14 (local `k`-cube uniformity criterion for
  simultaneous `(k-1)`-step nilsequence weights, Section 5, lines 1236–1251):
  if for every `r, H₀ ≥ 1` the invariant-indicator event `E_{r, H₀}` of positive
  limsup cube averages has measure zero, then for a.e. `x`, the averages against
  every `(k-1)`-step nilsequence converge to `0`. -/
  hk_local_cube_criterion :
    ∀ (T : CommutingStandardTriple) (k : ℕ), 2 ≤ k →
      ∀ (f g h : T.X → ℂ), BoundedMeasurable f → BoundedMeasurable g → BoundedMeasurable h →
      (∀ (r H₀ : ℕ), 1 ≤ r → 1 ≤ H₀ →
        T.μ { x : T.X | ∀ l : ℕ, H₀ ≤ l → ∃ N : ℕ, l ≤ N ∧
          ∀ H : ℕ, H₀ ≤ H → H ≤ l →
            (1 / (r : ℝ)) ≤
              (((Finset.univ : Finset (Fin k → Fin H)).card : ℝ)⁻¹ *
                ∑ v : Fin k → Fin H,
                  ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                    (∏ ω : Fin k → Fin 2,
                      let shift : ℕ := n + ∑ j, (ω j).val * (v j).val
                      let a : ℂ := f (T.A^[shift] x) * g (T.B^[shift] x) * h (T.C^[shift] x)
                      if (∑ j, (ω j).val) % 2 = 1 then star a else a).re)) } = 0) →
      ∀ᵐ x ∂T.μ, ∀ b : ℕ → ℂ, IsSStepNilsequence (k - 1) b →
        Tendsto (fun N => weightedTripleAvg T.toTriple b f g h N x) atTop (𝓝 0)

end ThreeCommuting
