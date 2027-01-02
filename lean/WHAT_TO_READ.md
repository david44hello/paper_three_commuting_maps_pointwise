# Reading guide for the Lean 4 formalization

Copyright (C) Dave Goel 2026–now. See LICENSE.

Theorem, lemma, and section numbers follow **version 1** of *The Linear Furstenberg–Bergelson–Leibman (2002) Conjecture Holds for Three Commuting Maps with One Structured Function* (Dave Goel, Zenodo `10.5281/zenodo.25867325`, `https://mathpreprints.org/DJPDB.MGTRV`).

This is a **partial formalization** covering the ergodic-theory part of the paper (Sections 1 and 3–6), the closing Section 30 assembly and double-exponential schedule for Theorem 1.2, and key analytic components of Part II (Lemma 8.2, Corollary 8.3’s optimization, and Lemma 9.1’s difference-hitting gap-splitting argument), together with a complete vendored copy of the cited companion formalization `RigidProducts` (Goel 2026, Zenodo `10.5281/zenodo.25774309`). All compiled declarations depend strictly on Lean’s three standard axioms, with zero open proof placeholders and zero custom axioms.

## 1. Honest scope summary

### Proved unconditionally (from Lean’s three standard axioms alone)
- **Companion paper inputs (`RigidProducts/`):** All 19 results of Goel (2026, Zenodo `25774309`), including Theorem 2 (`RigidProducts.theorem2`) and Lemma 4 (`RigidProducts.ProjectionFrame.returning_projection`), are vendored and compiled directly rather than assumed.
- **Lemma 4.3 (`rf:rigid`, `ThreeCommuting/Proofs/Section4Rigid.lean`):** Full Hilbert-space tightness, Prokhorov compactness, and unitarity proof that almost every conditional projection `F_y` belongs to the closed span of rigid vectors of a unitary operator `U` on a separable complex Hilbert space `H`.
- **Kac first-return theorem on equivalence classes (`ThreeCommuting/Proofs/Section4Upgrade.lean`):** `firstReturnMap_measurePreserving` proves measure-preservation of the first positive return map `R(y) = S^[τ(y)] y` on a measurable equivalence relation with a.e. recurrence, plus `scalar_disk_finite_net` (`Section4Main.lean`), giving the full `ConditionalReturnData` construction for Corollary 4.4 (`rf:frequencies`).
- **Hilbert space van der Corput lemma (`ThreeCommuting/Proofs/Section4Main.lean`):** `hilbert_van_der_corput`.
- **Commuting unitary matrix lift & companion-paper bridges (`Section4Main.lean`, `Section5Weights.lean`):** `unitaryMatrixLift_comm`, `theorem_4_1_returning_projection_of_332P`, `rigidClosedSpan_le_right_pull_of_332P`, `lemma_5_2_orthogonality_of_332P`, and the one-point-factor `conditionalReturnData_of_rigid` for Theorem 1.4.
- **Maximal ergodic Borel–Cantelli `L¹` approximation & nilsequence exponential twist (`ThreeCommuting/Proofs/BirkhoffApprox.lean`):** `ae_eventually_cesaro_le_half_pow`, `ae_simultaneous_converges_of_L1_approx_third`, `IsNilsequence.mul_unit_pow` (verified directly on the compact nilmanifold `(Circle × d.G) ⧸ (⊥ × d.Γ)`).
- **Lemma 8.2 (`sc:cutoff`, `Section8Sparse.lean`, `Section8Integral.lean`):** Exact moment cancellation `D(u_+ - u_-) = -1/2` and `(D² + v)(u_+ + u_-) = -1/3 - v`, exact vanishing of the third primitive `cutoffF0 r` outside `[-1/r, 1/r]`, pointwise bound `|cutoffF0 r t| ≤ 6/r`, `L¹` bound `∫_{-1/r}^{1/r} |cutoffF0 r t| ≤ 12/r²`, and weighted variation bound `r⁻³ ∫_{-1/r}^{1/r} (1 + (t/r)²) |cutoffF0 r t| ≤ 24/r⁹`.
- **Corollary 8.3 (`sc:sparse`, `Section8Sparse.lean`):** Quantitative optimization `d = ε^{10}` giving `O(ε k + ε⁻²⁰ √h)` and the `m`-disjoint-interval little-`o` variation step `section8_m_interval_variation_little_o`.
- **Lemma 9.1 (`sc:noisehit`, Difference Hitting Lemma, `Section9NoiseHit.lean`):** Complete greedy pivot partition (`exists_greedy_pivots`) and Cauchy–Schwarz gap-splitting proof (`lemma_9_1_difference_hitting_from_decoupling`) yielding the dimension-independent bound `(1 + C) h^κ` (`κ = (1/2)(1/2 - 1/q)`) from the hypercontractive decoupling inequality (9.1).
- **Section 30 double-exponential schedule (`Section30Schedule.lean`):** Complete summability and tail convergence `q_J → 0` for `ρ_j = exp(-exp((j+2)²))` and `α_j = exp(-exp((j+2)³))` beating `exp(C exp(d (j+2)²))` and polynomial factors.
- **Concrete non-vacuous witnesses (`ThreeCommuting/Paper/Examples.lean`):** Concrete witnesses for `disjointJumps`, `IsNilsequence` (constants and `n ↦ exp(2πi n α)` on `Circle`), and `CommutingStandardTriple` on `AddCircle 1` with Haar measure and a nonconstant function satisfying both identities of Theorem 1.1.

### Proved given explicitly typed hypotheses
- **Theorem 1.1 (`sc:ergodic`, `ThreeCommuting/Proofs/Theorem1_1.lean`):** Proved unconditionally from `FiniteJumpEstimate` (Theorem 1.2) on an arbitrary probability space (no standard Borel hypothesis, no external theorems). Also proves the twisted unit-eigenvalue version `ergodic_pointwise_twisted` used in Lemma 4.2.
- **Theorem 1.2 (`sc:finite`, `ThreeCommuting/Proofs/Section30Assemble.lean`):** Proved from `AssembleInputs` (which packages the four internal Part B milestones of Section 30: Lemma 15.1, Theorem 16.1, Corollary 12.2 + Theorem 30.1, Lemma 14.1) together with the stage approximation bound.
- **Lemma 3.2 (`sb:weighted`), Theorem 3.1 (`sb:main`), and Theorem 1.3 (`in:separate`) (`ThreeCommuting/Proofs/Section3Separate.lean`):** Proved from `FiniteJumpEstimate` (Theorem 1.2) and `Section3PublishedInputs` (published results of Paik–Shmalo 2026 Theorem 30, (17)–(19), §10.1/§10.5/§10.6, Theorem 48; Host–Kra 2009 Prop. 2.2, Cor. 2.14; Chu–Frantzikinakis–Host 2011 Prop. 3.1; Guo–Xiao–Zhang 2026 Theorem 1.1).
- **Theorem 4.1 (`rf:main`), Corollary 4.4 (`rf:frequencies`), Theorem 5.1 (`wr:main`), and Theorem 1.4 (`in:rigid`) (`Section4Main.lean`, `Section4Upgrade.lean`, `Section5Weights.lean`):** Proved from `Section5PublishedInputs` (Paik–Shmalo 2026 Theorem 30; Host–Kra 2009 Prop. 2.2, Cor. 2.14) and explicitly typed internal bridges (`SelectedLawCubeVanishing`, `hdecomp_D`, `hdecomp_K`), while genuinely invoking vendored `RigidProducts` (`theorem2`, `returning_projection`) and our pure-Mathlib `lemma_4_3_rigid`, `firstReturnMap_measurePreserving`, `scalar_disk_finite_net`, and `conditionalReturnData_of_rigid`.
- **Theorem 6.1 (`ir:main`, `ThreeCommuting/Proofs/Section6Iterate.lean`):** Full transfinite ordinal induction (`Ordinal.limitRecOn`) and box-factor upgrade to simultaneous nilsequence weights, given the base/successor/limit hypotheses and `Section3PublishedInputs`.

### Not yet formalized in Lean (open internal steps of this paper)
The following internal combinatorial, harmonic-analysis, and weak-compactness steps of the paper remain open (not formalized in this release, and entered as explicit hypotheses wherever upstream theorems depend on them):
1. **Part II core combinatorial engine (Sections 8.1 and 10–29):** Lemma 8.1 (`sc:shifted`, shifted Gaussian matrix heat flow), Theorem 10.1 (`aux:inverse-thm`, local inverse theorem with decreasing radii), Lemmas 11.1–15.1 (`sc:cyclic`, `sc:physical`, `sc:extract-lemma`, `sc:refine`, `sc:extension`, `sc:fixed`, `aux:slots-thm`), Corollary 12.2 (`sc:separate`), Theorem 16.1 (`aux:rows-thm`), Lemma 17.1 & Theorem 17.2 (`aux:character`, `aux:unmatched-thm`), Lemmas 18.1–25.2 & Theorem 26.1 (`sc:variable-thm`), Lemmas 27.1–28.1, Proposition 29.1 (`sc:late-thm`), and Theorem 30.1 (`sc:two-thm`), together with the 1D-to-box hypercontractive decoupling proof of inequality (9.1) inside Lemma 9.1.
2. **Selected-law weak-compactness bridge (Sections 4–5):** Constructing the compact metric coding subsequential limiting law `λ` of Lemma 4.2 (`rf:marginal`), connecting its conditional expectations `F_y` to `SelectedLawCubeVanishing` via `lemma_5_2_orthogonality_of_332P`, and the compact-extension / maximal-distal projection decompositions `hdecomp_K` and `hdecomp_D`.

## 2. File map

- `ThreeCommuting/Defs/Finite.lean`: `JumpChain`, `disjointJumps`, `triAvg`, `IntSquare`, `cappedJumpMean`, `supCappedJumpMean`, `FiniteJumpEstimate`, Gaussian kernel and atomic vertex definitions.
- `ThreeCommuting/Defs/Ergodic.lean`: `CommutingTriple`, `CommutingStandardTriple`, `CommutingMultiSystem`, `BasicNilsequence`, `IsSStepNilsequence`, `IsNilsequence`, `invariantSigma`, `jointPurePointFactor`, `boxSeminormPow`, `boxFactor`, `IsRelCompactExt`, `IsDistalTowerOver`, `maxDistalExt`, `IsRigidFn`, `ConditionalReturnData`.
- `ThreeCommuting/Defs/Assemble.lean`: `DyadicInterval`, `PassesLocalTest`, `maxJumpSum`, `AssembleInputs` (internal Part B milestones for Section 30).
- `ThreeCommuting/Defs/ExternalInputs.lean`: Typed structures for published results of other authors (`GXZBilinearInput`, `Section3PublishedInputs`, `Section5PublishedInputs`).
- `ThreeCommuting/Proofs/Theorem1_1.lean`: Deduction of Theorem 1.1 (`sc:ergodic`) and `ergodic_pointwise_twisted` from Theorem 1.2 (`sc:finite`).
- `ThreeCommuting/Proofs/BirkhoffApprox.lean`: Maximal ergodic Borel–Cantelli `L¹` approximation and closure of nilsequences under exponential twists.
- `ThreeCommuting/Proofs/Section3Separate.lean`: Lemma 3.2 (`sb:weighted`), Theorem 3.1 (`sb:main`), Theorem 1.3 (`in:separate`).
- `ThreeCommuting/Proofs/Section4Rigid.lean`: Unconditional proof of Lemma 4.3 (`rf:rigid`).
- `ThreeCommuting/Proofs/Section4Main.lean`: `hilbert_van_der_corput`, `lemma_4_2_joint_eigenfn_ae`, 332-P Lemma 4 bridge, `unitaryMatrixLift_comm`, `theorem_4_1`, `scalar_disk_finite_net`.
- `ThreeCommuting/Proofs/Section4Upgrade.lean`: Unconditional Kac first-return theorem (`firstReturnMap_measurePreserving`) and Corollary 4.4 (`rf:frequencies`).
- `ThreeCommuting/Proofs/Section5Weights.lean`: 332-P Theorem 2 bridge, `lemma_5_2_orthogonality_of_332P`, Theorem 5.1 (`wr:main`), `conditionalReturnData_of_rigid`, and Theorem 1.4 (`in:rigid`).
- `ThreeCommuting/Proofs/Section6Iterate.lean`: Transfinite ordinal induction and nilsequence-weight upgrade for Theorem 6.1 (`ir:main`).
- `ThreeCommuting/Proofs/Section8Sparse.lean` & `Section8Integral.lean`: Lemma 8.2 (`sc:cutoff`) moment cancellation, compact support, `L¹` and weighted variation bounds, and Corollary 8.3 (`sc:sparse`) parameter optimization.
- `ThreeCommuting/Proofs/Section9NoiseHit.lean`: Greedy pivot partition and Cauchy–Schwarz proof of Lemma 9.1 (`sc:noisehit`) from decoupling (9.1).
- `ThreeCommuting/Proofs/Section30Assemble.lean` & `Section30Schedule.lean`: Section 30 limiting argument for Theorem 1.2 and double-exponential schedule summability.
- `ThreeCommuting/Paper/Examples.lean`: Non-vacuous concrete witnesses for core definitions.
- `ThreeCommuting/Paper/Statements.lean`: Unified paper-level statements index.
- `RigidProducts/`: Vendored complete Lean 4.37.1 proof of the cited companion paper (Goel 2026, Zenodo `10.5281/zenodo.25774309`).
- `PrintAxioms.lean`, `scripts/audit.py`, `scripts/check.sh`, `CLAIM_MAP.tsv`, `AUDIT.md`: Automated build, banned-construct scan, and axiom checks.
