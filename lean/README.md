<!-- LIVE-LINKS-START -->
**Checked by Lean 4 and nanoda.**

This is a **partial formalization** of version 1 of the paper. All 29 checked declarations compile in Lean 4 and pass independent verification with `nanoda`, with no custom axioms declared in Lean. Some steps of this paper’s own proof remain unproved and are taken as explicit hypotheses (specifically the Part II combinatorial estimates of Sections 8.1 and 10–29 packaged in `AssembleInputs` and the weak-compactness selected-law bridge of Sections 4–5); separately, cited published theorems of other authors are taken as explicit typed hypotheses (`Section3PublishedInputs`, `Section5PublishedInputs`).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof in `ThreeCommuting` and vendored `RigidProducts` has the stated type. | Passed |
| nanoda | An independent proof checker accepted the exported declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_three_commuting_maps_pointwise/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# The Linear Furstenberg–Bergelson–Leibman (2002) Conjecture Holds for Three Commuting Maps with One Structured Function

The paper is on the [front page of this repository](https://github.com/david44hello/paper_three_commuting_maps_pointwise) (Zenodo [10.5281/zenodo.25867325](https://doi.org/10.5281/zenodo.25867325), [mathpreprints.org/DJPDB.MGTRV](https://mathpreprints.org/DJPDB.MGTRV)).

## What is proved in Lean

- **Theorem 1.1 (`sc:ergodic`) and twisted variant:** Pointwise a.e. convergence on an arbitrary probability space when `h ∘ A = h ∘ B` and `h ∘ C = h ∘ AB` a.e. (and the unit-eigenvalue twisted variant used in Lemma 4.2), proved unconditionally from Theorem 1.2 (`FiniteJumpEstimate`) using pure Mathlib (`ThreeCommuting/Proofs/Theorem1_1.lean`).
- **Theorem 1.2 (`sc:finite`) — Section 30 assembly and double-exponential schedule:** The closing limiting argument of Section 30 (`Section30Assemble.lean`) from the four internal Part II inputs (`AssembleInputs`) and stage approximation bound, together with an unconditional proof of the double-exponential schedule summability and tail convergence `q_J → 0` for `ρ_j = exp(-exp((j+2)²))` and `α_j = exp(-exp((j+2)³))` (`Section30Schedule.lean`).
- **Theorem 1.3 (`in:separate`), Theorem 3.1 (`sb:main`), and Lemma 3.2 (`sb:weighted`):** Proved from Theorem 1.2 and explicitly typed published external inputs (`Section3PublishedInputs`: Paik–Shmalo 2026, Host–Kra 2009, Chu–Frantzikinakis–Host 2011, Guo–Xiao–Zhang 2026), including the Haar circle lift, compact nilmanifold closure under exponential twists, and maximal ergodic Borel–Cantelli `L¹` approximation (`BirkhoffApprox.lean`, `Section3Separate.lean`).
- **Lemma 4.3 (`rf:rigid`), Corollary 4.4 (`rf:frequencies`), Theorem 4.1 (`rf:main`), Theorem 5.1 (`wr:main`), and Theorem 1.4 (`in:rigid`):** Unconditional proofs of Lemma 4.3 (Hilbert space tightness, Prokhorov compactness, and unitarity in `Section4Rigid.lean`), Hilbert space van der Corput (`Section4Main.lean`), Kac’s first-return measure-preservation theorem on measurable equivalence relations (`Section4Upgrade.lean`), the finite scalar-disk net, the commuting unitary matrix lift, and the one-point-factor reduction for Theorem 1.4 (`Section5Weights.lean`), invoking the vendored Lean 4.37.1 proofs of Theorem 2 and Lemma 4 of the companion paper `RigidProducts` (Goel 2026, Zenodo `10.5281/zenodo.25774309`), given explicitly typed published inputs (`Section5PublishedInputs`) and internal weak-compactness/projection bridges (`SelectedLawCubeVanishing`, `hdecomp_D`, `hdecomp_K`).
- **Theorem 6.1 (`ir:main`):** Transfinite ordinal induction (`Ordinal.limitRecOn`) and box-factor upgrade to simultaneous nilsequence weights (`Section6Iterate.lean`), given the tower step hypotheses and `Section3PublishedInputs`.
- **Lemma 8.2 (`sc:cutoff`), Corollary 8.3 (`sc:sparse`), and Lemma 9.1 (`sc:noisehit`, Difference Hitting Lemma):** Unconditional proofs of exact moment cancellation, compact support on `[-1/r, 1/r]`, `L¹` bound `≤ 12/r²`, weighted variation bound `≤ 24/r⁹` (`Section8Sparse.lean`, `Section8Integral.lean`), optimal amplification `d = ε^{10}` yielding `O(ε k + ε⁻²⁰ √h)`, and the greedy pivot + Cauchy–Schwarz proof of `(1 + C) h^κ` from decoupling inequality (9.1) (`Section9NoiseHit.lean`).
- **Non-vacuous concrete witnesses (`Examples.lean`):** Compiled witnesses for `disjointJumps`, `IsNilsequence` (constants and linear exponentials on `Circle`), and a nontrivial `CommutingStandardTriple` on `AddCircle 1`.

## What is assumed or not yet formalized

- **Published theorems of other authors (explicit typed hypotheses, no extra axioms):** `Section3PublishedInputs` and `Section5PublishedInputs` in `ThreeCommuting/Defs/ExternalInputs.lean` (Paik–Shmalo 2026, Host–Kra 2005/2009, Chu–Frantzikinakis–Host 2011, Guo–Xiao–Zhang 2026).
- **Unformalized internal steps of this paper (explicit typed hypotheses or not yet formalized):** The core Part II combinatorial/harmonic-analysis proofs of Sections 8.1 and 10–29 (Lemma 8.1, Theorem 10.1, Lemmas 11.1–15.1, Corollary 12.2, Theorem 16.1, Lemma 17.1, Theorem 17.2, Lemmas 18.1–25.2, Theorem 26.1, Lemmas 27.1–28.1, Proposition 29.1, Theorem 30.1, and the hypercontractive decoupling proof of (9.1)), and the weak-compactness selected-law bridge of Sections 4–5.

The [claim map](CLAIM_MAP.tsv) lists all 29 checked declarations, [the report](AUDIT.md) lists their axiom checks, and [the reading guide](WHAT_TO_READ.md) details every proof and every open step.

## How to verify

Install Lean through `elan` (pinned toolchain and Mathlib version `v4.37.1`), then run from this `lean/` directory:

```sh
./scripts/check.sh
```

This checks the frozen statement hashes, scans all Lean files for forbidden constructs, builds `ThreeCommuting` (including vendored `RigidProducts`), and checks the axiom dependencies of all 29 declarations listed in [the report](AUDIT.md).

Copyright (C) Dave Goel 2026–now. See the repository license.

All rights reserved.
