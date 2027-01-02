# Axiom report

Copyright (C) Dave Goel 2026–now. See LICENSE.

All 29 checked declarations in `PrintAxioms.lean` use strictly Lean’s three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. There are zero `sorry`s and zero custom `axiom` declarations anywhere in `ThreeCommuting/` or the vendored companion library `RigidProducts/`.

Published external results of other authors (`Section3PublishedInputs`, `Section5PublishedInputs`) and unformalized internal combinatorial/weak-compactness milestones (`FiniteJumpEstimate`, `AssembleInputs`, `SelectedLawCubeVanishing`, `hdecomp_D`, `hdecomp_K`) are passed as explicit typed hypotheses in the corresponding theorem signatures rather than declared as axioms. See `WHAT_TO_READ.md` for the complete honest accounting of what is proved unconditionally, what is proved given explicit inputs, and what remains unformalized in Lean.

| Declaration | Status | Axioms | Notes |
| --- | --- | --- | --- |
| `ThreeCommuting.Paper.theorem_1_1` | PROVED GIVEN | Standard only | Deduced unconditionally from `FiniteJumpEstimate` (Theorem 1.2). |
| `ThreeCommuting.Paper.theorem_1_2` | PROVED GIVEN | Standard only | Section 30 assembly from `AssembleInputs` (internal Part B inputs) and stage approximation bound. |
| `ThreeCommuting.Paper.theorem_1_3` | PROVED GIVEN | Standard only | Specialization of Theorem 3.1; assumes `FiniteJumpEstimate` and `Section3PublishedInputs`. |
| `ThreeCommuting.Paper.theorem_1_4` | PROVED GIVEN | Standard only | Deduced from Theorem 5.1 on one-point factor; assumes `Section5PublishedInputs`, `hdecomp_D`, `SelectedLawCubeVanishing`. |
| `ThreeCommuting.Paper.theorem_3_1` | PROVED GIVEN | Standard only | Assumes `FiniteJumpEstimate` and `Section3PublishedInputs` (PS, HK, CFH, GXZ). |
| `ThreeCommuting.Paper.lemma_3_2` | PROVED GIVEN | Standard only | Assumes `FiniteJumpEstimate` and `Section3PublishedInputs` (PS, HK, GXZ). |
| `ThreeCommuting.Paper.theorem_4_1` | PROVED GIVEN | Standard only | Assumes `hdecomp_K` decomposition; paired with vendored companion-paper Lemma 4 and `unitaryMatrixLift_comm`. |
| `ThreeCommuting.Paper.lemma_4_3` | PROVED | Standard only | Unconditional pure-Mathlib Hilbert space tightness + compactness + unitarity proof. |
| `ThreeCommuting.Paper.corollary_4_4` | PROVED GIVEN | Standard only | Full first-return + finite-net construction feeding into Theorem 5.1; assumes `Section5PublishedInputs`, `hdecomp_D`, `SelectedLawCubeVanishing`. |
| `ThreeCommuting.Paper.theorem_5_1` | PROVED GIVEN | Standard only | Assumes `Section5PublishedInputs` (PS, HK), `hdecomp_D`, `SelectedLawCubeVanishing`; paired with vendored companion-paper Theorem 2. |
| `ThreeCommuting.Paper.theorem_6_1` | PROVED GIVEN | Standard only | Transfinite ordinal induction + box-factor upgrade; assumes `Section3PublishedInputs` and tower step hypotheses. |
| `ThreeCommuting.Paper.lemma_8_2_compact_support_and_bound` | PROVED | Standard only | Unconditional moment cancellation, compact support, and pointwise bound `≤ 6/r`. |
| `ThreeCommuting.Paper.lemma_8_2_full_bounds` | PROVED | Standard only | Unconditional compact support, `L¹ ≤ 12/r²`, and weighted variation `≤ 24/r⁹`. |
| `ThreeCommuting.Paper.corollary_8_3_optimization` | PROVED | Standard only | Unconditional parameter optimization `d = ε^{10}` yielding `O(ε k + ε⁻²⁰ √h)`. |
| `ThreeCommuting.Paper.lemma_9_1_difference_hitting` | PROVED | Standard only | Unconditional greedy pivot + Cauchy–Schwarz bound `(1 + C) h^κ` from decoupling inequality (9.1). |
| `ThreeCommuting.Paper.section_30_double_exp_schedule` | PROVED | Standard only | Unconditional double-exponential summability and tail convergence `q_J → 0`. |
| `ThreeCommuting.ergodic_pointwise_twisted` | PROVED GIVEN | Standard only | Twisted unit-eigenvalue Theorem 1.1 from `FiniteJumpEstimate`. |
| `ThreeCommuting.hilbert_van_der_corput` | PROVED | Standard only | Unconditional Hilbert space van der Corput lemma. |
| `ThreeCommuting.lemma_4_2_joint_eigenfn_ae` | PROVED GIVEN | Standard only | Joint eigenfunction pointwise convergence from `FiniteJumpEstimate`. |
| `ThreeCommuting.firstReturnMap_measurePreserving` | PROVED | Standard only | Unconditional Kac first-return measure-preservation theorem on equivalence classes. |
| `ThreeCommuting.theorem_4_1_returning_projection_of_332P` | PROVED | Standard only | Direct invocation of vendored `RigidProducts.ProjectionFrame.returning_projection`. |
| `ThreeCommuting.rigidClosedSpan_le_right_pull_of_332P` | PROVED | Standard only | Direct invocation of vendored `RigidProducts.theorem2`. |
| `ThreeCommuting.lemma_5_2_orthogonality_of_332P` | PROVED | Standard only | Combines `lemma_4_3_rigid` and vendored `RigidProducts.theorem2`. |
| `ThreeCommuting.unitaryMatrixLift_comm` | PROVED | Standard only | Unconditional commutation of the Haar unitary matrix lift. |
| `ThreeCommuting.scalar_disk_finite_net` | PROVED | Standard only | Unconditional finite `ε`-net in the closed complex disk. |
| `ThreeCommuting.isNilsequence_const` | PROVED | Standard only | Non-vacuous witness of 0-step nilsequence. |
| `ThreeCommuting.isNilsequence_exp` | PROVED | Standard only | Non-vacuous witness of 1-step nilsequence `n ↦ exp(2πi n α)`. |
| `ThreeCommuting.circleCommutingTriple_identities` | PROVED | Standard only | Non-vacuous witness of a commuting standard probability triple satisfying Theorem 1.1’s identities. |
| `ThreeCommuting.witness_disjointJumps_pos` | PROVED | Standard only | Non-vacuous witness of positive disjoint jump count. |

Run `./scripts/check.sh` to repeat the source scan, full `lake build`, and `#print axioms` check.
