# The Linear Furstenberg–Bergelson–Leibman (2002) Conjecture Holds for Three Commuting Maps with One Structured Function

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/DJPDB.MGTRV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25867325  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25867324

## Abstract

Let A,B,C be commuting invertible measure-preserving maps of a probability space, and let f,g,h be bounded measurable functions. We prove that the averages of f(Aⁿx)g(Bⁿx)h(Cⁿx) over 1 ≤ n ≤ N converge for almost every x when f and g are arbitrary and h is structured in the following sense: h∘A = h∘B and h∘C = h∘AB. For C = AB this only says that h is invariant under AB⁻¹. No spectral, mixing or distality hypothesis is made on the maps. This is a new case of the Furstenberg–Bergelson–Leibman (2002) conjecture on pointwise convergence, for linear averages. For three arbitrary functions the conjecture remains open. The proof rests on a uniform estimate for finite arrays: for every fixed jump size, the mean number of disjoint jumps, counted only up to m, is o(m). On standard probability spaces we then enlarge the class of third functions, with f and g still arbitrary. First, h may belong to a tower of distal extensions for C over certain box factors joined with all joint eigenfunctions of AB⁻¹ and C(AB)⁻¹. The same holds for any finite number of further maps, each with a tower of its own. Second, if A is mildly mixing, h may be any function that is rigid for C, and more generally a function whose translates along suitable random times, possibly of density zero, stay conditionally close to finite lists of functions. In these extensions, for each fixed choice of the functions, one set of full measure serves for all nilsequence weights. Examples built from random walks show that returns reach functions orthogonal to the towers, and that successive returns reach functions that one step does not reach.

## Contents

- `paper/three_commuting_maps_pointwise_v1.pdf`: the paper (v1, 78 pages).
- `paper/three_commuting_maps_pointwise_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 13:50:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982624** (`2027-01-01 14:16:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
