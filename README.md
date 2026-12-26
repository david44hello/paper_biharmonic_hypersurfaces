# Every Biharmonic Hypersurface in a Sphere Has Constant Mean Curvature, as Conjectured in 2008

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JKNWH.LRGTL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25652174  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25647169

## Abstract

We prove that every connected biharmonic hypersurface of the unit sphere S^(n+1), n ≥ 2, has constant mean curvature, without any assumption on completeness, compactness or the principal curvatures. This is the hypersurface case of a conjecture of Balmuş, Montaldo and Oniciuc. More generally, for n ≥ 2 a connected hypersurface M^n of a Riemannian space form of any curvature whose mean curvature vector satisfies ΔH = ΛH with a constant Λ has constant mean curvature. For Λ ≤ 0 this was known. For Λ > 0 it was known, to our knowledge, only in low dimensions or under additional assumptions. In Euclidean space it follows that connected null 2-type hypersurfaces of any dimension n ≥ 2 have constant mean curvature. For connected hypersurfaces of pseudo-Riemannian space forms with nondegenerate induced metric the same equation implies constant mean curvature unless the gradient of the mean curvature is a null vector field that does not vanish identically. This cannot happen if the shape operator is diagonalizable over the reals at every point. The proof reduces the problem to a system of ordinary differential equations, which we study in complex time. One of the equations alone gives an estimate for the principal curvature in the direction of the gradient, which implies that this curvature is constant if it is an entire function of time. The remaining equation excludes finite singularities: if a blow-up limit of this curvature at such a point were not zero, it would give a solution on an algebraic curve, where the equations contradict each other. So all these limits are zero, and then a perturbed Euler equation shows that the singularity is removable.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_biharmonic_hypersurfaces/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and `nanoda` 0.4.32 checked the proofs. All four main theorems use only Lean’s three standard axioms, without any assumed outside theorem or computer calculation. The four statements checked by `lake comparator` are Theorems 1.1, 1.2, 1.3 and 2.3. The geometric results concern connected smooth immersed hypersurfaces of dimension at least two. In the unit sphere, stationarity of the bienergy under compactly supported chart variations with the induced metric held fixed implies constant squared mean curvature. The same conclusion holds in Riemannian space forms if the rough Laplacian of the mean curvature vector is a constant real multiple of that vector. In pseudo-Riemannian space forms with nondegenerate induced metric, this equation forces the gradient of the scalar mean curvature to have squared length zero. Constancy of the squared mean curvature follows if the induced metric is definite or the shape operator is diagonalizable over the reals everywhere. Theorem 2.3 proves local constancy of the curvature in the constrained holomorphic system. The classification of proper biharmonic hypersurfaces, the higher-codimension conjecture and the general question of nonzero null gradients remain open in the paper.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_biharmonic_hypersurfaces/

## Contents

- `paper/biharmonic_hypersurfaces_v2.pdf`: the paper (v2, 12 pages).
- `paper/biharmonic_hypersurfaces_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v1.01/SHA256SUMS.txt) (137 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 08:35:43 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 08:35 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 04:55:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981647** (`2026-12-26 05:12:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_biharmonic_hypersurfaces/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 09:32:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981672** (`2026-12-26 09:56:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
