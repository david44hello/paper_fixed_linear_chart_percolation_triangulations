# Every Periodic Planar Triangulation Admits a Fixed Linear Chart for Cardy's Formula in Fair Site Percolation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/VGXSN.GLHZX  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25683558  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25644995  
**Hexagon Math:** https://hexagonmath.org/2612.08325

## Abstract

For each locally finite, doubly periodic straight-line planar triangulation with finitely many face orbits, we prove that a single orientation-preserving real-linear change of coordinates yields Cardy's crossing formula in the scaling limit of independent fair site percolation. Up to complex similarity, stationary microscopic energies determine this chart. In this chart the chordal exploration interface with Dobrushin boundary conditions in bounded Jordan domains, the full-plane loop collection and the quad-crossing configuration each converge in law as the mesh shrinks to zero. For deterministic weights supported inside a disk, we establish bounds of every finite order on the l^2 norm of a weighted orthogonal field over rims leaving a concentric larger disk, maximized over finite-cluster exterior colorings outside an intermediate frozen disk. Outside two local three-arm exclusions in an outer collar of that disk, we represent each deep rim excursion inside the weight disk using two fans on a sphere. Independence of the collar event from child maxima yields the second-moment bound by recursion, which amplifies to all finite moments and rules out loss of uniform integrability along bulk-transport subsequences.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and `nanoda` 0.4.32 checked the six numbered results in the library (Theorems 1.1 and 2.1, Lemmas 3.1, 3.2 and 4.1, and Proposition 6.1), and `lake comparator` checked Theorem 2.1 against its standalone Lean statement. The library uses no custom axioms. The triangular-reference formulation of Theorem 1.1, Theorem 2.1, Lemmas 3.1, 3.2 and 4.1, and Proposition 6.1 are proved as conditional deductions from explicit theorem parameters. The explicit inputs are vertex coverage of the embedded periodic plane triangulation (`VertexCovered`), polygonal winding number and Jordan separation, the face-boundary theorem for finite 2-connected plane graphs, Reimer’s finite product inequality, and cited results from the three companion preprints: spherical no-bypass rim criteria and tags, exterior cone existence, almost-sure rim facts, all-scales RSW box and circuit bounds, the finite ordered-crossing identity, alternating three-arm bounds, infinite-volume Bessel estimates and stationary finiteness from the first companion; bulk transport from the second companion; and rigidity, subtraction and convergent charts from the third companion. For Lemma 3.2, recovery uses the vertex-induced exclusion convention (which agrees with the retained-edge convention on disks without exterior chords). In Theorem 1.1, the three limiting laws are marginal statements characterized by convergence to the same test expectations as on the equilateral triangular lattice; no joint limit is claimed. The full proofs of the cited geometry, Reimer and companion-preprint results, constructions of the continuum processes, and the external identification of the triangular reference limits with chordal SLE(6), CLE(6) and continuum quad percolation remain outside Lean.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_fixed_linear_chart_percolation_triangulations/

## Contents

- `paper/fixed_linear_chart_percolation_triangulations_v3.pdf`: the paper (v3, 15 pages).
- `paper/fixed_linear_chart_percolation_triangulations_v3.tex`: its LaTeX source.
- `paper/figures/fig1_excess_phase.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 02:16:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981632** (`2026-12-26 03:16:34 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:27:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981680** (`2026-12-26 11:21:01 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:40:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981826** (`2026-12-27 11:03:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
