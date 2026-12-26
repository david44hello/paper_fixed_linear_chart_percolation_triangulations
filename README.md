# Every Periodic Planar Triangulation Admits a Fixed Linear Chart for Cardy's Formula in Fair Site Percolation

This repository contains the Lean 4 proofs for [the paper by Dave Goel](https://doi.org/10.5281/zenodo.25644996).

Let d bound edge lengths and take R ≥ 100d. Freeze the colors through radius R + 3d and put deterministic weights on triangles with barycenters strictly inside radius R/5. Over finite-cluster extensions, maximize the energy summed over rims leaving the closed disk of radius 2R. Write M for the square root of this maximum. For every real q > 0, Theorem 2.1 bounds the q-th root of the expectation of M to the power q by a constant times the Euclidean norm of the weights. The scaling argument uses this estimate to obtain a single chart. The proofs use explicit geometric facts and results from the companion preprints. The three marginal limits are formalized by comparison with the triangular lattice. Their continuum identification is external.

[The Lean folder](lean/README.md) gives the statements, input list and verification instructions. Classical plane geometry, Reimer's inequality and the crossing, transport and scaling results of the companion preprints are passed as theorem parameters. Their full proofs are not formalized here.

The six numbered results were checked by Lean 4 and nanoda 0.4.32. The separate statement comparison with `lake comparator` selects Theorem 2.1.

Lean 4 source: https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations/tree/main/lean

## License

Copyright (C) Dave Goel 2026–now. Released under the [Apache License 2.0](LICENSE). The [notices](lean/NOTICE) credit the adapted sources.
