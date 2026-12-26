<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean proves Theorem 2.1 and the triangular-reference formulation of Theorem 1.1 given the geometric and probabilistic inputs listed below. It proves that three families of test expectations converge to their triangular-lattice limits. Identifying these limits with the named continuum laws is outside Lean. The inputs are explicit theorem parameters. No custom axioms were added.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the six proofs in the formulations below. | Passed |
| nanoda | An independent kernel checked the exported proofs of those formulations. | Passed |
| Comparator | The proof of Theorem 2.1 matches its separate Lean statement. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_fixed_linear_chart_percolation_triangulations/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Every Periodic Planar Triangulation Admits a Fixed Linear Chart for Cardy's Formula in Fair Site Percolation

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_fixed_linear_chart_percolation_triangulations).

For a fixed local sample, changing faraway colors can change which visits of a circuit get grouped together. Let d bound the edge lengths and take R ≥ 100d. Freeze the colors through radius R + 3d and put deterministic weights on faces with barycenters strictly inside radius R/5. On each rim, sum the tagged weights times the conjugate third-root phases. Theorem 2.1 sums the squared magnitudes of these sums over rims leaving the closed disk of radius 2R and maximizes over extensions with finite clusters **before** taking the moment. For each positive real order q, the q-th root of the expected q-th power of the square root of that maximum is bounded by the Euclidean norm of the weights times a constant depending only on the order and the triangulation. The proof uses this estimate to show that the same orientation-preserving real-linear map works along every sequence of decreasing positive mesh sizes tending to zero.

## What is proved

The six formulations below are deductions from explicit hypotheses. The result names in the table are relative to `FixedChart`. The inputs below also use definitions from the companion libraries. Sections 3 and 4 provide the geometric and probabilistic steps in Theorem 2.1.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | [fixed_chart](FixedChart/Paper.lean) | The stationary formula, positive determinant, zero microscopic excess, Cardy's formula and convergence of three classes of test expectations to their triangular-lattice limits, given the geometric and probability inputs below and the scaling results of the three companions. |
| Theorem 2.1 | [maximal_inequality](FixedChart/Estimates.lean) | All positive real orders under the disk, support and extension conditions above, given the geometric and probability inputs. The maximum of the whole exiting-rim sum is attained. |
| Lemma 3.1 | [collar_cost](FixedChart/Excursions.lean) and [Collar.retained_cost](FixedChart/Chord.lean) | Measurability in the collar and the two-scale probability bound for both path conventions when 0 < δ < h/200, h < 1/1000, d < δR/100 and δR is sufficiently large for the triangulation, given vertex coverage and the two crossing results of I. |
| Lemma 3.2 | [explicit_fans](FixedChart/ExactFans.lean) and [two_fans](FixedChart/Excursions.lean) | First and last marks of an admissible partition, split triangles, a spherical cycle and exact directed-edge agreement, given the geometric and rim inputs. The constructed partition uses edge counts. The exclusions concern walks on the vertices of the disk. |
| Lemma 4.1 | [excursion_count](FixedChart/ExactCount.lean) | A simultaneous count depending on the center, radius and collar sample, with a uniform exponential tail for sufficiently large R, given vertex coverage, RSW and Reimer's inequality. |
| Proposition 6.1 | [mean_square_convergence](FixedChart/Estimates.lean) | Mean-square convergence for every positive cutoff and every compactly supported smooth real test on a common transport sequence, given the inputs of Theorem 2.1, infinite-volume Bessel and rigidity. |

## What is assumed

The [definitions](PercolationRSW/Foundations.lean) specify an embedded periodic plane triangulation. `VertexCovered` requires every vertex to lie on a triangle, as it does in the paper. The ambient structure alone would allow extra isolated vertices.

* **Geometry.** We use the polygonal winding number and Jordan separation in the form `Winding.Index`, and the face-boundary theorem for finite 2-connected plane graphs in the form `Block.FaceTheorem`. The proof constructs the right-hand disk of the excursion and the split sphere.
* **Rims and local probability.** The [first companion](https://doi.org/10.5281/zenodo.25639801) supplies the spherical no-bypass criterion and tags (`Block.RimCriterion`), the single exterior cone (`ConeExistence`), almost-sure rim facts (`TypicalRims`), box and circuit bounds (`AllScalesRSWStatement`), the finite ordered crossing identity (`Collar.RectangleEquality`) and the alternating three-arm bound (`Collar.AlternatingSimpleBound`). We also use [Reimer's finite product inequality](https://doi.org/10.1017/S0963548399004113) (`ReimerInequality`).
* **Scaling.** The additional inputs for Theorem 1.1 are `InfiniteVolumeBesselStatement` and `StationaryFinite` from I, `BulkTransportStatement` from the [second companion](https://doi.org/10.5281/zenodo.25639837), and `RigidityStatement`, `SubtractionStatement` and `Charts` from the [third companion](https://doi.org/10.5281/zenodo.25641133). Finiteness of the nonnegative stationary cell sum is required explicitly. Lean proves absolute summability and integrability for the complex square.

I, II and III are preprints. The outside results listed above are passed as theorem parameters. Their full proofs are not formalized here. The kernel dependency report does not list theorem parameters. The [guide](WHAT_TO_READ.md) spells out their precise meanings, sources and uses.

For Lemma 3.2 the vertex-induced convention allows edges with both endpoints in the disk. On a disk without exterior chords it agrees with the retained-edge convention by [FixedChart.Collar.retained_iff](FixedChart/Chord.lean). On any disk the vertex-induced exclusion implies the retained-edge exclusion. The recovery proof uses the vertex-induced exclusion.

The three marginal laws are characterized by convergence to the same test expectations as on the equilateral triangular lattice. Lean proves existence and transfer of those expectations. The identification of the triangular limits with chordal SLE(6), the continuum nonsimple loop process CLE(6) and continuum quad percolation is external, as in III. No joint limit is claimed. The library does not construct the continuum processes or reprove the cited percolation theorems in full.

The [comparison statement](RegistryChallenge.lean) selects Theorem 2.1 only. Its open proof is intentional. [RegistrySolution](RegistrySolution.lean) imports the proof under the same name. The other five formulations are in the library and in the [claim map](CLAIM_MAP.tsv). The [audit](AUDIT.md) lists kernel dependencies for all six.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git and Python 3. Use the pinned Lean 4.37.1 toolchain and Mathlib revision. From this directory run

```bash
bash scripts/check.sh
```

The last line should read `PASS Build, source scan and mapped declaration audit.` To inspect the headline types and axioms, run `lake env lean PrintAxioms.lean`. For the separate Theorem 2.1 comparison use a fresh checkout on Linux with bubblewrap installed and the toolchain executables on PATH.

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

Comparator checks equality to the formal statement. Matching that statement to the paper requires mathematical reading.

Dave Goel. Copyright (C) Dave Goel 2026–now. Released under the [Apache License 2.0](LICENSE). See [third-party credits](NOTICE).
