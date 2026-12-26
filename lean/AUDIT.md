# Kernel axiom audit

Lean reported dependencies for 9 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FixedChart.Collar.retained_cost` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.RingCount.exists_arc_bound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.collar_cost` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.excursion_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.explicit_fans` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.fixed_chart` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.maximal_inequality` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.mean_square_convergence` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `FixedChart.two_fans` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
