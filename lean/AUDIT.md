# Kernel axiom audit

Lean reported dependencies for 64 distinct declarations in 33 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Biharmonic.Cylinder.isNullTwoType` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Cylinders.circular_cylinders` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Cylinders.cylinder_family` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Example.nonconstant` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Frame.NS_comm` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Frame.dense_simple` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Frame.geodesic` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Frame.matrixCurve` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Frame.matrixPath` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.FullSystem.bounded_of_decay` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.FullSystem.degree_le_two` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.FullSystem.exclude_limit` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.FullSystem.radialEulerIdentity` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.FullSystem.solves` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Hypersurface.split_iff` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Indefinite.nullGraph_theorem_1_3` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Indefinite.nullGraph_witness` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Intrinsic.gradient_zero_of_diagonalizable` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Orbit.exists_P_ne_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Paper.ode` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Paper.pseudo` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Paper.riemannian` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Paper.sphere` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Projective.contradiction` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Projective.no_zero` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Projective.slope_at_zero` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Projective.stationary_impossible` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Rational.trace_impossible` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Solves.continue` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.Solves.on_ball` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.SphereFrame.round_curvature` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.TracePath.finite_singularity` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.TraceSystem.polynomial_not_identically_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.biconservative_singularity` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.biharmonic_map_iff_eigen` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.briotBouquetExistence` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.chen_hypersurface` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.clifford_example` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.constant_of_entire_extension` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.curvature_estimate` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.degree_at_infinity` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.exists_laurent_place` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.extension_from_decay` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.fundamentalBasis` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.isBiharmonicMap_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.jiangFirstVariation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.lap_position` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.linearContinuation` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.meanEquation_of_split` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.minimal_of_nonpositive` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.minimal_of_nonpositive_curvature` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.no_matrix_path` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.nonzero_example` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.null_two_type_constant` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.null_two_type_hypersurface` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.pairing_eq` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.properClifford_minimal_iff` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.properSphere_not_minimal` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.properSphere_variational` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.properSphere_witness` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.radial_decay_of_full_system` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.radial_lemma_5_1` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.remark_2_4` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Biharmonic.remark_2_4_local` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
