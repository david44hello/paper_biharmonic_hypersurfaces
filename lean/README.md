<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs. | Passed |
| nanoda | An independent proof checker accepts the four proofs. | Passed |
| Comparator | The four proved theorems have the stated Lean types and definitions. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_biharmonic_hypersurfaces/
<!-- LIVE-LINKS-END -->

# Every Biharmonic Hypersurface in a Sphere Has Constant Mean Curvature, as Conjectured in 2008

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_biharmonic_hypersurfaces).

Theorem numbers as in version 1 of the paper.

## What is proved

All four theorems are proved directly. None requires a cited theorem as an extra hypothesis, a custom axiom or an external computer check. The [axiom audit](AUDIT.md) records the dependencies of the declarations in the [claim map](CLAIM_MAP.tsv).

The geometric theorems concern connected smooth immersed hypersurfaces of dimension **n ≥ 2**. The rough Laplacian is minus the metric trace of the second covariant derivative. The squared shape norm is tr(A²). For a local unit normal of squared length ε the convention is nH = ε tr(A). The mean curvature H can change sign with the choice of unit normal. Constancy means that H² has one value over the whole hypersurface. The proofs require neither a global normal nor completeness or compactness.

| Paper | Declaration in `Biharmonic.Paper` | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | [`sphere`](Biharmonic/Paper/Statements.lean) | A biharmonic hypersurface of the unit sphere has constant mean curvature. If it is nonminimal, its squared shape norm is n and its scalar curvature is constant. |
| Theorem 1.2 | [`riemannian`](Biharmonic/Paper/Statements.lean) | In a Riemannian space form of any curvature, if the rough Laplacian of the mean curvature vector is a constant real multiple L of the vector, then H² is constant. Either the hypersurface is minimal or its squared shape norm is L. |
| Theorem 1.3 | [`pseudo`](Biharmonic/Paper/Statements.lean) | For the same equation in a pseudo-Riemannian space form with nondegenerate induced metric, the gradient of H has square zero. If that metric is definite or the shape operator is diagonalizable over the reals everywhere, H² is constant. |
| Theorem 2.3 | [`ode`](Biharmonic/Paper/Statements.lean) | For any positive number of indices and any complex parameters c and L, the holomorphic first-order, trace and second-order equations imply local constancy of the distinguished curvature. |

Theorem 1.1 uses stationarity of the bienergy for compactly supported variations in charts. Lean proves the first variation formula and the bitension criterion. It constructs the round metric by Euclidean pullback. Theorem 2.3 starts from a germ. Its proof rules out a finite obstruction to continuation of the curvature k.

The library also proves that connected Euclidean null 2-type hypersurfaces in dimension at least two have constant mean curvature. For hypersurfaces of dimension at least two in Riemannian manifolds of constant curvature, it gives minimality if the mean curvature vector satisfies the eigenvalue equation with L ≤ 0. It also gives minimality for biharmonic hypersurfaces of dimension at least two when the ambient Riemannian manifold has nonpositive constant curvature. See [Corollaries.lean](Biharmonic/Corollaries.lean).

## Scope

The four rows above are the statements for Comparator. The library also checks supporting lemmas, corollaries and examples, including the small hypersphere of Euclidean radius 1/√2, products of two spheres of radius 1/√2 and unequal positive dimensions and the circular cylinders. The [reading guide](WHAT_TO_READ.md) gives the proof route and the scope of the accompanying results. It identifies the parts of Remarks 2.4 and 5.2 treated here.

The classification of proper biharmonic hypersurfaces in spheres, the corresponding conjecture in higher codimension and the possibility of a nonzero null gradient in general indefinite signature remain open in the paper.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3. From this folder run

```bash
./scripts/check.sh
```

The script checks the file hashes, scans the sources, obtains the Mathlib cache if needed, builds the proofs and regenerates the axiom report for comparison with `AUDIT.md`. The last line on success is

```text
PASS Build, source scan and mapped declaration audit.
```

To see the four types and their kernel dependencies, run

```bash
lake env lean PrintAxioms.lean
```

To compare the proofs with the independently elaborated statements on Linux with Bubblewrap available, run

```bash
lake --no-cache comparator --config=comparator.json
```

The expected closing line is `Your solution is okay!`. Comparator checks the Lean types and definitions. Reading them against the paper is a separate task.

[RegistryChallenge.lean](RegistryChallenge.lean) contains four deliberately open goals for the comparison. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs and never imports those open goals. The proved declarations use only `propext`, `Classical.choice` and `Quot.sound`.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
