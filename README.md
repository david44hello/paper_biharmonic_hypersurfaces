# Every Biharmonic Hypersurface in a Sphere Has Constant Mean Curvature, as Conjectured in 2008

Lean 4 proofs of the four theorems in [Dave Goel’s paper](https://doi.org/10.5281/zenodo.25647169).

The title refers to connected smooth immersed hypersurfaces of dimension at least two in the unit sphere. Some of them are biharmonic with nonzero mean curvature. Can its magnitude change from point to point on a connected example? Theorem 1.1 rules this out in every dimension at least two, even without completeness or compactness.

More generally, consider a connected smooth immersed hypersurface of dimension at least two in a manifold of constant sectional curvature. Suppose the induced metric is nondegenerate and the rough Laplacian sends the mean curvature vector to a constant real multiple of itself. In a Riemannian ambient manifold the magnitude of the mean curvature is constant. In a pseudo-Riemannian ambient manifold the gradient of the scalar mean curvature has square zero. A definite induced metric or a shape operator diagonalizable over the reals at every point suffices for constancy of the squared mean curvature.

## What is in this repository

The [`lean` folder](lean/README.md) contains the statements, proofs, a guide to the mathematics and instructions for checking the files. All four theorems use only Lean’s three standard axioms.

## Check the proofs

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
