-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Conclusion
public import Biharmonic.Consequences.Nonpositive
public import Biharmonic.Consequences.Laplacian
public import Biharmonic.Consequences.NullTwoType
public import Biharmonic.Consequences.Example

@[expose] public section
noncomputable section
open Set Module Manifold
open scoped ContDiff

/-! # Consequences: corollaries of Theorem 1.2 stated in the introduction

1. `ImmersedHypersurface.minimal_of_nonpos`: `Δ H⃗ = L H⃗` with `L ≤ 0` implies minimality for
   hypersurfaces of dimension at least two in Riemannian space forms.
2. `IsNullTwoType.constant_mean_curvature` and, without `L ≠ 0` and nonconstancy,
   `constant_of_split`: connected Euclidean null 2-type hypersurfaces of dimension at least two have constant mean curvature.

Below are the same results for hypersurfaces of `ℝ^(n+1)`. -/

namespace Biharmonic

section Euclidean
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {φ : M → EuclideanSpace ℝ (Fin (n + 1))}

/-- Chen's conjecture for hypersurfaces: biharmonic hypersurfaces of `ℝ^(n+1)`, `n ≥ 2`, are
minimal. -/
theorem chen_hypersurface (hn : 2 ≤ n)
    (hφ : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p))
    (hb : IsBiharmonic (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ) :
    IsMinimal (E := EuclideanSpace ℝ (Fin n)) (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ :=
  (ImmersedHypersurface.of_immersion flatMetric_riemannian (by simp) hφ hinj).minimal_of_biharmonic
    no_matrix_path (by simpa using hn) flatMetric_curvature flatMetric_riemannian hb le_rfl

/-- Connected null 2-type hypersurfaces of `ℝ^(n+1)`, `n ≥ 2`, have constant mean curvature. -/
theorem null_two_type_hypersurface [PreconnectedSpace M] (hn : 2 ≤ n)
    (hφ : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p)) {L : ℝ}
    (h : IsNullTwoType φ hφ hinj L) :
    ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ :=
  (h.constant_mean_curvature no_matrix_path (by simpa using hn) (by simp)).1

end Euclidean
end Biharmonic
