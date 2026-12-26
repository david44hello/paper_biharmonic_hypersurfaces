-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.MatrixDefs
public import Biharmonic.Geometry.Tensor
public import Biharmonic.Geometry.Charpoly
public import Biharmonic.Geometry.Core
public import Biharmonic.Geometry.Flow
public import Biharmonic.Geometry.Diagonal
public import Biharmonic.Geometry.Gauss
public import Biharmonic.Geometry.Extrinsic
public import Biharmonic.Geometry.Local
public import Biharmonic.Geometry.Change
public import Biharmonic.Geometry.Manifold
public import Biharmonic.Geometry.Scalar
public import Biharmonic.Geometry.Sphere
public import Biharmonic.Geometry.Inputs
public import Biharmonic.Jiang

@[expose] public section
noncomputable section
open Set Module Manifold
open scoped ContDiff

/-! # the theorems of the introduction from `NoMatrixPath`

Theorem 1.1 is `theorem_1_1` in `Sphere.lean`, Theorem 1.2 is
`ImmersedHypersurface.theorem_1_2` in `Manifold.lean`. Lemma 2.1 is `Hypersurface.split_iff` with
`Hypersurface.biharmonic_iff`. Lemma 2.2 is `Frame.exists_simple`, `Frame.geodesic`,
`Frame.NS_comm` and `Frame.matrixPath`. -/

namespace Biharmonic
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c L : ℝ}

/-- **Theorem 1.3.** Let `M` be a connected hypersurface with nondegenerate induced metric of a
pseudo-Riemannian manifold of constant curvature, with `Δ H⃗ = L H⃗`. Then `⟨∇H, ∇H⟩ = 0`. If the
induced metric is definite, or if the shape operator is diagonalizable over the reals at each
point, then the mean curvature is constant. -/
theorem theorem_1_3 [PreconnectedSpace M] (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E)
    (H : ImmersedHypersurface (E := E) gN φ) (hN : gN.ConstantCurvature c)
    (heq : MeanEquation (E := E) gN φ L) :
    (ForNormals (E := E) gN φ fun ε g f ξ u =>
      induced g f u (grad (induced g f) (meanCurv ε g f ξ) u)
        (grad (induced g f) (meanCurv ε g f ξ) u) = 0) ∧
    (DefiniteInduced (E := E) gN φ ∨ DiagonalizableShape (E := E) gN φ →
      ConstantMeanCurvature (E := E) gN φ) :=
  ⟨H.null_gradient hNo hn hN heq, H.constant_mean_curvature hNo hn hN heq⟩

/-- For smooth immersed Riemannian hypersurfaces, chart criticality of the bienergy is equivalent to zero bitension. -/
theorem isBiharmonicMap_iff [MeasurableSpace E] [BorelSpace E]
    (hR : gN.Riemannian) (H : ImmersedHypersurface (E := E) gN φ) :
    IsBiharmonicMap (E := E) gN φ ↔ IsBiharmonic (E := E) gN φ := by
  have key : ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N,
      (CriticalBienergy (induced (gN.coord e') (loc φ e e')) (gN.coord e') e'.target
        (loc φ e e') (dom φ e e') ↔
      ∀ u ∈ dom φ e e', bitension (gN.coord e') (loc φ e e') u = 0) := by
    intro e he e' he'
    have I := H.isoImm he he'
    refine jiangFirstVariation E F _ _ _ _ _ I.openΩ I.openU ⟨I.sind, fun u hu => I.isymm hu, I.nondeg⟩ I.metric
      ?_ (hR e' he') I.maps I.smooth
    intro u hu X hX
    rw [induced_apply]
    apply hR e' he' _ (I.maps hu)
    intro hz
    apply hX
    apply I.nondeg u hu
    intro Y
    simp [induced_apply, hz]
  exact ⟨fun h e he e' he' => (key e he e' he').1 (h e he e' he'),
    fun h e he e' he' => (key e he e' he').2 (h e he e' he')⟩

/-- **Theorem 1.1** with biharmonic hypersurfaces as critical points of the bienergy. The implication from the matrix equation also uses the first variation of the bienergy. -/
theorem theorem_1_1_variational (hNo : NoMatrixPath) {n : ℕ} (hn : 2 ≤ n)
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {φ : M → Sph (n + 1)} (hφ : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p))
    (hb : IsBiharmonicMap (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ) :
    ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ ∧
      (IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ ∨
        (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ fun _ g f ξ u =>
          tr ((shape g f ξ u).comp (shape g f ξ u)) = n) ∧
        ConstantScalarCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ) :=
  theorem_1_1 hNo hn hφ hinj ((isBiharmonicMap_iff (round_riemannian _)
    (ImmersedHypersurface.of_immersion (round_riemannian _) (by simp) hφ hinj)).1 hb)

end Biharmonic
