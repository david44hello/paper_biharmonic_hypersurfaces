-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry
public import Biharmonic.Conclusion

@[expose] public section
noncomputable section
open Set Module Manifold Filter
open scoped ContDiff Topology

namespace Biharmonic.Paper

/-- Theorem 2.3. Every holomorphic solution of the first-order, trace and second-order equations
with at least one index has locally constant k. -/
theorem ode
    (m : ℕ) (hm : 1 ≤ m) (c L : ℂ) (k : ℂ → ℂ) (l a : Fin m → ℂ → ℂ)
    (U : Set ℂ) (ho : IsOpen U) (z : ℂ) (hz : z ∈ U) (s : Solves m c L k l a U) :
    ∀ᶠ w in 𝓝 z, k w = k z :=
  rigidity m hm c L k l a U ho z hz s

/-- Theorem 1.1. Given a connected smooth immersion of dimension n ≥ 2 in the
unit sphere of dimension n + 1, the round metric exists with the Euclidean
pullback components in the atlas. For every such metric, stationarity of the
bienergy under compactly supported chart variations gives constant H². If the immersion
is nonminimal, its squared shape norm is n and its scalar curvature is constant. -/
theorem sphere
    {n : ℕ} (hn : 2 ≤ n)
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {φ : M → Sph (n + 1)} (hφ : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p)) :
    (∃ g : PseudoMetric (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)),
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)), ∀ v ∈ e.target,
        g.coord e v = roundCoord (n + 1) e v) ∧
    ∀ g : PseudoMetric (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)),
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)), ∀ v ∈ e.target,
        g.coord e v = roundCoord (n + 1) e v) →
      IsBiharmonicMap (E := EuclideanSpace ℝ (Fin n)) g φ →
      ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n)) g φ ∧
        (IsMinimal (E := EuclideanSpace ℝ (Fin n)) g φ ∨
          (ForNormals (E := EuclideanSpace ℝ (Fin n)) g φ fun _ h f ξ u =>
            tr ((shape h f ξ u).comp (shape h f ξ u)) = n) ∧
          ConstantScalarCurvature (E := EuclideanSpace ℝ (Fin n)) g φ) := by
  refine ⟨⟨roundMetric (n + 1), fun _ _ _ _ => rfl⟩, ?_⟩
  intro g hg hb
  have hR : g.Riemannian := by
    intro e he v hv X hX
    rw [hg e he v hv]
    exact round_riemannian _ e he v hv X hX
  have hN : g.ConstantCurvature 1 := by
    intro e he
    refine { g.metricOn e he with curvature := ?_ }
    intro v hv X Y Z
    have hcoord : g.coord e =ᶠ[𝓝 v] (roundMetric (n + 1)).coord e :=
      (e.open_target.eventually_mem hv).mono (hg e he)
    have hΓ : christoffel (g.coord e) =ᶠ[𝓝 v] christoffel ((roundMetric (n + 1)).coord e) :=
      (eventually_eventually_nhds.mpr hcoord).mono fun _ hw => christoffel_congr hw
    have hc := (round_curvature (n + 1) e he).curvature v hv X Y Z
    unfold curv at hc ⊢
    rw [hΓ.fderiv_eq, hΓ.self_of_nhds, hcoord.self_of_nhds]
    exact hc
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have H : ImmersedHypersurface (E := EuclideanSpace ℝ (Fin n)) g φ :=
    ImmersedHypersurface.of_immersion hR (by simp) hφ hinj
  have heq := (H.biharmonic_iff (by rw [hd]; omega) hN).1 ((isBiharmonicMap_iff hR H).1 hb)
  rw [hd, mul_one] at heq
  obtain ⟨h1, h2⟩ := H.theorem_1_2 no_matrix_path (by rw [hd]; exact hn) hN hR heq
  exact ⟨h1, h2.imp id fun h => ⟨h, H.constant_scalar hN hR (by rw [hd]; omega) h1 h⟩⟩

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c L : ℝ}

/-- Theorem 1.2. For a connected smooth immersed hypersurface of dimension
at least two in a Riemannian space form, suppose the rough Laplacian of the
mean curvature vector is the constant real multiple L of it. Then H² is constant
and the hypersurface is minimal or the squared norm of the shape operator is L. -/
theorem riemannian
    (hn : 2 ≤ finrank ℝ E) (H : ImmersedHypersurface (E := E) gN φ)
    (hN : gN.ConstantCurvature c) (hR : gN.Riemannian)
    (heq : MeanEquation (E := E) gN φ L) :
    ConstantMeanCurvature (E := E) gN φ ∧
      (IsMinimal (E := E) gN φ ∨ ForNormals (E := E) gN φ fun _ g f ξ u =>
        tr ((shape g f ξ u).comp (shape g f ξ u)) = L) :=
  H.theorem_1_2 no_matrix_path hn hN hR heq

/-- Theorem 1.3. For a connected smooth immersed hypersurface of dimension
at least two with nondegenerate induced metric in a pseudo-Riemannian space
form, suppose the rough Laplacian of the mean curvature vector is a constant
real multiple of it. Then the gradient of H has square zero. Under the same
hypotheses, a definite induced metric or a shape operator diagonalizable over
the reals at every point implies constant H². -/
theorem pseudo
    (hn : 2 ≤ finrank ℝ E) (H : ImmersedHypersurface (E := E) gN φ)
    (hN : gN.ConstantCurvature c) (heq : MeanEquation (E := E) gN φ L) :
    (ForNormals (E := E) gN φ fun ε g f ξ u =>
      induced g f u (grad (induced g f) (meanCurv ε g f ξ) u)
        (grad (induced g f) (meanCurv ε g f ξ) u) = 0) ∧
    (DefiniteInduced (E := E) gN φ ∨ DiagonalizableShape (E := E) gN φ →
      ConstantMeanCurvature (E := E) gN φ) :=
  theorem_1_3 no_matrix_path hn H hN heq

end Biharmonic.Paper
