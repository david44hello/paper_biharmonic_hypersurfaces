-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib

/-!
# Biharmonic hypersurfaces and the associated system of ordinary differential equations

Statements of Theorems 1.1, 1.2, 1.3 and 2.3. The sphere statement
includes existence of the metric specified by its pullback components.
All four results are proved in the library.

## Domains and conventions

The names of coordinate formulas below describe their use in these theorems.
Their raw definitions are total. Geometric interpretations are restricted to
open patches in atlas charts, at points of the indicated domains and overlaps,
for smooth maps and fields and smooth symmetric nondegenerate metrics.
For hypersurfaces the pullback is nondegenerate, the codimension is one and
the dimension n is positive. A unit normal is smooth locally on the patch and
has square ε = 1 or −1. All normal-dependent assertions use each such choice
at each point of the patch. The shape operator A uses the minus sign, nH = ε tr A,
the mean curvature vector is H times the normal, and Δ is minus the metric trace
of the second covariant derivative. The squared shape norm in the Riemannian
case is tr(A²). Nondegeneracy tests the left kernel. Metric contractions use
bilinear arguments. The induced form is held fixed in the stationarity test.

In particular, derivatives in these formulas represent derivatives on open
sets of differentiability. An inverse metric is used where it exists. The
bienergy integral represents energy for an integrable density. Admissible
variations on their time interval have smooth integrands on a compact set.
Values assigned by total operations outside these ranges have no geometric
interpretation here. The hypotheses supplying these conditions are in the
structures and in the four statements, not implicit premises of raw formulas.
-/
@[expose] public section
noncomputable section
open Set Module Filter Topology Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3

namespace Biharmonic

/-- The equations on `U`. Theorem 2.3 supplies openness, a base point in `U`, and `m ≥ 1`. -/
structure Solves (m : ℕ) (c L : ℂ) (k : ℂ → ℂ) (l a : Fin m → ℂ → ℂ)
    (U : Set ℂ) : Prop where
  holo : DifferentiableOn ℂ k U
  dl : ∀ i z, z ∈ U → HasDerivAt (l i) ((l i z - k z) * a i z) z
  da : ∀ i z, z ∈ U → HasDerivAt (a i) (a i z ^ 2 + k z * l i z + c) z
  trace : ∀ z ∈ U, ∑ i, l i z = -3 * k z
  dd : ∀ z ∈ U, HasDerivAt (deriv k)
    (deriv k z * (∑ i, a i z) + k z * (k z ^ 2 + (∑ i, l i z ^ 2) - L)) z

/-- Continuous bilinear forms. -/
abbrev Bil (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F →L[ℝ] ℝ

section Defs
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Nondegenerate bilinear form. -/
def Nondeg (B : Bil F) : Prop := ∀ X, (∀ Y, B X Y = 0) → X = 0

/-- Christoffel symbols of the first kind. -/
def koszul (g : F → Bil F) (u : F) : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ g u + (fderiv ℝ g u).flip -
    ((ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (fderiv ℝ g u).flip)

/-- Levi-Civita connection in coordinates, `∇_X Y = DY(X) + christoffel g u X Y`. -/
def christoffel (g : F → Bil F) (u : F) : F →L[ℝ] F →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) F (g u).inverse).comp (koszul g u)

/-- Curvature `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` of a connection in coordinates. -/
def curv (Γ : F → F →L[ℝ] F →L[ℝ] F) (u X Y Z : F) : F :=
  fderiv ℝ Γ u X Y Z - fderiv ℝ Γ u Y X Z + Γ u X (Γ u Y Z) - Γ u Y (Γ u X Z)

/-- Contraction formula, giving the metric trace when `T` is bilinear and `h` nondegenerate. `∑ T (h⁻¹ bⁱ) bᵢ`. -/
def metricTrace [FiniteDimensional ℝ E] (h : Bil E) (T : E → E → W) : W :=
  ∑ i, T (h.inverse (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i))) (finBasis ℝ E i)

/-- Smooth symmetric nondegenerate metric on `U`. Openness is supplied separately. -/
structure MetricOn (g : F → Bil F) (U : Set F) : Prop where
  smooth : ContDiffOn ℝ ∞ g U
  symm : ∀ v ∈ U, ∀ X Y, g v X Y = g v Y X
  nondeg : ∀ v ∈ U, Nondeg (g v)

/-- Metric of constant curvature `c` on `U`. Openness is supplied separately. -/
structure ConstCurvMetric (c : ℝ) (g : F → Bil F) (U : Set F) : Prop extends MetricOn g U where
  curvature : ∀ v ∈ U, ∀ X Y Z,
    curv (christoffel g) v X Y Z = c • (g v Y Z • X - g v X Z • Y)

/-- First fundamental form of `φ`. -/
def induced (g : F → Bil F) (φ : E → F) (u : E) : Bil E :=
  (g (φ u)).bilinearComp (fderiv ℝ φ u) (fderiv ℝ φ u)

/-- Pull-back of the Levi-Civita connection of `g` to vector fields `V` along `φ`. -/
def covAlong (g : F → Bil F) (φ V : E → F) (u : E) : E →L[ℝ] F :=
  fderiv ℝ V u + ((christoffel g (φ u)).flip (V u)).comp (fderiv ℝ φ u)

/-- Second fundamental form `∇̃_X (dφ Y) - dφ (∇_X Y)`, with values in the ambient space. -/
def secondFF (g : F → Bil F) (φ : E → F) (u X Y : E) : F :=
  covAlong g φ (fun v => fderiv ℝ φ v Y) u X -
    fderiv ℝ φ u (christoffel (induced g φ) u X Y)

/-- Mean curvature vector. No choice of a normal field is made. -/
def meanVec [FiniteDimensional ℝ E] (g : F → Bil F) (φ : E → F) (u : E) : F :=
  (finrank ℝ E : ℝ)⁻¹ • metricTrace (induced g φ u) (secondFF g φ u)

/-- Second covariant derivative of a vector field along `φ`. -/
def covAlong2 (g : F → Bil F) (φ V : E → F) (u X Y : E) : F :=
  covAlong g φ (fun v => covAlong g φ V v Y) u X -
    covAlong g φ V u (christoffel (induced g φ) u X Y)

/-- Rough Laplacian `Δ = - tr ∇²`, with the sign of the paper. -/
def roughLap [FiniteDimensional ℝ E] (g : F → Bil F) (φ V : E → F) (u : E) : F :=
  -metricTrace (induced g φ u) (covAlong2 g φ V u)

end Defs

section Trace
variable {E W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Trace of an endomorphism. -/
def tr (T : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)
end Trace

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Diagonalizable over the reals: there is a basis of eigenvectors. -/
def Diagonalizable (T : E →L[ℝ] E) : Prop :=
  ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (d : Fin (finrank ℝ E) → ℝ), ∀ i, T (b i) = d i • b i
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Shape operator of the normal field `ξ`: `⟨A X, Y⟩ = -⟨∇̃_X ξ, dφ Y⟩`. -/
def shape (g : F → Bil F) (φ ξ : E → F) (u : E) : E →L[ℝ] E :=
  -((induced g φ u).inverse.comp
    (((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ φ u)).comp
      ((g (φ u)).comp (covAlong g φ ξ u))))

/-- Mean curvature `H = ε tr A / n` with respect to the normal field `ξ`. -/
def meanCurv (ε : ℝ) (g : F → Bil F) (φ ξ : E → F) (u : E) : ℝ :=
  (finrank ℝ E : ℝ)⁻¹ * (ε * tr (shape g φ ξ u))

/-- Gradient of a function with respect to a metric. -/
def grad (h : E → Bil E) (f : E → ℝ) (u : E) : E := (h u).inverse (fderiv ℝ f u)

/-- A smooth unit normal field on the open set `O`. -/
structure UnitNormal (ε : ℝ) (g : F → Bil F) (φ : E → F) (O : Set E) (ξ : E → F) : Prop where
  isOpen : IsOpen O
  epsq : ε ^ 2 = 1
  smooth : ContDiffOn ℝ ∞ ξ O
  normal : ∀ u ∈ O, ∀ X, g (φ u) (ξ u) (fderiv ℝ φ u X) = 0
  unit : ∀ u ∈ O, g (φ u) (ξ u) (ξ u) = ε
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Equation (1.1), `Δ H⃗ = L H⃗`, on `Ω`. -/
def MeanEq (g : F → Bil F) (φ : E → F) (L : ℝ) (Ω : Set E) : Prop :=
  ∀ u ∈ Ω, roughLap g φ (meanVec g φ) u = L • meanVec g φ u

/-- A definite form has no nonzero null vector. -/
def DefiniteOn (h : E → Bil E) (Ω : Set E) : Prop := ∀ u ∈ Ω, ∀ X, h u X X = 0 → X = 0

/-- Each shape operator is diagonalizable over the reals. -/
def ShapeDiagonalizable (g : F → Bil F) (φ : E → F) (Ω : Set E) : Prop :=
  ∀ (ε : ℝ) (ξ : E → F) (O : Set E), UnitNormal ε g φ O ξ → O ⊆ Ω →
    ∀ u ∈ O, Diagonalizable (shape g φ ξ u)
end

section Defs
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  [ChartedSpace F N]

/-- A smooth pseudo-Riemannian metric on `N`: smooth symmetric nondegenerate components in each
chart of the atlas, with the transformation law of a tensor. -/
structure PseudoMetric where
  coord : OpenPartialHomeomorph N F → F → Bil F
  metricOn : ∀ e ∈ atlas F N, MetricOn (coord e) e.target
  compat : ∀ e ∈ atlas F N, ∀ e' ∈ atlas F N, ∀ v ∈ e.target ∩ e.symm ⁻¹' e'.source,
    induced (coord e') (e' ∘ e.symm) v = coord e v

variable {F N}

/-- Constant sectional curvature `c`. -/
def PseudoMetric.ConstantCurvature (gN : PseudoMetric F N) (c : ℝ) : Prop :=
  ∀ e ∈ atlas F N, ConstCurvMetric c (gN.coord e) e.target

/-- The metric is Riemannian. -/
def PseudoMetric.Riemannian (gN : PseudoMetric F N) : Prop :=
  ∀ e ∈ atlas F N, ∀ v ∈ e.target, ∀ X, X ≠ 0 → 0 < gN.coord e v X X

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Expression of `φ` in the charts `e` of `M` and `e'` of `N`. -/
def loc (φ : M → N) (e : OpenPartialHomeomorph M E) (e' : OpenPartialHomeomorph N F) : E → F :=
  e' ∘ φ ∘ e.symm

/-- Domain of `loc φ e e'`. -/
def dom (φ : M → N) (e : OpenPartialHomeomorph M E) (e' : OpenPartialHomeomorph N F) : Set E :=
  e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source)

/-- A smooth immersed hypersurface with nondegenerate induced metric. The derivative is injective
because the induced metric is nondegenerate. -/
structure ImmersedHypersurface (gN : PseudoMetric F N) (φ : M → N) : Prop where
  codim : finrank ℝ F = finrank ℝ E + 1
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ
  nondeg : ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ u ∈ dom φ e e',
    Nondeg (induced (gN.coord e') (loc φ e e') u)

/-- Every shape operator is diagonalizable over the reals. -/
def DiagonalizableShape (gN : PseudoMetric F N) (φ : M → N) [FiniteDimensional ℝ E] : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N,
    ShapeDiagonalizable (gN.coord e') (loc φ e e') (dom φ e e')

/-- The induced metric is definite. -/
def DefiniteInduced (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N,
    DefiniteOn (induced (gN.coord e') (loc φ e e')) (dom φ e e')

variable [FiniteDimensional ℝ E]

/-- Equation (1.1), `Δ H⃗ = L H⃗`. -/
def MeanEquation (gN : PseudoMetric F N) (φ : M → N) (L : ℝ) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, MeanEq (gN.coord e') (loc φ e e') L (dom φ e e')

/-- Minimal: the mean curvature vector vanishes. -/
def IsMinimal (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ u ∈ dom φ e e', meanVec (gN.coord e') (loc φ e e') u = 0

/-- `P ε g φ ξ u` holds for each local unit normal field `ξ`, in all charts. -/
def ForNormals (gN : PseudoMetric F N) (φ : M → N)
    (P : ℝ → (F → Bil F) → (E → F) → (E → F) → E → Prop) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ (ε : ℝ) (ξ : E → F) (O : Set E),
    UnitNormal ε (gN.coord e') (loc φ e e') O ξ → O ⊆ dom φ e e' →
      ∀ u ∈ O, P ε (gN.coord e') (loc φ e e') ξ u

/-- Constant mean curvature: `H²` is one constant for all local unit normal fields. -/
def ConstantMeanCurvature (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∃ C : ℝ, ForNormals (E := E) gN φ fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = C
end Defs

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Ricci curvature `Ric(Y,Z) = tr (X ↦ R(X,Y)Z)`. -/
def ricci (Γ : E → E →L[ℝ] E →L[ℝ] E) (u Y Z : E) : ℝ :=
  ∑ i, (finBasis ℝ E).coord i (curv Γ u (finBasis ℝ E i) Y Z)

/-- Scalar curvature of a metric in coordinates. -/
def scalarCurv (h : E → Bil E) (u : E) : ℝ := metricTrace (h u) (ricci (christoffel h) u)

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- The induced metric has constant scalar curvature. -/
def ConstantScalarCurvature (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∃ s : ℝ, ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ u ∈ dom φ e e',
    scalarCurv (induced (gN.coord e') (loc φ e e')) u = s
end

section Flat
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Euclidean metric. -/
def flat : V → Bil V := fun _ => innerSL ℝ

end Flat

section Sphere

/-- The unit sphere `S^n` in `ℝ^(n+1)`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

instance factDim (n : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Components of the Euclidean metric pulled back by an inverse chart of the unit sphere. -/
def roundCoord (n : ℕ) (e : OpenPartialHomeomorph (Sph n) (EuclideanSpace ℝ (Fin n))) :=
  induced (flat (EuclideanSpace ℝ (Fin (n+1))))
    (((↑) : Sph n → EuclideanSpace ℝ (Fin (n+1))) ∘ e.symm)
end Sphere

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Tension field `tr ∇dφ` of a smooth map between smooth nondegenerate metrics. -/
def tensionOf (h : E → Bil E) (g : F → Bil F) (φ : E → F) (u : E) : F :=
  metricTrace (h u) fun X Y =>
    covAlong g φ (fun v => fderiv ℝ φ v Y) u X - fderiv ℝ φ u (christoffel h u X Y)

/-- Rough Laplacian of a smooth field `V` along a smooth map `φ` for smooth metrics. -/
def roughLapOf (h : E → Bil E) (g : F → Bil F) (φ V : E → F) (u : E) : F :=
  -metricTrace (h u) fun X Y =>
    covAlong g φ (fun v => covAlong g φ V v Y) u X - covAlong g φ V u (christoffel h u X Y)

/-- Bitension formula `-Δ τ - tr R(dφ, τ) dφ` for a smooth map and smooth metrics. -/
def bitensionOf (h : E → Bil E) (g : F → Bil F) (φ : E → F) (u : E) : F :=
  -roughLapOf h g φ (tensionOf h g φ) u -
    metricTrace (h u) (fun X Y =>
      curv (christoffel g) (φ u) (fderiv ℝ φ u X) (tensionOf h g φ u) (fderiv ℝ φ u Y))

/-- Volume density for a nondegenerate symmetric metric in the chosen basis. -/
def volDensity (h : E → Bil E) (u : E) : ℝ :=
  √|(Matrix.of fun i j => h u (finBasis ℝ E i) (finBasis ℝ E j)).det|

/-- A smooth variation for `|t| < δ`, fixed on `Ω` outside the compact set `K` for those times. -/
structure IsVariation (φ : E → F) (Ω : Set E) (U : Set F) (K : Set E) (δ : ℝ)
    (Φ : ℝ → E → F) : Prop where
  pos : 0 < δ
  compact : IsCompact K
  sub : K ⊆ Ω
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)
  maps : ∀ t ∈ Ioo (-δ) δ, MapsTo (Φ t) Ω U
  start : ∀ u ∈ Ω, Φ 0 u = φ u
  fixed : ∀ t ∈ Ioo (-δ) δ, ∀ u ∈ Ω \ K, Φ t u = φ u

variable [MeasurableSpace E] [BorelSpace E]

/-- Bienergy `½ ∫_K ⟨τ, τ⟩ dvol` for an integrable density. The integral defaults to zero otherwise. -/
def bienergy (h : E → Bil E) (g : F → Bil F) (φ : E → F) (K : Set E) : ℝ :=
  ∫ u in K, 1 / 2 * g (φ u) (tensionOf h g φ u) (tensionOf h g φ u) * volDensity h u
    ∂(finBasis ℝ E).addHaar

/-- Critical point of the bienergy for variations with compact support. The metric `h` of the
domain is fixed. -/
def CriticalBienergy (h : E → Bil E) (g : F → Bil F) (U : Set F) (φ : E → F) (Ω : Set E) :
    Prop :=
  ∀ (K : Set E) (δ : ℝ) (Φ : ℝ → E → F), IsVariation φ Ω U K δ Φ →
    HasDerivAt (fun t => bienergy h g (Φ t) K) 0 0

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Criticality of the bienergy for compactly supported variations in charts.
This tests the immersion with the induced metric fixed. Only these local tests
are needed for the implication in Theorem 1.1. -/
def IsBiharmonicMap (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N,
    CriticalBienergy (induced (gN.coord e') (loc φ e e')) (gN.coord e') e'.target
      (loc φ e e') (dom φ e e')
end

end Biharmonic

namespace Biharmonic.Paper

/-- Theorem 2.3. Every holomorphic solution of the first-order, trace and second-order equations
with at least one index has locally constant k. -/
theorem ode
    (m : ℕ) (hm : 1 ≤ m) (c L : ℂ) (k : ℂ → ℂ) (l a : Fin m → ℂ → ℂ)
    (U : Set ℂ) (ho : IsOpen U) (z : ℂ) (hz : z ∈ U) (s : Solves m c L k l a U) :
    ∀ᶠ w in 𝓝 z, k w = k z := by
  sorry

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
  sorry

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
        tr ((shape g f ξ u).comp (shape g f ξ u)) = L) := by
  sorry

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
      ConstantMeanCurvature (E := E) gN φ) := by
  sorry

end Biharmonic.Paper

end
