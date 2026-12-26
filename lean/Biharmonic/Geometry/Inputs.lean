-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Sphere

@[expose] public section
noncomputable section
open Set Module
open scoped ContDiff

namespace Biharmonic

/-- First variation of the bienergy (G. Y. Jiang 1986, cited in the paper): a smooth map between
Riemannian manifolds, here in coordinates, is a critical point of the bienergy if and only
if its bitension field vanishes. -/
def JiangFirstVariation (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] : Prop :=
  ∀ (h : E → Bil E) (g : F → Bil F) (Ω : Set E) (U : Set F) (φ : E → F),
    IsOpen Ω → IsOpen U → MetricOn h Ω → MetricOn g U →
    (∀ u ∈ Ω, ∀ X, X ≠ 0 → 0 < h u X X) →
    (∀ v ∈ U, ∀ X, X ≠ 0 → 0 < g v X X) →
    MapsTo φ Ω U → ContDiffOn ℝ ∞ φ Ω →
      (CriticalBienergy h g U φ Ω ↔ ∀ u ∈ Ω, bitensionOf h g φ u = 0)

end Biharmonic
