-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section

open Filter Topology

namespace Biharmonic

/-- Classical Briot–Bouquet analytic existence theorem for singular first-order complex
differential systems `z • u'(z) = 𝓕 (z, u z)` at `z = 0`:
if `E` is a finite-dimensional complex normed space, `𝓕 : ℂ × E → E` is analytic at `(0, u₀)`
with `𝓕 (0, u₀) = 0`, and for every positive integer `n ≥ 1` the operator
`(n : ℂ) • id - D₂ 𝓕 (0, u₀)` is injective (equivalently, no positive integer is an eigenvalue
of `D₂ 𝓕 (0, u₀)`), then there exists an analytic function `u : ℂ → E` at `0` with `u 0 = u₀`
solving `z • deriv u z = 𝓕 (z, u z)` near `0`. -/
def BriotBouquetExistence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (𝓕 : ℂ × E → E) (u₀ : E),
    AnalyticAt ℂ 𝓕 (0, u₀) →
    𝓕 (0, u₀) = 0 →
    (∀ n : ℕ, 1 ≤ n →
      Function.Injective
        ((n : ℂ) • ContinuousLinearMap.id ℂ E - fderiv ℂ (fun u => 𝓕 (0, u)) u₀)) →
    ∃ u : ℂ → E, AnalyticAt ℂ u 0 ∧ u 0 = u₀ ∧
      ∀ᶠ z : ℂ in 𝓝 0, z • deriv u z = 𝓕 (z, u z)

end Biharmonic
