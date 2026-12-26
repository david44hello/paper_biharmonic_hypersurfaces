-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology

namespace Biharmonic

abbrev Block (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- The first two equations of Lemma 2.2, also valid in Remark 5.2. -/
structure TracePath (m : ℕ) (ε ε₀ c : ℂ) (k : ℝ → ℂ)
    (B W : ℝ → Block m) : Prop where
  normal : ε ^ 2 = 1
  tangent : ε₀ ^ 2 = 1
  commute : Commute (B 0) (W 0)
  tr : ∀ᶠ t in 𝓝 (0 : ℝ), (B t).trace = -3 * k t
  dk : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ k t
  dB : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt B ((B t - k t • (1 : Block m)) * W t) t
  dW : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt W
    (W t ^ 2 + ε₀ • (c • (1 : Block m) + (ε * k t) • B t)) t

/-- Equations of Lemma 2.2 for the complementary block in a parallel frame.
The signs of the normal and the unit tangent are ε and ε₀. -/
structure MatrixPath (m : ℕ) (ε ε₀ c L : ℂ) (k : ℝ → ℂ)
    (B W : ℝ → Block m) : Prop extends TracePath m ε ε₀ c k B W where
  dd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (deriv k)
    (deriv k t * (W t).trace + ε₀ * k t * (ε * (k t ^ 2 + (B t ^ 2).trace) - L)) t

def NoMatrixPath : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (ε ε₀ c L : ℂ) (k : ℝ → ℂ) (B W : ℝ → Block m),
    MatrixPath m ε ε₀ c L k B W → deriv k 0 = 0

end Biharmonic
