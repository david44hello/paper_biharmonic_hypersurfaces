-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Inputs.Published

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology

namespace Biharmonic

/-- Local constancy as in Theorem 2.3. -/
def ODERigidity : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (c L : ℂ) (k : ℂ → ℂ) (l a : Fin m → ℂ → ℂ)
    (U : Set ℂ), IsOpen U → ∀ z ∈ U, Solves m c L k l a U →
      ∀ᶠ w in 𝓝 z, k w = k z

structure Triple where
  y : ℂ → ℂ
  t : ℂ → ℂ
  n : ℂ → ℂ

/-- Linear differential equations of Section 2. -/
structure Triple.Linear (X : Triple) (c : ℂ) (k : ℂ → ℂ) (U : Set ℂ) : Prop where
  dy : ∀ z ∈ U, HasDerivAt X.y (X.t z) z
  dt : ∀ z ∈ U, HasDerivAt X.t (k z * X.n z - c * X.y z) z
  dn : ∀ z ∈ U, HasDerivAt X.n (-k z * X.t z) z

variable {m : ℕ}

def Regular (X : Fin m → Triple) (z : ℂ) : Prop := ∀ i, (X i).y z ≠ 0

/-- The trace equation (A) where the quotients are defined, with nontrivial denominators. -/
structure TraceSystem (c : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (U : Set ℂ) : Prop where
  holo : DifferentiableOn ℂ k U
  lin : ∀ i, (X i).Linear c k U
  nonzero : ∀ i, ∃ z ∈ U, (X i).y z ≠ 0
  trace : ∀ z ∈ U, Regular X z → 3 * k z = ∑ i, (X i).n z / (X i).y z

/-- Equations (A) and (B) of Section 2. -/
structure FullSystem (c L : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (U : Set ℂ) : Prop
    extends TraceSystem c k X U where
  second : ∀ z ∈ U, Regular X z →
    deriv (deriv k) z + deriv k z * (∑ i, (X i).t z / (X i).y z) =
      k z * (k z ^ 2 + (∑ i, (X i).n z ^ 2 / (X i).y z ^ 2) - L)

/-- Lemma 3.1 with arbitrary disc centre. -/
def CurvatureEstimate (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (c : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (z : ℂ) (r : ℝ),
    0 < r → TraceSystem c k X (ball z r) →
    ‖k z‖ ≤ C * (1 / r + Real.sqrt ‖c‖)

/-- The radial decay in Proposition 4.1. -/
def RadialDecay (k : ℂ → ℂ) (p e : ℂ) : Prop :=
  Tendsto (fun r : ℝ => (r : ℂ) * k (p + e * r)) (𝓝[>] 0) (𝓝 0)

/-- Extension across a boundary point p of an open set U. -/
def ExtendsAt (k : ℂ → ℂ) (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f p ∧ f =ᶠ[𝓝[U] p] k

end Biharmonic

namespace Biharmonic.Inputs

/-- Taylor series dichotomy for an arbitrary holomorphic germ. In the finite case
e points from a singular boundary point p towards the centre. -/
def TaylorAlternative : Prop :=
  ∀ (k : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ k z →
    (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ k =ᶠ[𝓝 z] g) ∨
    (∃ (R : ℝ) (p e : ℂ) (g : ℂ → ℂ), 0 < R ∧ ‖e‖ = 1 ∧ z = p + e * R ∧
      DifferentiableOn ℂ g (ball z R) ∧ k =ᶠ[𝓝 z] g ∧ ¬ ExtendsAt g (ball z R) p)

/-- Global continuation of local solutions of a holomorphic homogeneous linear system
on a convex domain. The coefficients are arbitrary and there are three unknowns. -/
def LinearContinuation : Prop :=
  ∀ (U : Set ℂ), IsOpen U → Convex ℝ U →
    ∀ (A : Fin 3 → Fin 3 → ℂ → ℂ), (∀ i j, DifferentiableOn ℂ (A i j) U) →
    ∀ (z : ℂ), z ∈ U → ∀ (f : Fin 3 → ℂ → ℂ),
      (∀ᶠ w in 𝓝 z, ∀ i, HasDerivAt (f i) (∑ j, A i j w * f j w) w) →
      ∃ F : Fin 3 → ℂ → ℂ, (∀ i, f i =ᶠ[𝓝 z] F i) ∧
        ∀ w ∈ U, ∀ i, HasDerivAt (F i) (∑ j, A i j w * F j w) w

open Matrix in
/-- Fundamental matrix theorem for linear differential equations and Liouville's
determinant formula in the trace-zero case. The coefficient matrix is three by three. -/
def FundamentalBasis : Prop :=
  ∀ (U : Set ℂ), IsOpen U → Convex ℝ U →
    ∀ (A : Fin 3 → Fin 3 → ℂ → ℂ), (∀ i j, DifferentiableOn ℂ (A i j) U) →
    (∀ w ∈ U, ∑ i, A i i w = 0) → ∀ z ∈ U,
    ∃ G : ℂ → Matrix (Fin 3) (Fin 3) ℂ, G z = 1 ∧ (∀ w ∈ U, (G w).det = 1) ∧
      (∀ j i w, w ∈ U → HasDerivAt (fun t => G t i j) (∑ r, A i r w * G w r j) w) ∧
      ∀ f : Fin 3 → ℂ → ℂ,
        (∀ i w, w ∈ U → HasDerivAt (f i) (∑ j, A i j w * f j w) w) →
        ∀ w ∈ U, G w *ᵥ (fun i => f i z) = (fun i => f i w)

end Biharmonic.Inputs
