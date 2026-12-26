-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

namespace Biharmonic.Inputs
variable (K : Type) [Field K] [Algebra ℂ K]

/-- Local Laurent calculus for a vector field D. Write D = v(z) d/dz.
The shift is max(0, 1 − ord v). The coefficient γ is that of z^(1−shift) in v.
Here bound r f means no pole of f of order greater than r. -/
structure LaurentData (D : Derivation ℂ K K) where
  bound : ℕ → K → Prop
  coeff : ℕ → K →ₗ[ℂ] ℂ
  shift : ℕ
  γ : ℂ
  nonzero : 0 < shift → γ ≠ 0
  unit : bound 0 1
  one : coeff 0 1 = 1
  lower : ∀ {r s x}, bound r x → r < s → coeff s x = 0
  mul : ∀ {r s x y}, bound r x → bound s y → bound (r + s) (x*y)
  product : ∀ {r s x y}, bound r x → bound s y →
    coeff (r + s) (x*y) = coeff r x * coeff s y
  diff : ∀ {r x}, bound r x → bound (r + shift) (D x)
  leading : ∀ {r x}, bound r x → coeff (r + shift) (D x) = -(r : ℂ) * γ * coeff r x
  common : ∀ S : Finset K, ∃ r : ℕ, (∀ x ∈ S, bound r x) ∧
    (0 < r → ∃ x ∈ S, coeff r x ≠ 0)
  hasOrder : ∀ x : K, ¬bound 0 x → ∃ r : ℕ, 0 < r ∧ bound r x ∧ coeff r x ≠ 0
  residue : K → ℂ
  res_lt : ∀ {r x}, bound r x → r < shift → residue x = 0
  res_eq : ∀ {x}, bound shift x → 0 < shift → residue x = coeff shift x / γ

/-- A family of local expansions large enough to detect every nonconstant function. -/
structure CurveData (D : Derivation ℂ K K) where
  Point : Type
  localData : Point → LaurentData K D
  pole : ∀ f : K, D f ≠ 0 → ∃ p, ¬(localData p).bound 0 f

end Biharmonic.Inputs
