-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Inputs.Curves
public import Biharmonic.CurveBridge.Laurent
public import Biharmonic.CurveBridge.Field
public import Biharmonic.CurveBridge.Local
public import Biharmonic.Place
public import Biharmonic.Trace.Conjugates
@[expose] public section
noncomputable section

namespace Biharmonic
open Laurent

theorem laurent_places : Rational.Places := by
  intro F _ _ _ g hg ha
  exact exists_laurent_place g hg ha

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
  (hd : Algebra.trdeg ℂ F ≤ 1) (D : Derivation ℂ F F) {g : F} (hg : D g ≠ 0)

/-- The Laurent expansion of the vector field in the parameter of an embedding. -/
def vector (g : F) (e : F →ₐ[ℂ] LS) := e (D g) * (der (e g))⁻¹

omit [Algebra.EssFiniteType ℂ F] in
theorem pole_unbounded {e : F →ₐ[ℂ] LS} {x : F} (hx : (e x).order < 0) :
    ¬ PoleBound e 0 x := by
  have hn : e x ≠ 0 := fun h => by simp [h] at hx
  intro hb
  exact left_ne_zero_of_mul_eq_one (From.inv hn).2 (hb _ (by simpa using hx))

/-- Every function with nonzero derivative has a pole in at least one of the
Laurent expansions. The coordinate used to distinguish it may depend on the function. -/
def curveData (hd : Algebra.trdeg ℂ F ≤ 1) (D : Derivation ℂ F F)
    {g : F} (hg : D g ≠ 0) : Inputs.CurveData F D where
  Point := F →ₐ[ℂ] LS
  localData e := localData e D (vector D g e)
    (mul_ne_zero ((map_ne_zero e).mpr hg) (inv_ne_zero (der_ne_zero _ D hg)))
    (expand_derivation e hd D hg)
  pole x hx := by
    obtain ⟨e, he⟩ := Rational.inf_place laurent_places hd (transcendental_of_ne D hx)
    exact ⟨e, pole_unbounded he⟩

/-- Write the dual form as `dg / Dg`. This makes its residue accessible to the
field trace without choosing compatible local parameters on the base. -/
theorem curve_residue (x : F) (e : F →ₐ[ℂ] LS) :
    ((curveData hd D hg).localData e).residue x = Rational.res e g (x / D g) := by
  change (e x * (vector D g e)⁻¹).coeff (-1) = _
  rw [Rational.res, vector, map_div₀, mul_inv, inv_inv, div_eq_mul_inv, mul_assoc]

end Biharmonic
