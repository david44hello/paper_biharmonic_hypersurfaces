-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.CurveBridge.Laurent
@[expose] public section
noncomputable section

namespace Biharmonic.Laurent

section Algebraic
variable {k K M : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [AddCommGroup M]
  [Module K M] [Module k M]

/-- The constants of a derivation form an intermediate field. -/
def constants (E : Derivation k K M) : IntermediateField k K where
  carrier := {x | E x = 0}
  zero_mem' := E.map_zero
  one_mem' := E.map_one_eq_zero
  add_mem' {x y} hx hy := by
    change E (x + y) = 0
    rw [E.map_add, show E x = 0 from hx, show E y = 0 from hy, add_zero]
  mul_mem' {x y} hx hy := by
    change E (x * y) = 0
    rw [E.leibniz, show E x = 0 from hx, show E y = 0 from hy, smul_zero, smul_zero, add_zero]
  algebraMap_mem' c := E.map_algebraMap c
  inv_mem' x hx := by
    change E x⁻¹ = 0
    rw [E.leibniz_inv, show E x = 0 from hx, smul_zero]

/-- An element algebraic over the constants of a derivation is a constant (characteristic zero). -/
theorem eq_zero_of_algebraic (E : Derivation k K M) {x : K}
    (hx : IsAlgebraic (constants E) x) : E x = 0 := by
  let E' : Derivation (constants E) K M := Derivation.mk'
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun a y => by
        change E ((a : K) * y) = (a : K) • E y
        rw [E.leibniz, show E (a : K) = 0 from a.2, smul_zero, add_zero] }
    E.leibniz
  have hint : IsIntegral (constants E) x := hx.isIntegral
  have h0 : E' (Polynomial.aeval x (minpoly (constants E) x)) = 0 := by
    rw [minpoly.aeval, map_zero]
  rw [E'.map_aeval] at h0
  exact (smul_eq_zero.mp h0).resolve_left
    ((minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))

/-- A derivation that vanishes at `g` vanishes on the algebraic closure of `k(g)`. -/
theorem eq_zero_of_adjoin (E : Derivation k K M) {g x : K} (hg : E g = 0)
    (hx : IsAlgebraic (Algebra.adjoin k {g}) x) : E x = 0 := by
  apply eq_zero_of_algebraic E
  have hle : Algebra.adjoin k {g} ≤ (constants E).toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hg)
  exact hx.tower_top_of_subalgebra_le hle

theorem transcendental_of_ne (E : Derivation k K M) {g : K} (hg : E g ≠ 0) :
    Transcendental k g := fun h =>
  hg (eq_zero_of_algebraic E (h.extendScalars (algebraMap k (constants E)).injective))

/-- In transcendence degree at most one, every element is algebraic over `k(g)` if some
derivation does not vanish at `g`. -/
theorem algebraic_of_ne {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (hdeg : Algebra.trdeg k K ≤ 1) (D : Derivation k K K) {g : K} (hg : D g ≠ 0) (x : K) :
    IsAlgebraic (Algebra.adjoin k {g}) x := by
  have hi : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_of_ne D hg)
  have hb := (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hdeg)).isAlgebraic
  rw [Set.range_const] at hb
  exact hb.isAlgebraic x

end Algebraic

variable {K : Type} [Field K] [Algebra ℂ K] (e : K →ₐ[ℂ] LaurentSeries ℂ)

/-- The derivative of the expansion of a nonconstant function is not zero. -/
theorem der_ne_zero (D : Derivation ℂ K K) {g : K} (hg : D g ≠ 0) : der (e g) ≠ 0 := by
  intro h0
  have hc := eq_const_of_der_eq_zero h0
  rw [← algebraMap_eq, ← e.commutes] at hc
  rw [e.toRingHom.injective hc, D.map_algebraMap] at hg
  exact hg rfl

/-- In transcendence degree one, a derivation is given in a local coordinate by a vector field
`v d/dz`. Here `v = D(g) / (dg/dz)` for any `g` with `D g ≠ 0`. -/
theorem expand_derivation (hdeg : Algebra.trdeg ℂ K ≤ 1) (D : Derivation ℂ K K) {g : K}
    (hg : D g ≠ 0) (f : K) : e (D f) = e (D g) * (der (e g))⁻¹ * der (e f) := by
  let _ : Algebra K (LaurentSeries ℂ) := e.toRingHom.toAlgebra
  let _ : Module ℂ (LaurentSeries ℂ) := Module.compHom _ (algebraMap ℂ K)
  let v := e (D g) * (der (e g))⁻¹
  have leib (a b : K) : e (D (a * b)) - v * der (e (a * b)) =
      e a * (e (D b) - v * der (e b)) + e b * (e (D a) - v * der (e a)) := by
    rw [D.leibniz, map_mul e a b, der_mul, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    ring
  let E : Derivation ℂ K (LaurentSeries ℂ) := Derivation.mk'
    { toFun := fun a => e (D a) - v * der (e a)
      map_add' := fun a b => by
        simp only [map_add, mul_add]
        ring
      map_smul' := fun c a => by
        change e (D (c • a)) - v * der (e (c • a)) =
          e (algebraMap ℂ K c) * (e (D a) - v * der (e a))
        rw [Algebra.smul_def, leib, D.map_algebraMap, e.commutes, algebraMap_eq, der_const,
          map_zero, mul_zero, sub_zero, mul_zero, add_zero] }
    leib
  have hE (x : K) : E x = e (D x) - v * der (e x) := rfl
  have h0 : E g = 0 := by
    rw [hE, sub_eq_zero]
    exact (inv_mul_cancel_right₀ (der_ne_zero e D hg) _).symm
  exact sub_eq_zero.mp ((hE f).symm.trans
    (eq_zero_of_adjoin E h0 (algebraic_of_ne hdeg D hg f)))

end Biharmonic.Laurent
