-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section

/-!
# Partial fractions over the complex numbers

A rational function of a transcendental element is a linear combination of powers
of that element and negative powers of its translates. The induction by one linear
factor at a time keeps track only of the form needed for computing residues.
-/
namespace Biharmonic.Rational
open Polynomial IntermediateField

variable {F : Type} [Field F] [Algebra ℂ F] {g x y : F}

inductive Partial (g : F) : F → Prop where
  | poly (n : ℕ) : Partial g (g ^ n)
  | pole (a : ℂ) (n : ℕ) : Partial g (((g - algebraMap ℂ F a)⁻¹) ^ (n + 1))
  | add {x y : F} : Partial g x → Partial g y → Partial g (x + y)
  | scale (c : ℂ) {x : F} : Partial g x → Partial g (algebraMap ℂ F c * x)

theorem Partial.sub (hx : Partial g x) (hy : Partial g y) : Partial g (x - y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem sub_const_ne (hg : Transcendental ℂ g) (a : ℂ) : g - algebraMap ℂ F a ≠ 0 := by
  intro h
  exact hg ((sub_eq_zero.mp h).symm ▸ isAlgebraic_algebraMap (R := ℂ) (A := F) a)

theorem poly_div (hg : Transcendental ℂ g) (a : ℂ) (n : ℕ) :
    Partial g (g ^ n / (g - algebraMap ℂ F a)) := by
  induction n with
  | zero => simpa using (Partial.pole (g := g) a 0)
  | succ n ih =>
    have hn := sub_const_ne hg a
    rw [show g ^ (n+1) / (g - algebraMap ℂ F a) =
      g ^ n + algebraMap ℂ F a * (g ^ n / (g - algebraMap ℂ F a)) by field_simp; ring]
    exact (Partial.poly n).add (ih.scale a)

theorem pole_div (hg : Transcendental ℂ g) (a b : ℂ) (n : ℕ) :
    Partial g (((g - algebraMap ℂ F b)⁻¹) ^ n / (g - algebraMap ℂ F a)) := by
  by_cases he : b = a
  · subst b
    rw [div_eq_mul_inv, ← pow_succ]
    exact Partial.pole _ _
  induction n with
  | zero => simpa using (Partial.pole (g := g) a 0)
  | succ n ih =>
    have hb := sub_const_ne hg b
    have ha := sub_const_ne hg a
    have hn : algebraMap ℂ F b - algebraMap ℂ F a ≠ 0 := sub_ne_zero.mpr
      (fun eq => he ((algebraMap ℂ F).injective eq))
    have h := ((Partial.pole (g := g) b n).sub ih).scale (b-a)⁻¹
    rw [map_inv₀, map_sub] at h
    convert h using 1
    rw [pow_succ]
    field_simp
    ring

theorem Partial.div_linear (hg : Transcendental ℂ g) (hx : Partial g x) (a : ℂ) :
    Partial g (x / (g - algebraMap ℂ F a)) := by
  induction hx with
  | poly n => exact poly_div hg a n
  | pole b n => exact pole_div hg a b (n+1)
  | add _ _ ih jh => rw [add_div]; exact ih.add jh
  | scale c _ ih => rw [mul_div_assoc]; exact ih.scale c

theorem polynomial (g : F) (p : ℂ[X]) : Partial g (aeval g p) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [map_add]; exact ih.add jh
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (Partial.poly n).scale a

theorem div_factors (hg : Transcendental ℂ g) (hx : Partial g x) (s : Multiset ℂ) :
    Partial g (x / aeval g (s.map (fun a => X - C a)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using hx
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
      mul_comm, div_mul_eq_div_div]
    exact ih.div_linear hg a

theorem fractions (hg : Transcendental ℂ g) (hx : x ∈ ℂ⟮g⟯) : Partial g x := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff ℂ x).mp hx
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits q)
  rw [hs, map_mul, aeval_C, div_mul_eq_div_div]
  apply div_factors hg
  rw [div_eq_inv_mul, ← map_inv₀]
  exact (polynomial g p).scale _

end Biharmonic.Rational
