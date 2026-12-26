-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.CurveBridge.Laurent
@[expose] public section
noncomputable section

namespace Biharmonic.Laurent
open HahnSeries

abbrev LS := LaurentSeries ℂ

theorem coeff_scalar_mul (c : ℂ) (x : LS) (n : ℤ) :
    (algebraMap ℂ LS c * x).coeff n = c * x.coeff n := by
  rw [algebraMap_eq, C_apply, coeff_single_mul, sub_zero]

theorem coeff_der (x : LS) : (der x).coeff (-1) = 0 := by
  rw [der_coeff]; norm_num

theorem der_pow_succ (x : LS) (n : ℕ) :
    der (x ^ (n+1)) = (algebraMap ℂ LS (n+1)) * (x^n * der x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1), der_mul, ih, pow_succ]
    push_cast
    ring

theorem res_pow (x : LS) (n : ℕ) : (x ^ n * der x).coeff (-1) = 0 := by
  have he := coeff_der (x ^ (n+1))
  rw [der_pow_succ, coeff_scalar_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem der_inv {x : LS} (hx : x ≠ 0) : der x⁻¹ = -(x⁻¹ ^ 2 * der x) := by
  have he := der_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, show der 1 = 0 by simpa using der_const 1] at he
  have hr : x * der x⁻¹ = -(x⁻¹ * der x) := eq_neg_of_add_eq_zero_left he.symm
  calc
    _ = x⁻¹ * (x * der x⁻¹) := (inv_mul_cancel_left₀ hx _).symm
    _ = _ := by rw [hr]; ring

theorem res_pole {x : LS} (hx : x ≠ 0) (n : ℕ) :
    (x⁻¹ ^ (n+1+1) * der x).coeff (-1) = 0 := by
  have he := res_pow x⁻¹ n
  have hr : x⁻¹ ^ n * der x⁻¹ = -(x⁻¹ ^ (n+1+1) * der x) := by
    rw [der_inv hx, pow_succ, pow_succ]
    ring
  rw [hr, coeff_neg, neg_eq_zero] at he
  exact he

/-- The residue of a logarithmic derivative is the order. -/
theorem res_log {x : LS} (hx : x ≠ 0) : (x⁻¹ * der x).coeff (-1) = (x.order : ℂ) := by
  have hm := (From.inv hx).1.coeff_mul (from_order x).der
  rw [show -x.order + (x.order - 1) = -1 by ring, der_coeff, sub_add_cancel] at hm
  rw [hm]
  push_cast
  linear_combination x.order * (From.inv hx).2

theorem order_from {x : LS} {n : ℤ} (hx : From n x) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have hx0 : x ≠ 0 := by intro h; rw [h, coeff_zero] at hn; exact hn rfl
  apply le_antisymm (order_le_of_coeff_ne_zero hn)
  exact le_of_not_gt fun h => (left_ne_zero_of_mul_eq_one (From.inv hx0).2) (hx _ h)

theorem order_pole_sub (x : LS) (hx : x.order < 0) (c : ℂ) :
    (x - algebraMap ℂ LS c).order = x.order := by
  have hn : x ≠ 0 := by intro he; simp [he] at hx
  apply order_from
  · intro j hj
    rw [coeff_sub, from_order x _ hj, algebraMap_eq, C_apply, coeff_single,
      ite_eq_right (hj.trans hx).ne, sub_zero]
  · rw [coeff_sub, algebraMap_eq, C_apply, coeff_single, ite_eq_right hx.ne, sub_zero]
    exact left_ne_zero_of_mul_eq_one (From.inv hn).2

theorem order_regular_sub {x : LS} {a : ℂ} (hx : 0 < (x - algebraMap ℂ LS a).order)
    {b : ℂ} (hne : a ≠ b) : (x - algebraMap ℂ LS b).order = 0 := by
  have he : x - algebraMap ℂ LS b = x - algebraMap ℂ LS a + algebraMap ℂ LS (a-b) := by
    rw [map_sub]; ring
  rw [he]
  apply order_from
  · intro j hj
    rw [coeff_add, from_order _ _ (hj.trans hx), algebraMap_eq, C_apply, coeff_single,
      ite_eq_right hj.ne, add_zero]
  · rw [coeff_add, from_order _ _ hx, algebraMap_eq, C_apply, coeff_single,
      ite_eq_left rfl, zero_add]
    exact sub_ne_zero.mpr hne

end Biharmonic.Laurent
