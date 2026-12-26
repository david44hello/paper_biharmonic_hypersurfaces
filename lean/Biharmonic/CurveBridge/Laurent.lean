-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Inputs.Curves
@[expose] public section
noncomputable section
open HahnSeries

namespace Biharmonic.Laurent

/-- The formal derivative `d/dz`. -/
abbrev der (x : LaurentSeries ℂ) : LaurentSeries ℂ := LaurentSeries.derivative ℂ x

theorem der_coeff (x : LaurentSeries ℂ) (n : ℤ) :
    (der x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [der]

/-- The Euler operator `z d/dz` multiplies the coefficient of `z^n` by `n`. -/
theorem euler_coeff (x : LaurentSeries ℂ) (n : ℤ) :
    (single 1 1 * der x).coeff n = (n : ℂ) * x.coeff n := by
  rw [coeff_single_mul, der_coeff]
  simp

theorem euler_support (x : LaurentSeries ℂ) : (single 1 1 * der x).support ⊆ x.support := by
  intro n hn hx
  exact hn (by rw [euler_coeff, hx, mul_zero])

theorem euler_mul (x y : LaurentSeries ℂ) :
    single 1 1 * der (x * y) = x * (single 1 1 * der y) + y * (single 1 1 * der x) := by
  ext n
  rw [euler_coeff, coeff_add, mul_comm y, coeff_mul_left' x.isPWO_support (euler_support x),
    coeff_mul_right' y.isPWO_support (euler_support y), coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs : ij.1 + ij.2 = n := by simp at hij; exact hij.2.2
  rw [euler_coeff, euler_coeff, ← hs]
  push_cast
  ring

/-- Leibniz rule for the formal derivative of Laurent series. -/
theorem der_mul (x y : LaurentSeries ℂ) : der (x * y) = x * der y + y * der x := by
  have h0 : (single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  apply mul_left_cancel₀ h0
  rw [euler_mul]
  ring

/-- The structure map of the algebra of Laurent series sends `c` to the constant series `c`. -/
theorem algebraMap_eq (c : ℂ) : algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c :=
  LaurentSeries.algebraMap_apply ℂ c

theorem der_const (c : ℂ) : der (HahnSeries.C c) = 0 := by
  ext n
  rw [der_coeff, coeff_zero, C_apply, coeff_single]
  split_ifs with h
  · have hc : (n : ℂ) + 1 = 0 := by exact_mod_cast h
    rw [hc, zero_mul]
  · rw [mul_zero]

/-- Only constants have derivative zero. -/
theorem eq_const_of_der_eq_zero {x : LaurentSeries ℂ} (hx : der x = 0) :
    x = HahnSeries.C (x.coeff 0) := by
  ext n
  have hn := euler_coeff x n
  rw [hx, mul_zero, coeff_zero] at hn
  by_cases h0 : n = 0
  · subst h0; simp
  · have hc : (n : ℂ) ≠ 0 := by exact_mod_cast h0
    simp [(mul_eq_zero.mp hn.symm).resolve_left hc, h0]

/-- `x` has no terms below `z^n`. -/
def From (n : ℤ) (x : LaurentSeries ℂ) : Prop := ∀ j < n, x.coeff j = 0

theorem From.mono {i j : ℤ} {x : LaurentSeries ℂ} (hx : From j x) (hij : i ≤ j) : From i x :=
  fun n hn => hx n (hn.trans_le hij)

theorem from_order (x : LaurentSeries ℂ) : From x.order x :=
  fun _ hj => coeff_eq_zero_of_lt_order hj

theorem From.mul {i j : ℤ} {x y : LaurentSeries ℂ} (hx : From i x) (hy : From j y) :
    From (i + j) (x * y) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hs : ij.1 + ij.2 = n := by simp at hij; exact hij.2.2
  by_cases h1 : ij.1 < i
  · rw [hx _ h1, zero_mul]
  · rw [hy _ (by omega), mul_zero]

/-- The lowest coefficient of a product. -/
theorem From.coeff_mul {i j : ℤ} {x y : LaurentSeries ℂ} (hx : From i x) (hy : From j y) :
    (x * y).coeff (i + j) = x.coeff i * y.coeff j := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_single (i, j)
  · intro ij hij hne
    have hs : ij.1 + ij.2 = i + j := by simp at hij; exact hij.2.2
    by_cases h1 : ij.1 < i
    · rw [hx _ h1, zero_mul]
    · refine mul_eq_zero_of_right _ (hy _ ?_)
      by_contra h2
      exact hne (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  · intro hij
    by_contra hne
    exact hij (by simp [left_ne_zero_of_mul hne, right_ne_zero_of_mul hne])

theorem From.der {i : ℤ} {x : LaurentSeries ℂ} (hx : From i x) : From (i - 1) (der x) := by
  intro n hn
  rw [der_coeff, hx _ (by omega), mul_zero]

theorem From.inv {v : LaurentSeries ℂ} (hv : v ≠ 0) :
    From (-v.order) v⁻¹ ∧ v.coeff v.order * v⁻¹.coeff (-v.order) = 1 := by
  have h1 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  have ho : v⁻¹.order = -v.order := by
    have := HahnSeries.order_mul hv (inv_ne_zero hv)
    rw [h1, HahnSeries.order_one] at this
    omega
  have hf : From (-v.order) v⁻¹ := ho ▸ from_order v⁻¹
  refine ⟨hf, ?_⟩
  rw [← (from_order v).coeff_mul hf, h1, add_neg_cancel]
  simp

end Biharmonic.Laurent
