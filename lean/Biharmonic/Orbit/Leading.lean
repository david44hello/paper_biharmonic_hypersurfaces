-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Orbit.Defs

@[expose] public section
noncomputable section

open Finset

namespace Biharmonic.Orbit

variable {m : ℕ}

/-! ### Homogeneity of `P` and its cubic part -/

section Scale

variable {R : Type*} [CommRing R]

theorem kap_scale (θ y : R) (l : Fin m → R) :
    kap θ (fun i => y * l i) = y * kap θ l := by
  simp only [kap, ← mul_sum]; ring

theorem kap1_scale (θ y : R) (a l : Fin m → R) :
    kap1 θ (fun i => y * a i) (fun i => y * l i) = y ^ 2 * kap1 θ a l := by
  simp only [kap1, kap_scale]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem kap2_scale (θ y c : R) (a l : Fin m → R) :
    kap2 θ (y ^ 2 * c) (fun i => y * a i) (fun i => y * l i) = y ^ 3 * kap2 θ c a l := by
  simp only [kap2, kap_scale, kap1_scale]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- `P` is homogeneous of degree three if `c` and `Λ` have degree two. -/
theorem defect_scale (θ y c L : R) (a l : Fin m → R) :
    defect θ (y ^ 2 * c) (y ^ 2 * L) (fun i => y * a i) (fun i => y * l i)
      = y ^ 3 * defect θ c L a l := by
  have h1 : ∑ i, y * a i = y * ∑ i, a i := (mul_sum _ _ _).symm
  have h2 : ∑ i, (y * l i) ^ 2 = y ^ 2 * ∑ i, l i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [defect, kap_scale, kap1_scale, kap2_scale, h1, h2]
  ring

end Scale

/-- The function `P` is continuous in all its arguments. -/
theorem continuousAt_defect {s₀ : ℂ} (θ : ℂ) {c L : ℂ → ℂ} {a l : ℂ → Fin m → ℂ}
    (hc : ContinuousAt c s₀) (hL : ContinuousAt L s₀)
    (ha : ∀ i, ContinuousAt (fun s => a s i) s₀) (hl : ∀ i, ContinuousAt (fun s => l s i) s₀) :
    ContinuousAt (fun s => defect θ (c s) (L s) (a s) (l s)) s₀ := by
  unfold defect kap2 kap1 kap
  fun_prop

section Cubic

theorem sum_indicator (S : Finset (Fin m)) (f : ℂ → ℂ → ℂ) (hf : f 0 0 = 0) (t n : ℂ) :
    ∑ i, f (if i ∈ S then t else 0) (if i ∈ S then n else 0) = (S.card : ℂ) * f t n := by
  have h : ∀ i, f (if i ∈ S then t else 0) (if i ∈ S then n else 0)
      = if i ∈ S then f t n else 0 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, hf]
  simp [h]

/-- The cubic part of `P` at a point where `q` pairs are equal to `(t, n)` and the others vanish. -/
theorem defect_cubic (S : Finset (Fin m)) (t n : ℂ) :
    defect (3⁻¹ : ℂ) 0 0 (fun i => if i ∈ S then t else 0) (fun i => if i ∈ S then n else 0)
      = -((S.card : ℂ) * n / 3) * ((1 + S.card / 3) * (2 - 2 * S.card / 3) * t ^ 2
          - (2 * S.card / 3) * (2 + S.card / 3) * n ^ 2) := by
  set q : ℂ := (S.card : ℂ) with hq
  have h0 : kap (3⁻¹ : ℂ) (fun i => if i ∈ S then n else 0) = -(q * n) / 3 := by
    rw [kap, sum_indicator S (fun _ y => y) rfl t n]; ring
  have h1 : kap1 (3⁻¹ : ℂ) (fun i => if i ∈ S then t else 0) (fun i => if i ∈ S then n else 0)
      = -(q / 3) * ((n + q * n / 3) * t) := by
    rw [kap1, h0, sum_indicator S (fun x y => (y - -(q * n) / 3) * x) (by simp) t n]; ring
  have h2 : kap2 (3⁻¹ : ℂ) 0 (fun i => if i ∈ S then t else 0) (fun i => if i ∈ S then n else 0)
      = -(q / 3) * (((n + q * n / 3) * t + (q / 3) * ((n + q * n / 3) * t)) * t
          + (n + q * n / 3) * (t ^ 2 - q * n ^ 2 / 3)) := by
    rw [kap2, h0, h1]
    have e : ∑ i, (if i ∈ S then
        (((n - -(q * n) / 3) * t - -(q / 3) * ((n + q * n / 3) * t)) * t
          + (n - -(q * n) / 3) * (t ^ 2 + -(q * n) / 3 * n + 0)) else 0)
        = q * (((n - -(q * n) / 3) * t - -(q / 3) * ((n + q * n / 3) * t)) * t
          + (n - -(q * n) / 3) * (t ^ 2 + -(q * n) / 3 * n + 0)) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have e' : ∀ i, (((if i ∈ S then n else 0) - -(q * n) / 3) * (if i ∈ S then t else 0)
          - -(q / 3) * ((n + q * n / 3) * t)) * (if i ∈ S then t else 0)
          + ((if i ∈ S then n else 0) - -(q * n) / 3) *
            ((if i ∈ S then t else 0) ^ 2 + -(q * n) / 3 * (if i ∈ S then n else 0) + 0)
        = if i ∈ S then
        (((n - -(q * n) / 3) * t - -(q / 3) * ((n + q * n / 3) * t)) * t
          + (n - -(q * n) / 3) * (t ^ 2 + -(q * n) / 3 * n + 0)) else 0 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [sum_congr rfl fun i _ => e' i, e]
    ring
  have h3 : ∑ i, (if i ∈ S then t else 0) = q * t := sum_indicator S (fun x _ => x) rfl t n
  have h4 : ∑ i, (if i ∈ S then n else 0) ^ 2 = q * n ^ 2 :=
    sum_indicator S (fun _ y => y ^ 2) (by simp) t n
  rw [defect, h0, h1, h2, h3, h4]
  ring

/-- The leading coefficient in the case `g ≠ 0`. -/
theorem defect_cubic_ne_zero_of_zero {S : Finset (Fin m)} (hS : S.Nonempty) {n : ℂ} (hn : n ≠ 0) :
    defect (3⁻¹ : ℂ) 0 0 (fun i => if i ∈ S then 0 else 0) (fun i => if i ∈ S then n else 0)
      ≠ 0 := by
  have hq : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hq6 : (S.card : ℂ) + 6 ≠ 0 := by exact_mod_cast (by omega : S.card + 6 ≠ 0)
  rw [defect_cubic]
  have : -((S.card : ℂ) * n / 3) * ((1 + S.card / 3) * (2 - 2 * S.card / 3) * 0 ^ 2
          - (2 * S.card / 3) * (2 + S.card / 3) * n ^ 2)
      = 2 / 27 * (S.card : ℂ) ^ 2 * n ^ 3 * (S.card + 6) := by ring
  rw [this]
  positivity

/-- The leading coefficient in the case `g = 0`, for both signs of `j = ±i`. -/
theorem defect_cubic_ne_zero_of_null {S : Finset (Fin m)} (hS : S.Nonempty) {t j : ℂ}
    (ht : t ≠ 0) (hj : j ^ 2 = -1) :
    defect (3⁻¹ : ℂ) 0 0 (fun i => if i ∈ S then t else 0) (fun i => if i ∈ S then j * t else 0)
      ≠ 0 := by
  have hq : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hq3 : 2 * (S.card : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * S.card + 3 ≠ 0)
  have hj0 : j ≠ 0 := by rintro rfl; norm_num at hj
  rw [defect_cubic]
  have : -((S.card : ℂ) * (j * t) / 3) * ((1 + S.card / 3) * (2 - 2 * S.card / 3) * t ^ 2
          - (2 * S.card / 3) * (2 + S.card / 3) * (j * t) ^ 2)
      = -(2 / 9) * (S.card : ℂ) * j * t ^ 3 * (2 * S.card + 3) := by
    rw [mul_pow j t 2, hj]; ring
  rw [this]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq) hj0) ?_) hq3
  exact pow_ne_zero _ ht

end Cubic

end Biharmonic.Orbit
