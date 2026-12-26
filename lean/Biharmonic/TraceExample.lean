-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology
namespace Biharmonic.Example

variable {m : ℕ} (P Q : Finset (Fin m))

def coeff : ℂ := -I * (P.card - (Q.card : ℂ)) / (P.card + (Q.card : ℂ) + 3)

def numL (i : Fin m) : ℂ :=
  (if i ∈ P then coeff P Q + I else 0) + (if i ∈ Q then coeff P Q - I else 0)

def numA (i : Fin m) : ℂ :=
  (if i ∈ P then -1 + I * coeff P Q else 0) + (if i ∈ Q then -1 - I * coeff P Q else 0)

theorem denom_ne : (P.card : ℂ) + Q.card + 3 ≠ 0 := by
  exact_mod_cast (show P.card + Q.card + 3 ≠ 0 by omega)

theorem coeff_ne (hne : P.card ≠ Q.card) : coeff P Q ≠ 0 :=
  div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (sub_ne_zero.mpr
    (by exact_mod_cast hne))) (denom_ne P Q)

theorem num_sum : ∑ i, numL P Q i = -3 * coeff P Q := by
  unfold numL
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold coeff
  field_simp [denom_ne P Q]
  ring

theorem num_eqs (hd : Disjoint P Q) (i : Fin m) :
    -numL P Q i = (numL P Q i - coeff P Q) * numA P Q i ∧
    -numA P Q i = numA P Q i ^ 2 + coeff P Q * numL P Q i := by
  by_cases hp : i ∈ P
  · have hq := Finset.disjoint_left.mp hd hp
    simp only [numL, numA, ite_eq_left hp, ite_eq_right hq, add_zero]
    constructor
    · linear_combination -(coeff P Q) * I_sq
    · linear_combination -(coeff P Q)^2 * I_sq
  · by_cases hq : i ∈ Q
    · simp only [numL, numA, ite_eq_left hq, ite_eq_right hp, zero_add]
      constructor
      · linear_combination -(coeff P Q) * I_sq
      · linear_combination -(coeff P Q)^2 * I_sq
    · simp [numL, numA, hp, hq]

theorem deriv_div (x : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℂ => x / t) (-x / z^2) z := by
  convert (hasDerivAt_const z x).div (hasDerivAt_id z) hz using 1 <;> simp [funext_iff]

/-- Remark 5.2. For any disjoint sets of indices of unequal cardinalities the
displayed functions solve the first-order equations with c = 0 and the trace
relation off zero. Their curvature is nowhere locally constant there. -/
theorem nonconstant (hd : Disjoint P Q) (hne : P.card ≠ Q.card) :
    let k := fun t : ℂ => coeff P Q / t
    let l := fun i t => numL P Q i / t
    let a := fun i t => numA P Q i / t
    ∀ z : ℂ, z ≠ 0 →
      (∀ i, HasDerivAt (l i) ((l i z - k z) * a i z) z) ∧
      (∀ i, HasDerivAt (a i) (a i z ^ 2 + k z * l i z) z) ∧
      (∑ i, l i z) = -3 * k z ∧ HasDerivAt k (-coeff P Q / z^2) z ∧
      ¬ (∀ᶠ w in 𝓝 z, k w = k z) := by
  intro k l a z hz
  have hk := deriv_div (coeff P Q) hz
  refine ⟨fun i => ?_, fun i => ?_, ?_, hk, ?_⟩
  · convert deriv_div (numL P Q i) hz using 1
    dsimp only [k, l, a]
    rw [(num_eqs P Q hd i).1]
    field_simp
  · convert deriv_div (numA P Q i) hz using 1
    dsimp only [k, l, a]
    rw [(num_eqs P Q hd i).2]
    field_simp
  · dsimp only [k, l]
    rw [← Finset.sum_div, num_sum, mul_div_assoc]
  · intro he
    have hc : HasDerivAt k 0 z := (hasDerivAt_const z (k z)).congr_of_eventuallyEq he
    exact div_ne_zero (neg_ne_zero.mpr (coeff_ne P Q hne)) (pow_ne_zero 2 hz) (hk.unique hc)

end Biharmonic.Example
