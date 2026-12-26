-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
variable {m : ℕ} {U : Set ℂ} {k : ℂ → ℂ} {c L : ℂ} {l a : Fin m → ℂ → ℂ}
  {z : ℂ}

theorem Solves.first_trace (h : Solves m c L k l a U) (ho : IsOpen U) (hz : z ∈ U) :
    ∑ i, (l i z - k z) * a i z = -3 * deriv k z := by
  have he : (fun w => ∑ i, l i w) =ᶠ[𝓝 z] fun w => -3 * k w :=
    (ho.eventually_mem hz).mono (fun w hw => h.trace w hw)
  have hd := (h.holo.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hs : HasDerivAt (fun w => ∑ i, l i w) (∑ i, (l i z - k z) * a i z) z :=
    HasDerivAt.fun_sum (fun i _ => h.dl i z hz)
  exact hs.unique ((hd.const_mul (-3)).congr_of_eventuallyEq he)

theorem Solves.second_trace (h : Solves m c L k l a U) (ho : IsOpen U) (hz : z ∈ U) :
    (∑ i, (((l i z - k z) * a i z - deriv k z) * a i z +
      (l i z - k z) * (a i z ^ 2 + k z * l i z + c))) =
    -3 * deriv (deriv k) z := by
  have he : (fun w => ∑ i, (l i w - k w) * a i w) =ᶠ[𝓝 z] fun w => -3 * deriv k w :=
    (ho.eventually_mem hz).mono (fun _ hw => h.first_trace ho hw)
  have hd := (h.holo.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i w => (l i w - k w) * a i w)
    (A' := fun i => ((l i z - k z) * a i z - deriv k z) * a i z +
      (l i z - k z) * (a i z ^ 2 + k z * l i z + c))
    (fun i _ => ((h.dl i z hz).sub hd).mul (h.da i z hz))
  exact hs.unique (((h.dd z hz).differentiableAt.hasDerivAt.const_mul (-3)).congr_of_eventuallyEq he)

theorem euler_algebra (a l : Fin m → ℂ) (k d dd c L r : ℂ)
    (ht : ∑ i, l i = -3 * k)
    (hd : ∑ i, (l i - k) * a i = -3 * d)
    (hdd : (∑ i, (((l i - k) * a i - d) * a i +
      (l i - k) * (a i ^ 2 + k * l i + c))) = -3 * dd)
    (hb : dd = d * (∑ i, a i) + k * (k ^ 2 + (∑ i, l i ^ 2) - L)) :
    2 * r ^ 2 * dd + ((∑ i, -r * a i) + 6) * r * d +
      (3 + 2 * (∑ i, -r * a i) - (∑ i, (-r * a i) ^ 2) + r ^ 2 * k ^ 2 -
        (((m : ℂ) + 3) * c - L) / 2 * r ^ 2) * k =
      ∑ i, (-r * a i - 1) ^ 2 * (-l i) := by
  have hs : (∑ i, (((l i - k) * a i - d) * a i +
        (l i - k) * (a i ^ 2 + k * l i + c))) =
      2 * (∑ i, l i * a i ^ 2) - 2 * k * (∑ i, a i ^ 2) - d * (∑ i, a i) +
      k * (∑ i, l i ^ 2) + (c - k ^ 2) * (∑ i, l i) - (m : ℂ) * (k * c) := by
    have hmc : (m : ℂ) * (k * c) = ∑ _i : Fin m, k * c := by simp
    rw [hmc]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hr : (∑ i, (-r * a i - 1) ^ 2 * (-l i)) =
      -(r ^ 2 * (∑ i, l i * a i ^ 2)) - 2 * r * (∑ i, l i * a i) - ∑ i, l i := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, ht] at hdd
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd
  rw [hr, ht]
  simp only [mul_pow, neg_sq, ← Finset.mul_sum]
  linear_combination r ^ 2 / 2 * hdd + r ^ 2 / 2 * hb + 2 * r * hd

/-- The exact Euler identity (5.6), in Riccati coordinates with wᵢ = −r aᵢ. -/
theorem Solves.euler (h : Solves m c L k l a U) (ho : IsOpen U) (hz : z ∈ U)
    (r : ℂ) :
    2 * r ^ 2 * deriv (deriv k) z + ((∑ i, -r * a i z) + 6) * r * deriv k z +
      (3 + 2 * (∑ i, -r * a i z) - (∑ i, (-r * a i z) ^ 2) + r ^ 2 * k z ^ 2 -
        (((m : ℂ) + 3) * c - L) / 2 * r ^ 2) * k z =
      ∑ i, (-r * a i z - 1) ^ 2 * (-l i z) :=
  euler_algebra (fun i => a i z) (fun i => l i z) (k z) (deriv k z)
    (deriv (deriv k) z) c L r (h.trace z hz) (h.first_trace ho hz)
    (h.second_trace ho hz) (h.dd z hz).deriv

end Biharmonic
