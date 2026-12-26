-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Orbit.Defs

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Biharmonic.Orbit

variable {m : ℕ}

/-- Check of the definition of `P`: it vanishes along the solutions of Theorem 2.3. -/
theorem P_eq_zero_of_solves {c L : ℂ} {k : ℂ → ℂ} {l a : Fin m → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : Solves m c L k l a U) {z : ℂ} (hz : z ∈ U) :
    P c L (fun i => a i z) (fun i => l i z) = 0 := by
  have hk : ∀ w ∈ U, k w = kap (3⁻¹ : ℂ) (fun i => l i w) := by
    intro w hw
    rw [kap, h.trace w hw]; ring
  have hk1 : ∀ w ∈ U, HasDerivAt k (kap1 (3⁻¹ : ℂ) (fun i => a i w) (fun i => l i w)) w := by
    intro w hw
    have h1 : HasDerivAt (fun x => -(3⁻¹ : ℂ) * ∑ i, l i x)
        (-(3⁻¹ : ℂ) * ∑ i, (l i w - k w) * a i w) w :=
      (HasDerivAt.fun_sum fun i _ => h.dl i w hw).const_mul _
    rw [kap1, ← hk w hw]
    exact h1.congr_of_eventuallyEq (Filter.mem_of_superset (hU.mem_nhds hw) fun x hx => hk x hx)
  have hd : ∀ w ∈ U, deriv k w = -(3⁻¹ : ℂ) * ∑ i, (l i w - k w) * a i w := by
    intro w hw
    rw [(hk1 w hw).deriv, kap1, ← hk w hw]
  have hk1z : HasDerivAt k (deriv k z) z := (hk1 z hz).differentiableAt.hasDerivAt
  have hk2 : HasDerivAt (deriv k)
      (-(3⁻¹ : ℂ) * ∑ i, (((l i z - k z) * a i z - deriv k z) * a i z
        + (l i z - k z) * (a i z ^ 2 + k z * l i z + c))) z := by
    have h1 : HasDerivAt (fun x => -(3⁻¹ : ℂ) * ∑ i, (l i x - k x) * a i x) _ z :=
      (HasDerivAt.fun_sum fun i _ => ((h.dl i z hz).sub hk1z).mul (h.da i z hz)).const_mul _
    exact h1.congr_of_eventuallyEq (Filter.mem_of_superset (hU.mem_nhds hz) fun x hx => hd x hx)
  have huniq := hk2.unique (h.dd z hz)
  rw [P, defect, kap2, ← hk z hz, ← (hk1 z hz).deriv, huniq]
  ring

end Biharmonic.Orbit
