-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Radial
public import Biharmonic.Bounded
public import Biharmonic.BlowUp
public import Biharmonic.EntireOrBoundary

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology

namespace Biharmonic

variable {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}

/-- Section 5.3, including the case where all limiting denominators are nonzero. -/
theorem FullSystem.bounded_of_decay (s : FullSystem c L k X (ball (p + e * R) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) :
    ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M := by
  refine Bounded.radial_bounded_of_tendsto hR he s hd
    (eventually_regular_radial s hR he hd) (radialJ X p e) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨C, _, hC⟩ := radialW_sub_one_bound s hR he hd hi
    exact ⟨C, hC.mono fun _ hh => hh.2⟩
  · intro i hi
    obtain ⟨C, _, hC⟩ := radial_norm_N_div_Y_le_inv_r s hR he hd hi
    exact ⟨C, hC⟩
  · exact fun _ hi => tendsto_radialW_zero s hR he hd hi
  · intro i hi
    obtain ⟨C, _, hC⟩ := radial_not_mem_J_N_div_Y_bound s hR he hd hi
      (show (0 : ℝ) < 1/2 by norm_num)
    exact ⟨C, hC⟩
  · intro r hr hint i hi
    obtain ⟨hy, _, hn, _⟩ := tendsto_radialTriple_of_integrableOn s hR he hd hr hint i
    have hne : radialYStar X p e i ≠ 0 := fun h => hi (mem_radialJ.mpr h)
    exact ⟨_, hn.div hy hne⟩

/-- The part of Theorem 2.3 preceding the holomorphic extension argument. -/
theorem ode_of_removal (lin : Inputs.LinearContinuation) (basis : Inputs.FundamentalBasis)
    (removal : ∀ m, 1 ≤ m → RemovalFromDecay m) :
    ODERigidity :=
  ode_of_decay_removal taylorAlternative lin (fun m _ => blow_up_decay basis m) removal

end Biharmonic
