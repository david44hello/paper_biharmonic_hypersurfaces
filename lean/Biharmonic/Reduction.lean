-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Lift
public import Biharmonic.Entire
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic

/-- Proposition 4.1 on a disc in the presence of a singular boundary point. -/
def BlowUpDecay (m : ℕ) : Prop :=
  ∀ (c L : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ),
    0 < R → ‖e‖ = 1 → FullSystem c L k X (ball (p + e * R) R) →
    ¬ ExtendsAt k (ball (p + e * R) R) p → RadialDecay k p e

/-- Section 5, the step from radial decay to holomorphic extension at the endpoint. -/
def RemovalFromDecay (m : ℕ) : Prop :=
  ∀ (c L : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ),
    0 < R → ‖e‖ = 1 → FullSystem c L k X (ball (p + e * R) R) →
    RadialDecay k p e → ExtendsAt k (ball (p + e * R) R) p

/-- Reduction of Theorem 2.3 to Lemma 3.1, Proposition 4.1 and removal of the singularity. -/
theorem ode_of_estimate_decay_removal
    (taylor : Inputs.TaylorAlternative) (lin : Inputs.LinearContinuation)
    (est : ∀ m, 1 ≤ m → CurvatureEstimate m)
    (decay : ∀ m, 1 ≤ m → BlowUpDecay m)
    (removal : ∀ m, 1 ≤ m → RemovalFromDecay m) : ODERigidity := by
  intro m hm c L k l a U ho z hz h
  rcases taylor k z (h.holo.analyticOnNhd ho z hz) with
    ⟨g, hg, he⟩ | ⟨R, p, e, g, hR, he, hz', hg, heq, hsing⟩
  · obtain ⟨X, hX⟩ := h.continue lin ho hz isOpen_univ convex_univ
      (mem_univ z) hg.differentiableOn he
    filter_upwards [he] with w hw
    exact hw.trans ((entire_constant (est m hm) hX.toTraceSystem w z).trans he.eq_of_nhds.symm)
  · obtain ⟨X, hX⟩ := h.continue lin ho hz isOpen_ball (convex_ball z R)
      (mem_ball_self hR) hg heq
    subst z
    have hlim := decay m hm c L g X p e R hR he hX hsing
    exact (hsing (removal m hm c L g X p e R hR he hX hlim)).elim

end Biharmonic
