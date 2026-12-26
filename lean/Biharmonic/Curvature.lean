-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Reduction
public import Biharmonic.Estimate
public import Biharmonic.ConstantLimit
@[expose] public section
noncomputable section
open Set

namespace Biharmonic

/-- Lemma 3.1 on discs of arbitrary centre. -/
theorem curvature_estimate (m : ℕ) : CurvatureEstimate m :=
  curvatureEstimate_of_exp constant_limit_absurd

/-- Corollary 3.2 for entire solutions of the linear system with the trace relation. -/
theorem entire_trace_constant {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    (s : TraceSystem c k X univ) (z w : ℂ) : k z = k w :=
  entire_constant (curvature_estimate m) s z w

/-- Reduction of Theorem 2.3 to the two boundary steps. -/
theorem ode_of_decay_removal (taylor : Inputs.TaylorAlternative)
    (lin : Inputs.LinearContinuation)
    (decay : ∀ m, 1 ≤ m → BlowUpDecay m)
    (removal : ∀ m, 1 ≤ m → RemovalFromDecay m) : ODERigidity :=
  ode_of_estimate_decay_removal taylor lin (fun m _ => curvature_estimate m) decay removal

end Biharmonic
