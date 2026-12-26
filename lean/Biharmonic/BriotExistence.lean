-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Removal.Inputs
public import Biharmonic.BriotExistence.BlowUp

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace Biharmonic

namespace BBExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In finite complex dimension, if no positive integer is an eigenvalue of `A`, then `A` is solvable. After
finitely many steps `u = u₀ + z v` the linear part is `A - N` with `N > ‖A‖`. -/
theorem solvable_of_nonresonant [FiniteDimensional ℂ E] (A : E →L[ℂ] E)
    (hA : ∀ n : ℕ, 1 ≤ n →
      Function.Injective ((n : ℂ) • ContinuousLinearMap.id ℂ E - A)) : Solvable A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨M, hM⟩ := exists_nat_gt ‖A‖
  have hdown : ∀ j k : ℕ, k + j = M + 1 →
      Solvable (A - (k : ℂ) • ContinuousLinearMap.id ℂ E) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      have hk' : (k : ℂ) = (M : ℂ) + 1 := by
        rw [add_zero] at hk; subst hk; push_cast; ring
      rw [hk']
      exact solvable_sub A M (by linarith)
    | succ j ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have h2 := hA (k + 1) (by omega)
      apply solvable_of_sub_one
      · convert h2 using 2
        push_cast
        module
      · convert h1 using 1
        push_cast
        module
  simpa using hdown (M + 1) 0 (by omega)

end BBExistence

/-- The Briot–Bouquet existence theorem, without further hypotheses. -/
theorem briotBouquetExistence : BriotBouquetExistence := by
  intro E _ _ _ 𝓕 u₀ h𝓕 h0 hinj
  have hd : HasFDerivAt (fun u => 𝓕 (0, u)) (fderiv ℂ (fun u => 𝓕 (0, u)) u₀) u₀ := by
    have h1 : DifferentiableAt ℂ (fun u : E => ((0 : ℂ), u)) u₀ := by fun_prop
    exact (DifferentiableAt.comp (f := fun u : E => ((0 : ℂ), u)) u₀
      h𝓕.differentiableAt h1).hasFDerivAt
  exact BBExistence.solvable_of_nonresonant _ hinj 𝓕 u₀ h𝓕 h0 hd

end Biharmonic
