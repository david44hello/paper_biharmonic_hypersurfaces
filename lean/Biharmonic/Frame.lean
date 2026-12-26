-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Orbit.Defs
public import Biharmonic.Lift
@[expose] public section
noncomputable section
open Set Filter Metric Matrix
open scoped Topology

namespace Biharmonic
variable {U : Set ℂ} {z c : ℂ} {k : ℂ → ℂ}

def Triple.atPoint (x : Triple) (z : ℂ) : Fin 3 → ℂ := fun i => x.vec i z
def column (G : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) : Triple :=
  ⟨fun t => G t 0 j, fun t => G t 1 j, fun t => G t 2 j⟩

theorem Triple.Linear.component {x : Triple} (hx : x.Linear c k U) :
    ∀ i w, w ∈ U → HasDerivAt (x.vec i) (∑ j, A c k i j w * x.vec j w) w := by
  intro i w hw
  fin_cases i
  · simpa [A, vec, Fin.sum_univ_three] using hx.dy w hw
  · simpa [A, vec, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hx.dt w hw
  · simpa [A, vec, Fin.sum_univ_three] using hx.dn w hw

theorem gram_apply (c : ℂ) (G : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) (w : ℂ) :
    ((G w)ᵀ * Orbit.gram c * G w) i j = pairing c (column G i) (column G j) w := by
  simp [Orbit.gram, pairing, column, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  ring_nf
  exact Or.inl trivial

theorem exists_frame (basis : Inputs.FundamentalBasis) (ho : IsOpen U) (hc : Convex ℝ U)
    (hz : z ∈ U) (c : ℂ) (hk : DifferentiableOn ℂ k U) :
    ∃ G : ℂ → Matrix (Fin 3) (Fin 3) ℂ, G z = 1 ∧ (∀ w ∈ U, Orbit.InGroup c (G w)) ∧
      (∀ i j, DifferentiableOn ℂ (fun w => G w i j) U) ∧
      ∀ x : Triple, x.Linear c k U → ∀ w ∈ U, G w *ᵥ x.atPoint z = x.atPoint w := by
  have ha : ∀ i j, DifferentiableOn ℂ (Triple.A c k i j) U := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Triple.A, hk, hk.neg, differentiableOn_const]
  have htr : ∀ w ∈ U, ∑ i, Triple.A c k i i w = 0 := by
    intro w _
    simp [Triple.A, Fin.sum_univ_three]
  obtain ⟨G, hG, hdet, hcol, hsol⟩ := basis U ho hc (Triple.A c k) ha htr z hz
  have hlin (j) : (column G j).Linear c k U := by
    constructor
    · intro w hw
      simpa [Triple.A, column, Fin.sum_univ_three] using hcol j 0 w hw
    · intro w hw
      simpa [Triple.A, column, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hcol j 1 w hw
    · intro w hw
      simpa [Triple.A, column, Fin.sum_univ_three] using hcol j 2 w hw
  refine ⟨G, hG, ?_, fun i j w hw => (hcol j i w hw).differentiableAt.differentiableWithinAt,
    fun x hx => hsol x.vec hx.component⟩
  intro w hw
  refine ⟨?_, hdet w hw, ?_⟩
  · ext i j
    rw [gram_apply, pairing_eq ho hc.isPreconnected (hlin i) (hlin j) hw hz, ← gram_apply, hG]
    simp
  · intro hc0 i
    let f : Fin 3 → ℂ → ℂ := fun j _ => (1 : Matrix (Fin 3) (Fin 3) ℂ) j 0
    have hf : ∀ i v, v ∈ U → HasDerivAt (f i) (∑ j, Triple.A c k i j v * f j v) v := by
      intro j v _
      fin_cases j <;> simp [Triple.A, f, hc0, Matrix.one_apply,
        hasDerivAt_const]
    have he := congrFun (hsol f hf w hw) i
    simpa [f, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] using he

end Biharmonic
