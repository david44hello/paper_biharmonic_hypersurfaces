-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.LinearExistence.Holomorphic
@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology

namespace Biharmonic

/-- The operator on `ℂ³` with the given matrix of coefficients. -/
def coeffOp (A : Fin 3 → Fin 3 → ℂ → ℂ) (w : ℂ) : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ∑ i, ∑ j, A i j w •
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).smulRight
      (Pi.single i (1 : ℂ) : Fin 3 → ℂ)

theorem coeffOp_apply (A : Fin 3 → Fin 3 → ℂ → ℂ) (w : ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    coeffOp A w x i = ∑ j, A i j w * x j := by
  simp [coeffOp, Finset.sum_apply, Pi.single_apply]

theorem coeffOp_differentiableOn {A : Fin 3 → Fin 3 → ℂ → ℂ} {U : Set ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (A i j) U) : DifferentiableOn ℂ (coeffOp A) U := by
  unfold coeffOp
  exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
    (hA i j).smul_const _

/-- The coordinate form of the equation is the vector equation. -/
theorem hasDerivAt_coeffOp {A : Fin 3 → Fin 3 → ℂ → ℂ} {f : Fin 3 → ℂ → ℂ} {w : ℂ} :
    HasDerivAt (fun t i => f i t) (coeffOp A w (fun i => f i w)) w ↔
      ∀ i, HasDerivAt (f i) (∑ j, A i j w * f j w) w := by
  rw [hasDerivAt_pi]
  simp only [coeffOp_apply]

/-- Global continuation of solutions of linear systems on convex domains. -/
theorem linearContinuation : Inputs.LinearContinuation := by
  intro U ho hc A hA z hz f hf
  have hd := coeffOp_differentiableOn hA
  obtain ⟨F, hF0, hF⟩ := exists_linear_solution ho hc hd hz (fun i => f i z)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.and (ho.mem_nhds hz))
  have heq := linear_solution_unique (convex_ball z r)
    (hd.continuousOn.mono fun w hw => (hball w hw).2) (mem_ball_self hr)
    (f := fun t i => f i t) (g := F)
    (fun w hw => hasDerivAt_coeffOp.mpr (hball w hw).1) (fun w hw => hF w (hball w hw).2) hF0.symm
  refine ⟨fun i w => F w i, fun i => ?_, fun w hw => ?_⟩
  · filter_upwards [ball_mem_nhds z hr] with w hw
    exact congrFun (heq hw) i
  · exact hasDerivAt_coeffOp.mp (hF w hw)

open Matrix in
/-- The derivative of a three by three determinant along a linear system. -/
theorem det_hasDerivAt {A : Fin 3 → Fin 3 → ℂ → ℂ} {G : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {w : ℂ}
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (∑ r, A i r w * G w r j) w) :
    HasDerivAt (fun t => (G t).det) ((∑ i, A i i w) * (G w).det) w := by
  simp only [det_fin_three]
  have h := (((((((hG 0 0).mul (hG 1 1)).mul (hG 2 2)).sub
    (((hG 0 0).mul (hG 1 2)).mul (hG 2 1))).sub
    (((hG 0 1).mul (hG 1 0)).mul (hG 2 2))).add
    (((hG 0 1).mul (hG 1 2)).mul (hG 2 0))).add
    (((hG 0 2).mul (hG 1 0)).mul (hG 2 1))).sub
    (((hG 0 2).mul (hG 1 1)).mul (hG 2 0))
  convert h using 1
  simp only [Fin.sum_univ_three, Pi.mul_apply]
  ring

open Matrix in
/-- Fundamental matrix on a convex domain, with determinant one for trace zero. -/
theorem fundamentalBasis : Inputs.FundamentalBasis := by
  intro U ho hc A hA htr z hz
  have hd := coeffOp_differentiableOn hA
  choose S hS0 hS using fun j : Fin 3 =>
    exists_linear_solution ho hc hd hz (Pi.single j (1 : ℂ) : Fin 3 → ℂ)
  let G : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun w => Matrix.of fun i j => S j w i
  have hGz : G z = 1 := by
    ext i j
    change S j z i = _
    rw [hS0, Matrix.one_apply, Pi.single_apply]
  have hGd : ∀ j i w, w ∈ U →
      HasDerivAt (fun t => G t i j) (∑ r, A i r w * G w r j) w := fun j i w hw =>
    hasDerivAt_coeffOp.mp (hS j w hw) i
  have hdet : ∀ w ∈ U, HasDerivAt (fun t => (G t).det) 0 w := by
    intro w hw
    have h := det_hasDerivAt (A := A) (G := G) (w := w) fun i j => hGd j i w hw
    rwa [htr w hw, zero_mul] at h
  refine ⟨G, hGz, fun w hw => ?_, hGd, fun f hf w hw => ?_⟩
  · have h := ho.is_const_of_deriv_eq_zero hc.isPreconnected
      (fun x hx => (hdet x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hdet x hx).deriv) hw hz
    simpa [hGz] using h
  · have hsol : ∀ x ∈ U, HasDerivAt (fun t => G t *ᵥ (fun i => f i z))
        (coeffOp A x (G x *ᵥ (fun i => f i z))) x := by
      intro x hx
      rw [hasDerivAt_pi]
      intro i
      rw [coeffOp_apply]
      have h : HasDerivAt (fun t => (G t *ᵥ (fun i => f i z)) i)
          (∑ j, (∑ r, A i r x * G x r j) * f j z) x :=
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hGd j i x hx).mul_const (f j z)
      refine h.congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    exact linear_solution_unique hc hd.continuousOn hz hsol
      (g := fun t i => f i t) (fun x hx => hasDerivAt_coeffOp.mpr fun i => hf i x hx)
      (by simp [hGz]) hw

end Biharmonic
