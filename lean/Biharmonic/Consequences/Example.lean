-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Consequences.NullTwoType

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Consequences: the circular cylinder is of null 2-type

`(s, t) ↦ (cos s, sin s, t)` is an immersion of `ℝ²` into `ℝ³` with flat induced metric, and
`x₀ = (0, 0, t)`, `x₁ = (cos s, sin s, 0)`, `Λ = 1`. So the definition of null 2-type and the
hypotheses of the theorem can be satisfied. -/

namespace Biharmonic.Cylinder

abbrev E₂ := EuclideanSpace ℝ (Fin 2)
abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- Coordinates `s` and `t` of `ℝ²`. -/
def cs : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
def ct : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1

/-- Standard basis of `ℝ³`. -/
def bv (i : Fin 3) : E₃ := EuclideanSpace.single i 1

def xzero (p : E₂) : E₃ := ct p • bv 2
def xone (p : E₂) : E₃ := Real.cos (cs p) • bv 0 + Real.sin (cs p) • bv 1
/-- Derivative of `xone` with respect to `s`. -/
def nu (p : E₂) : E₃ := -Real.sin (cs p) • bv 0 + Real.cos (cs p) • bv 1

/-- The circular cylinder. -/
def cyl (p : E₂) : E₃ := xzero p + xone p

theorem inner_bv (i j : Fin 3) : inner ℝ (bv i) (bv j) = if i = j then (1 : ℝ) else 0 := by
  simp [bv, EuclideanSpace.inner_single_left]

theorem smooth_xzero : ContDiff ℝ ∞ xzero := ct.contDiff.smul contDiff_const

theorem smooth_xone : ContDiff ℝ ∞ xone :=
  ((Real.contDiff_cos.comp cs.contDiff).smul contDiff_const).add
    ((Real.contDiff_sin.comp cs.contDiff).smul contDiff_const)

theorem smooth_cyl : ContDiff ℝ ∞ cyl := smooth_xzero.add smooth_xone

theorem d_xzero (p : E₂) : HasFDerivAt xzero (ct.smulRight (bv 2)) p :=
  (ct.smulRight (bv 2)).hasFDerivAt

theorem d_xone (p : E₂) : HasFDerivAt xone (cs.smulRight (nu p)) p := by
  have h1 := (cs.hasFDerivAt (x := p)).cos.smul_const (bv 0)
  have h2 := (cs.hasFDerivAt (x := p)).sin.smul_const (bv 1)
  refine (h1.add h2).congr_fderiv ?_
  ext1 X
  simp [nu, smul_smul, mul_comm]

theorem d_nu (p : E₂) : HasFDerivAt nu (cs.smulRight (-xone p)) p := by
  have h1 := (cs.hasFDerivAt (x := p)).sin.neg.smul_const (bv 0)
  have h2 := (cs.hasFDerivAt (x := p)).cos.smul_const (bv 1)
  refine (h1.add h2).congr_fderiv ?_
  ext1 X
  simp [xone, smul_smul, mul_comm]
  abel

theorem d_cyl (p : E₂) :
    HasFDerivAt cyl (ct.smulRight (bv 2) + cs.smulRight (nu p)) p := (d_xzero p).add (d_xone p)

/-- The induced metric of the cylinder is flat. -/
theorem induced_cyl : induced (flat E₃) cyl = flat E₂ := by
  funext p
  ext X Y
  rw [induced_apply, (d_cyl p).fderiv, flat_apply, flat_apply]
  have h := Real.sin_sq_add_cos_sq (cs p)
  have e : inner ℝ X Y = cs X * cs Y + ct X * ct Y := by
    simp [cs, ct, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [e]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, nu, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_bv]
  simp
  linear_combination (cs X * cs Y) * h

theorem lap_xzero (p : E₂) : lapVec (flat E₂) xzero p = 0 := by
  have e : hess (flat E₂) xzero p = fun _ _ => 0 := by
    funext X Y
    have h1 : fderiv ℝ xzero = fun _ => ct.smulRight (bv 2) := funext fun q => (d_xzero q).fderiv
    rw [hess, flat_christoffel, h1, fderiv_fun_const]; simp
  rw [lapVec, e]; simp [metricTrace]

theorem lap_xone (p : E₂) : lapVec (flat E₂) xone p = xone p := by
  set T : E₂ →L[ℝ] E₂ := cs.smulRight (EuclideanSpace.single 0 1) with hT
  have hTa : ∀ X Y, flat E₂ p (T X) Y = cs X * cs Y := fun X Y => by
    rw [flat_apply, hT, ContinuousLinearMap.smulRight_apply, inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp [cs]
  have e : hess (flat E₂) xone p = fun X Y => (flat E₂ p (T X) Y) • (-xone p) := by
    funext X Y
    have h1 : (fun q => fderiv ℝ xone q Y) = fun q => cs Y • nu q :=
      funext fun q => by rw [(d_xone q).fderiv]; rfl
    have h2 := (smooth_diff isOpen_univ (smooth_fderiv isOpen_univ smooth_xone.contDiffOn)
      (mem_univ p)).hasFDerivAt.clm_apply (hasFDerivAt_const Y p)
    rw [h1] at h2
    have h3 := congrArg (fun S : E₂ →L[ℝ] E₃ => S X) (h2.unique ((d_nu p).const_smul (cs Y)))
    have h4 : fderiv ℝ (fderiv ℝ xone) p X Y = cs Y • (cs X • (-xone p)) := by simpa using h3
    rw [hess, flat_christoffel, h4, hTa, smul_smul, mul_comm]
    simp
  have htr : tr T = 1 := by rw [hT, tr_smulRight]; simp [cs]
  rw [lapVec, e, metricTrace_smul_const, metricTrace_tr
    (flat_metricOn.nondeg p trivial) (fun X Y => by
      rw [hTa, flat_metricOn.symm p trivial, hTa, mul_comm]), htr]
  simp

theorem cyl_injective (p : E₂) : Function.Injective (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₃) cyl p) := by
  rw [mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero (fderiv ℝ cyl p)).2 fun X hX => ?_
  have h1 := congrArg (fun h : E₂ → Bil E₂ => h p X X) induced_cyl
  simp only [induced_apply, hX, map_zero, flat_apply] at h1
  exact inner_self_eq_zero.1 h1.symm

/-- **Example.** The circular cylinder in `ℝ³` is a null 2-type hypersurface with `Λ = 1`. -/
theorem isNullTwoType : IsNullTwoType cyl smooth_cyl.contMDiff cyl_injective 1 := by
  refine ⟨one_ne_zero, xzero, xone, smooth_xzero.contMDiff, smooth_xone.contMDiff, ?_, ?_,
    fun _ => rfl, fun p => ?_, fun p => ?_⟩
  · rintro ⟨a, ha⟩
    have h1 := (ha 0).trans (ha (EuclideanSpace.single 1 1)).symm
    have h2 := congrArg (fun v : E₃ => v 2) h1
    simp [xzero, ct, bv] at h2
  · rintro ⟨a, ha⟩
    have h1 := (ha 0).trans (ha (EuclideanSpace.single 0 Real.pi)).symm
    have h2 := congrArg (fun v : E₃ => v 0) h1
    simp [xone, cs, bv] at h2
    norm_num at h2
  · change lapVec (induced (flat E₃) cyl) xzero p = 0
    rw [induced_cyl, lap_xzero]
  · change lapVec (induced (flat E₃) cyl) xone p = (1 : ℝ) • xone p
    rw [induced_cyl, lap_xone, one_smul]

/-- The dimension conditions of the theorem hold for the cylinder. -/
theorem dims : 2 ≤ finrank ℝ E₂ ∧ finrank ℝ E₃ = finrank ℝ E₂ + 1 := by simp

end Biharmonic.Cylinder
