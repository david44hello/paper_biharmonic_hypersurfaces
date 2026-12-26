-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Core

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # equations of Gauss and Codazzi, Laplacian of `f ξ` (Lemma 2.1)

`W` is the fibre of the ambient tangent bundle along the immersion, `θ = dφ`, and `Om` is the
pull-back of the ambient connection. -/

namespace Biharmonic
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Formulas of Gauss and Weingarten for a unit normal field `ξ` with shape operator `A`,
together with the curvature of the ambient connection. -/
structure GW (c ε : ℝ) (O : Set E) (G : E → Bil W) (θ : E → E →L[ℝ] W)
    (Om : E → E →L[ℝ] W →L[ℝ] W) (h : E → Bil E) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (ξ : E → W) (A : E → E →L[ℝ] E) : Prop where
  isOpen : IsOpen O
  sθ : ContDiffOn ℝ ∞ θ O
  sOm : ContDiffOn ℝ ∞ Om O
  sh : ContDiffOn ℝ ∞ h O
  sΓ : ContDiffOn ℝ ∞ Γ O
  sξ : ContDiffOn ℝ ∞ ξ O
  sA : ContDiffOn ℝ ∞ A O
  epsq : ε ^ 2 = 1
  Gsymm : ∀ u ∈ O, ∀ v w, G u v w = G u w v
  first : ∀ u ∈ O, ∀ X Y, h u X Y = G u (θ u X) (θ u Y)
  nondeg : ∀ u ∈ O, Nondeg (h u)
  tors : ∀ u ∈ O, ∀ X Y, Γ u X Y = Γ u Y X
  compat : ∀ u ∈ O, ∀ X Y Z, fderiv ℝ h u X Y Z = h u (Γ u X Y) Z + h u Y (Γ u X Z)
  normal : ∀ u ∈ O, ∀ X, G u (ξ u) (θ u X) = 0
  unit : ∀ u ∈ O, G u (ξ u) (ξ u) = ε
  closed : ∀ u ∈ O, ∀ X Y, fderiv ℝ θ u X Y = fderiv ℝ θ u Y X
  self : ∀ u ∈ O, ∀ X Y, h u (A u X) Y = h u X (A u Y)
  gaussF : ∀ u ∈ O, ∀ X Y, fderiv ℝ θ u X Y + Om u X (θ u Y) =
    θ u (Γ u X Y) + (ε * h u (A u X) Y) • ξ u
  wein : ∀ u ∈ O, ∀ X, fderiv ℝ ξ u X + Om u X (ξ u) = -θ u (A u X)
  curvature : ∀ u ∈ O, ∀ X Y Z, fderiv ℝ Om u X Y (θ u Z) - fderiv ℝ Om u Y X (θ u Z) +
    Om u X (Om u Y (θ u Z)) - Om u Y (Om u X (θ u Z)) =
      c • (h u Y Z • θ u X - h u X Z • θ u Y)

namespace GW
variable {c ε : ℝ} {O : Set E} {G : E → Bil W} {θ : E → E →L[ℝ] W}
  {Om : E → E →L[ℝ] W →L[ℝ] W} {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {ξ : E → W} {A : E → E →L[ℝ] E} (S : GW c ε O G θ Om h Γ ξ A) {u : E}
include S

theorem epsne : ε ≠ 0 := by rintro rfl; simpa using S.epsq

theorem pair (hu : u ∈ O) {a b : E} {s : ℝ} (hab : θ u a + s • ξ u = θ u b) : a = b ∧ s = 0 := by
  have h1 := congrArg (fun w => G u (ξ u) w) hab
  simp only [map_add, map_smul, S.normal u hu, S.unit u hu, smul_eq_mul, zero_add] at h1
  have hs : s = 0 := (mul_eq_zero.1 h1).resolve_right S.epsne
  refine ⟨(S.nondeg u hu).ext fun Z => ?_, hs⟩
  rw [S.first u hu, S.first u hu, ← hab, hs]; simp

theorem second (hu : u ∈ O) (X Y Z : E) :
    fderiv ℝ (fderiv ℝ θ) u X Y Z + fderiv ℝ Om u X Y (θ u Z) + Om u Y (fderiv ℝ θ u X Z) +
      Om u X (fderiv ℝ θ u Y Z) + Om u X (Om u Y (θ u Z)) =
    θ u (fderiv ℝ Γ u X Y Z + Γ u X (Γ u Y Z) - (ε * h u (A u Y) Z) • A u X) +
      (ε * (h u (A u X) (Γ u Y Z) + h u (A u Y) (Γ u X Z) +
        h u (fderiv ℝ A u X Y + Γ u X (A u Y)) Z)) • ξ u := by
  have dθ := (smooth_diff S.isOpen S.sθ hu).hasFDerivAt
  have ddθ := (smooth_diff S.isOpen (smooth_fderiv S.isOpen S.sθ) hu).hasFDerivAt
  have dOm := (smooth_diff S.isOpen S.sOm hu).hasFDerivAt
  have dΓ := (smooth_diff S.isOpen S.sΓ hu).hasFDerivAt
  have dA := (smooth_diff S.isOpen S.sA hu).hasFDerivAt
  have dξ := (smooth_diff S.isOpen S.sξ hu).hasFDerivAt
  have dh := smooth_diff S.isOpen S.sh hu
  have cY := hasFDerivAt_const (𝕜 := ℝ) Y u
  have cZ := hasFDerivAt_const (𝕜 := ℝ) Z u
  have dAY := dA.clm_apply cY
  have l1 := ((ddθ.clm_apply cY).clm_apply cZ).add
    ((dOm.clm_apply cY).clm_apply (dθ.clm_apply cZ))
  have dhA : HasFDerivAt (fun v => h v (A v Y) Z) (fderiv ℝ (fun v => h v (A v Y) Z) u) u :=
    ((dh.clm_apply dAY.differentiableAt).clm_apply (differentiableAt_const Z)).hasFDerivAt
  have l2 := (dθ.clm_apply ((dΓ.clm_apply cY).clm_apply cZ)).add
    ((dhA.const_mul ε).fun_smul dξ)
  have e0 : (fun v => fderiv ℝ θ v Y Z + Om v Y (θ v Z)) =ᶠ[𝓝 u]
      fun v => θ v (Γ v Y Z) + (ε * h v (A v Y) Z) • ξ v := by
    filter_upwards [S.isOpen.mem_nhds hu] with v hv using S.gaussF v hv Y Z
  have e1 := congrArg (fun L : E →L[ℝ] W => L X) ((l2.congr_of_eventuallyEq e0).unique l1)
  have hd : fderiv ℝ (fun v => h v (A v Y) Z) u X =
      h u (fderiv ℝ A u X Y + Γ u X (A u Y)) Z + h u (A u Y) (Γ u X Z) := by
    rw [deriv_h dh (S.compat u hu) dAY.differentiableAt (differentiableAt_const Z),
      covVec_const, covVec_apply, dAY.fderiv]
    simp
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, hd, zero_apply, map_zero, zero_add,
    smul_eq_mul] at e1
  have g1 := S.gaussF u hu X (Γ u Y Z)
  have g2 := S.wein u hu X
  have g3 := congrArg (Om u X) (S.gaussF u hu Y Z)
  rw [map_add, map_add, map_smul] at g3
  have g1' : fderiv ℝ θ u X (Γ u Y Z) = θ u (Γ u X (Γ u Y Z)) +
      (ε * h u (A u X) (Γ u Y Z)) • ξ u - Om u X (θ u (Γ u Y Z)) := eq_sub_of_add_eq g1
  have g2' : fderiv ℝ ξ u X = -θ u (A u X) - Om u X (ξ u) := eq_sub_of_add_eq g2
  have e2 : fderiv ℝ (fderiv ℝ θ) u X Y Z + (fderiv ℝ Om u X Y (θ u Z) +
      Om u Y (fderiv ℝ θ u X Z)) = fderiv ℝ θ u X (Γ u Y Z) + θ u (fderiv ℝ Γ u X Y Z) +
      ((ε * h u (A u Y) Z) • fderiv ℝ ξ u X +
        (ε * (h u (fderiv ℝ A u X Y + Γ u X (A u Y)) Z + h u (A u Y) (Γ u X Z))) • ξ u) := by
    rw [add_comm (Om u Y _)] at e1
    rw [← sub_eq_zero] at e1 ⊢
    rw [← neg_eq_zero, ← e1]
    abel
  calc _ = (fderiv ℝ (fderiv ℝ θ) u X Y Z + (fderiv ℝ Om u X Y (θ u Z) +
      Om u Y (fderiv ℝ θ u X Z))) +
      (Om u X (fderiv ℝ θ u Y Z) + Om u X (Om u Y (θ u Z))) := by abel
    _ = _ := by
      rw [e2, g3, g1', g2']
      simp only [map_add, map_sub, map_smul]
      module

/-- Both equations (2.1) and (2.2). -/
theorem gauss_codazzi (hu : u ∈ O) (X Y Z : E) :
    curv Γ u X Y Z = c • (h u Y Z • X - h u X Z • Y) +
      ε • (h u (A u Y) Z • A u X - h u (A u X) Z • A u Y) ∧
    h u (covEnd Γ A u X Y) Z = h u (covEnd Γ A u Y X) Z := by
  have h1 := S.second hu X Y Z
  have h2 := S.second hu Y X Z
  have hsym : fderiv ℝ (fderiv ℝ θ) u X Y Z = fderiv ℝ (fderiv ℝ θ) u Y X Z := by
    rw [second_symm S.isOpen S.sθ hu X Y]
  have h3 := S.curvature u hu X Y Z
  have h4 : θ u (curv Γ u X Y Z - (ε * h u (A u Y) Z) • A u X + (ε * h u (A u X) Z) • A u Y) +
      (ε * (h u (covEnd Γ A u X Y) Z - h u (covEnd Γ A u Y X) Z)) • ξ u =
      θ u (c • (h u Y Z • X - h u X Z • Y)) := by
    have h5 : θ u (c • (h u Y Z • X - h u X Z • Y)) =
        c • (h u Y Z • θ u X - h u X Z • θ u Y) := by simp
    rw [h5, ← h3]
    have h6 := congrArg₂ (fun a b => a - b) h1 h2
    rw [hsym] at h6
    have h7 : ∀ p q r s t q' t' : W, (p + q + r + s + t) - (p + q' + s + r + t') =
        q - q' + t - t' := by intros; abel
    rw [h7] at h6
    rw [h6]
    simp only [curv, covEnd_apply, S.tors u hu Y X, map_add, map_sub, map_smul,
      add_apply, sub_apply]
    module
  obtain ⟨h8, h9⟩ := S.pair hu h4
  refine ⟨?_, ?_⟩
  · rw [← h8]; module
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left S.epsne)

theorem codazzi (hu : u ∈ O) (X Y : E) : covEnd Γ A u X Y = covEnd Γ A u Y X :=
  (S.nondeg u hu).ext fun Z => (S.gauss_codazzi hu X Y Z).2

/-- First covariant derivative of `f ξ`. -/
theorem cov_smul (hu : u ∈ O) {f : E → ℝ} (hf : DifferentiableAt ℝ f u) (Y : E) :
    fderiv ℝ (fun v => f v • ξ v) u Y + Om u Y (f u • ξ u) =
      fderiv ℝ f u Y • ξ u - f u • θ u (A u Y) := by
  have dξ := (smooth_diff S.isOpen S.sξ hu).hasFDerivAt
  rw [(hf.hasFDerivAt.fun_smul dξ).fderiv]
  have g2' : fderiv ℝ ξ u Y = -θ u (A u Y) - Om u Y (ξ u) := eq_sub_of_add_eq (S.wein u hu Y)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, g2', map_smul]
  module

/-- Second covariant derivative of `f ξ`. -/
theorem cov2_smul (hu : u ∈ O) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f O) {D : E → E → W}
    (hD : ∀ v ∈ O, ∀ Y, D v Y = fderiv ℝ f v Y • ξ v - f v • θ v (A v Y)) (X Y : E) :
    fderiv ℝ (fun v => D v Y) u X + Om u X (D u Y) - D u (Γ u X Y) =
      (fderiv ℝ (fderiv ℝ f) u X Y - fderiv ℝ f u (Γ u X Y) -
        ε * f u * h u (A u (A u X)) Y) • ξ u -
      θ u (fderiv ℝ f u Y • A u X + fderiv ℝ f u X • A u Y + f u • covEnd Γ A u X Y) := by
  have dθ := (smooth_diff S.isOpen S.sθ hu).hasFDerivAt
  have dA := (smooth_diff S.isOpen S.sA hu).hasFDerivAt
  have dξ := (smooth_diff S.isOpen S.sξ hu).hasFDerivAt
  have df := (smooth_diff S.isOpen hf hu).hasFDerivAt
  have ddf := (smooth_diff S.isOpen (smooth_fderiv S.isOpen hf) hu).hasFDerivAt
  have cY := hasFDerivAt_const (𝕜 := ℝ) Y u
  have l1 := ((ddf.clm_apply cY).fun_smul dξ).fun_sub
    (df.fun_smul (dθ.clm_apply (dA.clm_apply cY)))
  have e0 : (fun v => D v Y) =ᶠ[𝓝 u]
      fun v => fderiv ℝ f v Y • ξ v - f v • θ v (A v Y) := by
    filter_upwards [S.isOpen.mem_nhds hu] with v hv using hD v hv Y
  rw [e0.fderiv_eq, l1.fderiv, hD u hu, hD u hu]
  have g1' : fderiv ℝ θ u X (A u Y) = θ u (Γ u X (A u Y)) +
      (ε * h u (A u X) (A u Y)) • ξ u - Om u X (θ u (A u Y)) :=
    eq_sub_of_add_eq (S.gaussF u hu X (A u Y))
  have g2' : fderiv ℝ ξ u X = -θ u (A u X) - Om u X (ξ u) := eq_sub_of_add_eq (S.wein u hu X)
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply, map_zero, zero_add, g1', g2',
    covEnd_apply, map_add, map_sub, map_smul, S.self u hu (A u X) Y]
  module

variable [FiniteDimensional ℝ E]

/-- In a pseudo-orthonormal frame with signs εᵢ, `∑ εᵢ (∇_{eᵢ} A) eᵢ = ∇ tr A`. -/
theorem div_shape (hu : u ∈ O) :
    metricTrace (h u) (fun X Y => covEnd Γ A u X Y) =
      (h u).inverse (fderiv ℝ (fun v => tr (A v)) u) := by
  have hs : ∀ X Y, h u X Y = h u Y X := fun X Y => by
    rw [S.first u hu, S.first u hu, S.Gsymm u hu]
  have hnd := S.nondeg u hu
  have dA := smooth_diff S.isOpen S.sA hu
  have hself : ∀ X Y Z, h u (covEnd Γ A u X Y) Z = h u Y (covEnd Γ A u X Z) := by
    intro X Y Z
    have dh := smooth_diff S.isOpen S.sh hu
    have e0 : (fun v => h v (A v Y) Z) =ᶠ[𝓝 u] fun v => h v Y (A v Z) := by
      filter_upwards [S.isOpen.mem_nhds hu] with v hv using S.self v hv Y Z
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    have dAY : ∀ Y, DifferentiableAt ℝ (fun v => A v Y) u := fun Y =>
      dA.clm_apply (differentiableAt_const Y)
    have fA : ∀ Y, fderiv ℝ (fun v => A v Y) u X = fderiv ℝ A u X Y := fun Y => by
      rw [(dA.hasFDerivAt.clm_apply (hasFDerivAt_const Y u)).fderiv]; simp
    rw [deriv_h dh (S.compat u hu) (dAY Y) (differentiableAt_const Z),
      deriv_h dh (S.compat u hu) (differentiableAt_const Y) (dAY Z)] at e1
    simp only [covVec_const] at e1
    simp only [covVec_apply, fA] at e1
    simp only [covEnd_apply, map_add, map_sub, add_apply, sub_apply]
    have s1 := S.self u hu (Γ u X Y) Z
    have s2 := S.self u hu Y (Γ u X Z)
    simp only [map_add, add_apply] at e1
    linarith
  refine hnd.ext fun Z => ?_
  rw [hnd.apply_inverse]
  have h1 : fderiv ℝ (fun v => tr (A v)) u Z = tr (covEnd Γ A u Z) := by
    have : HasFDerivAt (fun v => trL (A v)) (trL.comp (fderiv ℝ A u)) u :=
      (trL (E := E)).hasFDerivAt.comp u dA.hasFDerivAt
    have h2 : (fun v => tr (A v)) = fun v => trL (A v) := rfl
    rw [h2, this.fderiv, covEnd, tr_sub, tr_add, tr_comm (A u)]
    simp
  rw [h1, tr_eq_sum]
  simp only [metricTrace, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hself, S.codazzi hu, ← hself, hs, hnd.apply_inverse]; rfl

/-- The trace which enters the rough Laplacian of `f ξ`. -/
theorem trace_cov2 (hu : u ∈ O) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f O) {D : E → E → W}
    (hD : ∀ v ∈ O, ∀ Y, D v Y = fderiv ℝ f v Y • ξ v - f v • θ v (A v Y)) :
    metricTrace (h u) (fun X Y => fderiv ℝ (fun v => D v Y) u X + Om u X (D u Y) -
        D u (Γ u X Y)) =
      (tr (covVec Γ (fun v => (h v).inverse (fderiv ℝ f v)) u) -
        ε * f u * tr ((A u).comp (A u))) • ξ u -
      θ u ((2 : ℝ) • A u ((h u).inverse (fderiv ℝ f u)) +
        f u • (h u).inverse (fderiv ℝ (fun v => tr (A v)) u)) := by
  have hs : ∀ v ∈ O, ∀ X Y, h v X Y = h v Y X := fun v hv X Y => by
    rw [S.first v hv, S.first v hv, S.Gsymm v hv]
  have hnd := S.nondeg u hu
  set g : E → E := fun v => (h v).inverse (fderiv ℝ f v) with hg
  have sf := smooth_fderiv S.isOpen hf
  have sg : ContDiffOn ℝ ∞ g O := (smooth_inverse S.sh S.nondeg).clm_apply sf
  have hess : ∀ X Y, h u (covVec Γ g u X) Y =
      fderiv ℝ (fderiv ℝ f) u X Y - fderiv ℝ f u (Γ u X Y) := by
    intro X Y
    have e0 : (fun v => h v (g v) Y) =ᶠ[𝓝 u] fun v => fderiv ℝ f v Y := by
      filter_upwards [S.isOpen.mem_nhds hu] with v hv using (S.nondeg v hv).apply_inverse _ _
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    rw [deriv_h (smooth_diff S.isOpen S.sh hu) (S.compat u hu) (smooth_diff S.isOpen sg hu)
      (differentiableAt_const Y), covVec_const, hnd.apply_inverse,
      ((smooth_diff S.isOpen sf hu).hasFDerivAt.clm_apply (hasFDerivAt_const Y u)).fderiv] at e1
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at e1
    linarith
  have hsymm : ∀ X Y, h u (covVec Γ g u X) Y = h u X (covVec Γ g u Y) := by
    intro X Y
    rw [hs u hu X, hess, hess, second_symm S.isOpen hf hu X Y, S.tors u hu X Y]
  have t1 : metricTrace (h u) (fun X Y => h u (covVec Γ g u X) Y) = tr (covVec Γ g u) :=
    metricTrace_tr hnd hsymm
  have t2 : metricTrace (h u) (fun X Y => h u ((ε * f u) • (A u).comp (A u) X) Y) =
      ε * f u * tr ((A u).comp (A u)) := by
    rw [← tr_smul]
    refine metricTrace_tr (T := (ε * f u) • (A u).comp (A u)) hnd fun X Y => ?_
    simp [S.self u hu]
  have t3 : metricTrace (h u) (fun X Y => fderiv ℝ f u Y • A u X) = A u (g u) := by
    change _ = A u ((h u).inverse (fderiv ℝ f u))
    rw [← sum_dual hnd, ← metricTrace_map]; simp
  have t4 : metricTrace (h u) (fun X Y => fderiv ℝ f u X • A u Y) = A u (g u) := by
    rw [← t3]
    exact metricTrace_swap (hs u hu) hnd ((fderiv ℝ f u).smulRight (A u))
  have t5 := S.div_shape hu
  have key : (fun X Y => fderiv ℝ (fun v => D v Y) u X + Om u X (D u Y) - D u (Γ u X Y)) =
      fun X Y => (h u (covVec Γ g u X) Y - h u ((ε * f u) • (A u).comp (A u) X) Y) • ξ u -
        θ u ((fderiv ℝ f u Y • A u X + fderiv ℝ f u X • A u Y) +
          (f u • ContinuousLinearMap.id ℝ E) (covEnd Γ A u X Y)) := by
    funext X Y
    rw [S.cov2_smul hu hf hD, hess]
    simp
  rw [key, metricTrace_sub, metricTrace_smul_const, metricTrace_sub, t1, t2, metricTrace_map,
    metricTrace_add, metricTrace_add, t3, t4, metricTrace_map, t5, two_smul]
  rfl

end GW
end Biharmonic
