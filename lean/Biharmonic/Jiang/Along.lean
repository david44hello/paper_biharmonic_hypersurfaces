-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry.Inputs

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Jiang: calculus of vector fields along a smooth map

The pulled back Levi-Civita connection is metric and torsion free, and its curvature is the
curvature of the target. No condition on the signature. The map need not be an immersion. -/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map `φ : Ω → U` into an open set with the metric `g`. -/
structure SMap (g : F → Bil F) (U : Set F) (φ : E → F) (Ω : Set E) : Prop where
  openU : IsOpen U
  openΩ : IsOpen Ω
  metric : MetricOn g U
  maps : MapsTo φ Ω U
  smooth : ContDiffOn ℝ ∞ φ Ω

theorem covAlong_eq (g : F → Bil F) (φ V : E → F) (u X : E) :
    covAlong g φ V u X = fderiv ℝ V u X + christoffel g (φ u) (fderiv ℝ φ u X) (V u) := by
  simp [covAlong]

theorem covAlong_congr {g : F → Bil F} {φ V W : E → F} {u : E} (h : V =ᶠ[𝓝 u] W) :
    covAlong g φ V u = covAlong g φ W u := by
  rw [covAlong, covAlong, h.fderiv_eq, h.eq_of_nhds]

theorem covAlong_zero (g : F → Bil F) (φ : E → F) (u : E) :
    covAlong g φ (fun _ => 0) u = 0 := by
  ext X; simp [covAlong_eq]

theorem covAlong_sub {g : F → Bil F} {φ V W : E → F} {u : E} (hV : DifferentiableAt ℝ V u)
    (hW : DifferentiableAt ℝ W u) (X : E) :
    covAlong g φ (fun v => V v - W v) u X = covAlong g φ V u X - covAlong g φ W u X := by
  simp only [covAlong_eq, fderiv_fun_sub hV hW, sub_apply, map_sub]
  abel

theorem covAlong_sum {ι : Type*} (s : Finset ι) {g : F → Bil F} {φ : E → F} {V : ι → E → F}
    {u : E} (hV : ∀ i ∈ s, DifferentiableAt ℝ (V i) u) (X : E) :
    covAlong g φ (fun v => ∑ i ∈ s, V i v) u X = ∑ i ∈ s, covAlong g φ (V i) u X := by
  simp only [covAlong_eq, fderiv_fun_sum hV, sum_apply, map_sum, Finset.sum_add_distrib]

variable [FiniteDimensional ℝ F] {g : F → Bil F} {U : Set F} {φ : E → F} {Ω : Set E}

namespace SMap
variable (H : SMap g U φ Ω) {u : E}
include H

theorem sθ : ContDiffOn ℝ ∞ (fderiv ℝ φ) Ω := smooth_fderiv H.openΩ H.smooth

theorem sg : ContDiffOn ℝ ∞ (fun v => g (φ v)) Ω := H.metric.smooth.comp H.smooth H.maps

theorem sΓ : ContDiffOn ℝ ∞ (fun v => christoffel g (φ v)) Ω :=
  (smooth_christoffel H.openU H.metric.smooth H.metric.nondeg).comp H.smooth H.maps

theorem scov {V : E → F} (hV : ContDiffOn ℝ ∞ V Ω) : ContDiffOn ℝ ∞ (covAlong g φ V) Ω :=
  (smooth_fderiv H.openΩ hV).add
    ((((ContinuousLinearMap.flipₗᵢ ℝ F F F).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      H.sΓ).clm_apply hV).clm_comp H.sθ)

theorem sdφ (Y : E) : ContDiffOn ℝ ∞ (fun v => fderiv ℝ φ v Y) Ω :=
  H.sθ.clm_apply contDiffOn_const

theorem scovY {V : E → F} (hV : ContDiffOn ℝ ∞ V Ω) (Y : E) :
    ContDiffOn ℝ ∞ (fun v => covAlong g φ V v Y) Ω :=
  (H.scov hV).clm_apply contDiffOn_const

/-- The pulled back connection is metric. -/
theorem deriv_g (hu : u ∈ Ω) {V W : E → F} (hV : DifferentiableAt ℝ V u)
    (hW : DifferentiableAt ℝ W u) (X : E) :
    fderiv ℝ (fun v => g (φ v) (V v) (W v)) u X =
      g (φ u) (covAlong g φ V u X) (W u) + g (φ u) (V u) (covAlong g φ W u X) := by
  have dg := (smooth_diff H.openU H.metric.smooth (H.maps hu)).hasFDerivAt
  have dφ := (smooth_diff H.openΩ H.smooth hu).hasFDerivAt
  have d : HasFDerivAt (fun v => g (φ v)) ((fderiv ℝ g (φ u)).comp (fderiv ℝ φ u)) u :=
    dg.comp u dφ
  rw [((d.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt).fderiv]
  have hc := christoffel_compat H.openU H.metric.smooth H.metric.symm H.metric.nondeg (H.maps hu)
  simp only [covAlong_eq, map_add, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hc]
  ring

/-- The pulled back connection is torsion free. -/
theorem torsion (hu : u ∈ Ω) (X Y : E) : covAlong g φ (fun v => fderiv ℝ φ v Y) u X =
    covAlong g φ (fun v => fderiv ℝ φ v X) u Y := by
  have d := (smooth_diff H.openΩ H.sθ hu).hasFDerivAt
  have key : ∀ X Y, covAlong g φ (fun v => fderiv ℝ φ v Y) u X = fderiv ℝ (fderiv ℝ φ) u X Y +
      christoffel g (φ u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) := fun X Y => by
    rw [covAlong_eq, (d.clm_apply (hasFDerivAt_const Y u)).fderiv]; simp
  rw [key, key, second_symm H.openΩ H.smooth hu X Y,
    christoffel_symm H.openU H.metric.smooth H.metric.symm (H.maps hu)]

/-- Curvature of the pulled back connection. -/
theorem ricci {V : E → F} (hV : ContDiffOn ℝ ∞ V Ω) (hu : u ∈ Ω) (X Y : E) :
    covAlong g φ (fun v => covAlong g φ V v Y) u X -
      covAlong g φ (fun v => covAlong g φ V v X) u Y =
    curv (christoffel g) (φ u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) (V u) := by
  have dV := (smooth_diff H.openΩ hV hu).hasFDerivAt
  have ddV := (smooth_diff H.openΩ (smooth_fderiv H.openΩ hV) hu).hasFDerivAt
  have dφ := (smooth_diff H.openΩ H.smooth hu).hasFDerivAt
  have ddφ := (smooth_diff H.openΩ H.sθ hu).hasFDerivAt
  have dΓ := (smooth_diff H.openU (smooth_christoffel H.openU H.metric.smooth H.metric.nondeg)
    (H.maps hu)).hasFDerivAt
  have dΓφ : HasFDerivAt (fun v => christoffel g (φ v))
      ((fderiv ℝ (christoffel g) (φ u)).comp (fderiv ℝ φ u)) u := dΓ.comp u dφ
  have key : ∀ X Y, covAlong g φ (fun v => covAlong g φ V v Y) u X =
      fderiv ℝ (fderiv ℝ V) u X Y +
      fderiv ℝ (christoffel g) (φ u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) (V u) +
      christoffel g (φ u) (fderiv ℝ (fderiv ℝ φ) u X Y) (V u) +
      christoffel g (φ u) (fderiv ℝ φ u Y) (fderiv ℝ V u X) +
      christoffel g (φ u) (fderiv ℝ φ u X) (fderiv ℝ V u Y) +
      christoffel g (φ u) (fderiv ℝ φ u X) (christoffel g (φ u) (fderiv ℝ φ u Y) (V u)) := by
    intro X Y
    have cY := hasFDerivAt_const (𝕜 := ℝ) Y u
    have e1 := (ddV.clm_apply cY).fun_add ((dΓφ.clm_apply (ddφ.clm_apply cY)).clm_apply dV)
    have e2 : (fun v => covAlong g φ V v Y) = fun v => fderiv ℝ V v Y +
        christoffel g (φ v) (fderiv ℝ φ v Y) (V v) := funext fun v => covAlong_eq g φ V v Y
    rw [covAlong_eq g φ (fun v => covAlong g φ V v Y), e2, HasFDerivAt.fderiv e1]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, map_add, covAlong_eq]
    abel
  rw [key, key, second_symm H.openΩ hV hu X Y, second_symm H.openΩ H.smooth hu X Y, curv]
  abel

end SMap

/-! ### Symmetries of the curvature -/

theorem MetricOn.smap_id (hU : IsOpen U) (hg : MetricOn g U) : SMap g U (fun v : F => v) U where
  openU := hU
  openΩ := hU
  metric := hg
  maps := fun _ hv => hv
  smooth := contDiffOn_id

theorem curv_anti (Γ : F → F →L[ℝ] F →L[ℝ] F) (v X Y Z : F) :
    curv Γ v X Y Z = -curv Γ v Y X Z := by
  simp only [curv]; abel

theorem curv_metric (hU : IsOpen U) (hg : MetricOn g U) {v : F} (hv : v ∈ U) (X Y Z W : F) :
    g v (curv (christoffel g) v X Y Z) W = -g v (curv (christoffel g) v X Y W) Z := by
  have H := hg.smap_id hU
  have cZ : ContDiffOn ℝ ∞ (fun _ : F => Z) U := contDiffOn_const
  have cW : ContDiffOn ℝ ∞ (fun _ : F => W) U := contDiffOn_const
  have hid : ∀ X, fderiv ℝ (fun v : F => v) v X = X := fun X => by simp
  set f : F → ℝ := fun v => g v Z W with hf
  have sf : ContDiffOn ℝ ∞ f U := (hg.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have key : ∀ X Y, fderiv ℝ (fderiv ℝ f) v X Y =
      g v (covAlong g (fun v => v) (fun w => covAlong g (fun v => v) (fun _ => Z) w Y) v X) W +
      g v (covAlong g (fun v => v) (fun _ => Z) v Y) (covAlong g (fun v => v) (fun _ => W) v X) +
      (g v (covAlong g (fun v => v) (fun _ => Z) v X) (covAlong g (fun v => v) (fun _ => W) v Y) +
      g v Z (covAlong g (fun v => v) (fun w => covAlong g (fun v => v) (fun _ => W) w Y) v X)) := by
    intro X Y
    have e0 : (fun w => fderiv ℝ f w Y) =ᶠ[𝓝 v] fun w =>
        g w (covAlong g (fun v => v) (fun _ => Z) w Y) W +
          g w Z (covAlong g (fun v => v) (fun _ => W) w Y) := by
      filter_upwards [hU.mem_nhds hv] with w hw
      exact H.deriv_g hw (differentiableAt_const Z) (differentiableAt_const W) Y
    have d1 := smooth_diff hU (H.scovY cZ Y) hv
    have d2 := smooth_diff hU (H.scovY cW Y) hv
    have dg := smooth_diff hU hg.smooth hv
    have e1 : fderiv ℝ (fun w => fderiv ℝ f w Y) v X = fderiv ℝ (fderiv ℝ f) v X Y := by
      rw [((smooth_diff hU (smooth_fderiv hU sf) hv).hasFDerivAt.clm_apply
        (hasFDerivAt_const Y v)).fderiv]
      simp
    rw [← e1, e0.fderiv_eq, fderiv_fun_add ((dg.clm_apply d1).clm_apply (differentiableAt_const W))
      ((dg.clm_apply (differentiableAt_const Z)).clm_apply d2), add_apply,
      H.deriv_g hv d1 (differentiableAt_const W) X, H.deriv_g hv (differentiableAt_const Z) d2 X]
  have h1 := key X Y
  have h2 := key Y X
  rw [second_symm hU sf hv X Y, h2] at h1
  have r1 := H.ricci cZ hv X Y
  have r2 := H.ricci cW hv X Y
  simp only [hid] at r1 r2
  rw [← r1, ← r2, hg.symm v hv _ Z]
  simp only [map_sub, sub_apply]
  linarith

theorem fderiv_christoffel_symm (hU : IsOpen U) (hg : MetricOn g U) {v : F} (hv : v ∈ U)
    (X Y Z : F) :
    fderiv ℝ (christoffel g) v X Y Z = fderiv ℝ (christoffel g) v X Z Y := by
  have hd := (smooth_diff hU (smooth_christoffel hU hg.smooth hg.nondeg) hv).hasFDerivAt
  have e1 := ((hd.clm_apply (hasFDerivAt_const Y v)).clm_apply (hasFDerivAt_const Z v))
  have e2 := ((hd.clm_apply (hasFDerivAt_const Z v)).clm_apply (hasFDerivAt_const Y v))
  have e3 : (fun u => christoffel g u Y Z) =ᶠ[𝓝 v] fun u => christoffel g u Z Y := by
    filter_upwards [hU.mem_nhds hv] with u hu using christoffel_symm hU hg.smooth hg.symm hu Y Z
  have := congrArg (fun L : F →L[ℝ] F => L X) (e1.unique (e2.congr_of_eventuallyEq e3))
  simpa using this

/-- First Bianchi identity. -/
theorem curv_bianchi (hU : IsOpen U) (hg : MetricOn g U) {v : F} (hv : v ∈ U) (X Y Z : F) :
    curv (christoffel g) v X Y Z + curv (christoffel g) v Y Z X +
      curv (christoffel g) v Z X Y = 0 := by
  have s := fderiv_christoffel_symm hU hg hv
  have t := christoffel_symm hU hg.smooth hg.symm hv
  simp only [curv]
  rw [s X Z Y, s Y X Z, s Z Y X, t X Z, t Y X, t Z Y]
  abel

/-- The symmetry of the curvature which is used in the first variation. -/
theorem curv_pair (hU : IsOpen U) (hg : MetricOn g U) {v : F} (hv : v ∈ U) (V X Y W : F) :
    g v (curv (christoffel g) v V X Y) W = -g v (curv (christoffel g) v Y W X) V := by
  set A : F → F → F → F → ℝ := fun X Y Z W => g v (curv (christoffel g) v X Y Z) W with hA
  have a1 : ∀ X Y Z W, A X Y Z W = -A Y X Z W := fun X Y Z W => by
    simp only [hA]; rw [curv_anti]; simp
  have a2 : ∀ X Y Z W, A X Y Z W = -A X Y W Z := fun X Y Z W => curv_metric hU hg hv X Y Z W
  have a3 : ∀ X Y Z W, A X Y Z W + A Y Z X W + A Z X Y W = 0 := fun X Y Z W => by
    have := congrArg (fun T => g v T W) (curv_bianchi hU hg hv X Y Z)
    simpa [hA] using this
  change A V X Y W = -A Y W X V
  have b1 := a3 V X Y W
  have b2 := a3 X Y W V
  have b3 := a3 Y W V X
  have b4 := a3 W V X Y
  have c1 := a2 X Y V W
  have c2 := a2 Y V X W
  have c3 := a1 V Y W X
  have c4 := a2 Y W X V
  have c5 := a2 W X Y V
  have c6 := a1 X W V Y
  have c7 := a2 W V Y X
  have c8 := a2 V X W Y
  linarith

end Biharmonic
