-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Jiang.Variation

@[expose] public section
noncomputable section
open Set Filter Topology Module MeasureTheory
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Jiang: Green's formula for the rough Laplacian and the curvature term
-/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The one-form `⟨∇V, W⟩ - ⟨V, ∇W⟩`. -/
def flux (g : F → Bil F) (φ V W : E → F) (u : E) : E →L[ℝ] ℝ :=
  ((g (φ u)).flip (W u)).comp (covAlong g φ V u) - (g (φ u) (V u)).comp (covAlong g φ W u)

theorem flux_apply (g : F → Bil F) (φ V W : E → F) (u Y : E) : flux g φ V W u Y =
    g (φ u) (covAlong g φ V u Y) (W u) - g (φ u) (V u) (covAlong g φ W u Y) := by
  simp [flux]

/-- The vector field dual to `flux`. -/
def fluxVec (h : E → Bil E) (g : F → Bil F) (φ V W : E → F) (u : E) : E :=
  (h u).inverse (flux g φ V W u)

/-- The curvature `R(X, W) Z` as a bilinear map in `X`, `Z`. -/
def curvL (Γ : F → F →L[ℝ] F →L[ℝ] F) (v W : F) : F →L[ℝ] F →L[ℝ] F :=
  (fderiv ℝ Γ v).flip W - fderiv ℝ Γ v W +
    ((ContinuousLinearMap.compL ℝ F F F).flip (Γ v W)).comp (Γ v) -
    ((ContinuousLinearMap.compL ℝ F F F) (Γ v W)).comp (Γ v)

theorem curvL_apply (Γ : F → F →L[ℝ] F →L[ℝ] F) (v W X Z : F) :
    curvL Γ v W X Z = curv Γ v X W Z := by
  simp [curvL, curv]

variable [FiniteDimensional ℝ F] {h : E → Bil E} {g : F → Bil F} {U : Set F} {φ V W : E → F}
  {Ω : Set E}

theorem smooth_flux (H : SMap g U φ Ω) (hV : ContDiffOn ℝ ∞ V Ω) (hW : ContDiffOn ℝ ∞ W Ω) :
    ContDiffOn ℝ ∞ (flux g φ V W) Ω := by
  have s1 : ContDiffOn ℝ ∞ (fun u => (g (φ u)).flip) Ω :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn H.sg
  exact ((s1.clm_apply hW).clm_comp (H.scov hV)).sub ((H.sg.clm_apply hV).clm_comp (H.scov hW))

theorem smooth_fluxVec (hm : MetricOn h Ω) (H : SMap g U φ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) : ContDiffOn ℝ ∞ (fluxVec h g φ V W) Ω :=
  (smooth_inverse hm.smooth hm.nondeg).clm_apply (smooth_flux H hV hW)

/-- Green's formula: the divergence of `fluxVec` is `⟨tr ∇²V, W⟩ - ⟨V, tr ∇²W⟩`. -/
theorem tr_fluxVec (hm : MetricOn h Ω) (H : SMap g U φ Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) {u : E} (hu : u ∈ Ω) :
    tr (covVec (christoffel h) (fluxVec h g φ V W) u) =
      g (φ u) (traceHess h g φ V u) (W u) - g (φ u) (V u) (traceHess h g φ W u) := by
  have hΩ := H.openΩ
  have hnd := hm.nondeg u hu
  have dV := smooth_diff hΩ hV hu
  have dW := smooth_diff hΩ hW hu
  have dg := smooth_diff hΩ H.sg hu
  have dZ := smooth_diff hΩ (smooth_fluxVec hm H hV hW) hu
  set L₁ : F →L[ℝ] ℝ := (g (φ u)).flip (W u) with hL₁
  set L₂ : F →L[ℝ] ℝ := g (φ u) (V u) with hL₂
  set C : E →L[ℝ] E →L[ℝ] ℝ :=
    (g (φ u)).flip.bilinearComp (covAlong g φ W u) (covAlong g φ V u) with hC
  have key : ∀ X Y, h u (covVec (christoffel h) (fluxVec h g φ V W) u X) Y =
      (L₁ (covAlong g φ (fun v => covAlong g φ V v Y) u X -
          covAlong g φ V u (christoffel h u X Y)) -
        L₂ (covAlong g φ (fun v => covAlong g φ W v Y) u X -
          covAlong g φ W u (christoffel h u X Y))) + (C X Y - C Y X) := by
    intro X Y
    have e0 : (fun v => h v (fluxVec h g φ V W v) Y) =ᶠ[𝓝 u] fun v =>
        g (φ v) (covAlong g φ V v Y) (W v) - g (φ v) (V v) (covAlong g φ W v Y) := by
      filter_upwards [hΩ.mem_nhds hu] with v hv
      rw [fluxVec, (hm.nondeg v hv).apply_inverse, flux_apply]
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    have dVY := smooth_diff hΩ (H.scovY hV Y) hu
    have dWY := smooth_diff hΩ (H.scovY hW Y) hu
    rw [deriv_h (smooth_diff hΩ hm.smooth hu)
      (christoffel_compat hΩ hm.smooth hm.symm hm.nondeg hu) dZ (differentiableAt_const Y),
      covVec_const, fderiv_fun_sub ((dg.clm_apply dVY).clm_apply dW)
        ((dg.clm_apply dV).clm_apply dWY), sub_apply, H.deriv_g hu dVY dW, H.deriv_g hu dV dWY]
      at e1
    have e2 : h u (fluxVec h g φ V W u) (christoffel h u X Y) =
        g (φ u) (covAlong g φ V u (christoffel h u X Y)) (W u) -
          g (φ u) (V u) (covAlong g φ W u (christoffel h u X Y)) := by
      rw [fluxVec, hnd.apply_inverse, flux_apply]
    rw [e2] at e1
    simp only [hL₁, hL₂, hC, map_sub, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.bilinearComp_apply]
    linarith
  rw [← metricTrace_end (hm.symm u hu) hnd]
  simp only [key]
  rw [metricTrace_add, metricTrace_sub, metricTrace_sub, metricTrace_map, metricTrace_map,
    ← metricTrace_swap (hm.symm u hu) hnd C, sub_self, add_zero]
  rfl

/-- The curvature term is symmetric. -/
theorem traceCurv_symm (hm : MetricOn h Ω) (H : SMap g U φ Ω) {u : E} (hu : u ∈ Ω) :
    g (φ u) (metricTrace (h u) fun X Y =>
        curv (christoffel g) (φ u) (V u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y)) (W u) =
      -g (φ u) (V u) (traceCurv h g φ W u) := by
  set L : F →L[ℝ] ℝ := (g (φ u)).flip (W u) with hL
  set L' : F →L[ℝ] ℝ := g (φ u) (V u) with hL'
  set D : E →L[ℝ] E →L[ℝ] F :=
    (curvL (christoffel g) (φ u) (W u)).bilinearComp (fderiv ℝ φ u) (fderiv ℝ φ u) with hD
  have hDa : ∀ X Y, D X Y =
      curv (christoffel g) (φ u) (fderiv ℝ φ u X) (W u) (fderiv ℝ φ u Y) := fun X Y => by
    rw [hD, ContinuousLinearMap.bilinearComp_apply, curvL_apply]
  have e1 : traceCurv h g φ W u = metricTrace (h u) fun X Y => D Y X := by
    rw [← metricTrace_swap (hm.symm u hu) (hm.nondeg u hu) D]
    simp only [hDa]; rfl
  change L _ = -L' _
  rw [e1, ← metricTrace_map, ← metricTrace_map, metricTrace, metricTrace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change g (φ u) _ (W u) = -g (φ u) (V u) (D _ _)
  rw [hDa, curv_pair H.openU H.metric (H.maps hu), H.metric.symm _ (H.maps hu) (V u)]

theorem fluxVec_zero {K : Set E} (hK : IsClosed K) (hΩ : IsOpen Ω) (hV : ∀ u ∈ Ω \ K, V u = 0)
    {u : E} (hu : u ∈ Ω \ K) : fluxVec h g φ V W u = 0 := by
  have e : V =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [(hΩ.sdiff hK).mem_nhds hu] with v hv using hV v hv
  have : flux g φ V W u = 0 := by
    ext Y
    rw [flux_apply, covAlong_congr e, covAlong_zero, hV u hu]; simp
  rw [fluxVec, this, map_zero]

end Biharmonic
