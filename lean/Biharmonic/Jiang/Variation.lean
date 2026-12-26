-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Jiang.Along
public import Biharmonic.Jiang.Param
public import Biharmonic.Jiang.Divergence

@[expose] public section
noncomputable section
open Set Filter Topology Module MeasureTheory
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Jiang: derivative in time of the tension field

`Φ : ℝ × E → F` is a map on `I × Ω`. The time derivative of the tension field of `Φ(t, ·)` is
`tr ∇²V + tr R(V, dφ) dφ` for the variation field `V`. -/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Trace of the second covariant derivative of a field along `φ`, with the metric `h`. -/
def traceHess (h : E → Bil E) (g : F → Bil F) (φ V : E → F) (u : E) : F :=
  metricTrace (h u) fun X Y =>
    covAlong g φ (fun v => covAlong g φ V v Y) u X - covAlong g φ V u (christoffel h u X Y)

theorem roughLapOf_eq (h : E → Bil E) (g : F → Bil F) (φ V : E → F) (u : E) :
    roughLapOf h g φ V u = -traceHess h g φ V u := rfl

/-- The trace in the curvature term of the bitension field. -/
def traceCurv (h : E → Bil E) (g : F → Bil F) (φ W : E → F) (u : E) : F :=
  metricTrace (h u) fun X Y =>
    curv (christoffel g) (φ u) (fderiv ℝ φ u X) (W u) (fderiv ℝ φ u Y)

theorem bitensionOf_eq (h : E → Bil E) (g : F → Bil F) (φ : E → F) (u : E) :
    bitensionOf h g φ u =
      traceHess h g φ (tensionOf h g φ) u - traceCurv h g φ (tensionOf h g φ) u := by
  rw [bitensionOf, roughLapOf_eq, neg_neg]; rfl

/-- Tension field of the slices of `Φ`, with the metric of the domain frozen at `u`. -/
def frozen (h : E → Bil E) (g : F → Bil F) (Φ : ℝ × E → F) (u : E) (p : ℝ × E) : F :=
  metricTrace (h u) fun X Y =>
    covAlong g Φ (fun q => fderiv ℝ Φ q (0, Y)) p (0, X) -
      fderiv ℝ Φ p (0, christoffel h u X Y)

/-- Density of the bienergy of the slices. -/
def dens (h : E → Bil E) (g : F → Bil F) (Φ : ℝ × E → F) (p : ℝ × E) : ℝ :=
  1 / 2 * g (Φ p) (frozen h g Φ p.2 p) (frozen h g Φ p.2 p) * volDensity h p.2

variable {h : E → Bil E} {g : F → Bil F} {U : Set F} {φ : E → F} {Ω : Set E}

theorem fderiv_slice (hΩ : IsOpen Ω) {t : ℝ} {u : E} (hu : u ∈ Ω) {W : ℝ × E → F} {w : E → F}
    (hw : ∀ v ∈ Ω, w v = W (t, v)) (hW : DifferentiableAt ℝ W (t, u)) (X : E) :
    fderiv ℝ w u X = fderiv ℝ W (t, u) (0, X) := by
  have e : w =ᶠ[𝓝 u] fun v => W (t, v) := by
    filter_upwards [hΩ.mem_nhds hu] with v hv using hw v hv
  have d : HasFDerivAt (fun v => W (t, v))
      ((fderiv ℝ W (t, u)).comp (ContinuousLinearMap.inr ℝ ℝ E)) u :=
    hW.hasFDerivAt.comp u (hasFDerivAt_prodMk_right t u)
  rw [e.fderiv_eq, d.fderiv]
  simp

theorem cov_slice (hΩ : IsOpen Ω) {t : ℝ} {u : E} (hu : u ∈ Ω) {Φ W : ℝ × E → F} {ψ w : E → F}
    (hψ : ∀ v ∈ Ω, ψ v = Φ (t, v)) (hΦ : DifferentiableAt ℝ Φ (t, u))
    (hw : ∀ v ∈ Ω, w v = W (t, v)) (hW : DifferentiableAt ℝ W (t, u)) (X : E) :
    covAlong g ψ w u X = covAlong g Φ W (t, u) (0, X) := by
  rw [covAlong_eq, covAlong_eq, fderiv_slice hΩ hu hw hW, fderiv_slice hΩ hu hψ hΦ, hψ u hu,
    hw u hu]

variable [FiniteDimensional ℝ F]

section Smooth

theorem smooth_metricTrace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : X → Bil E} {T : X → E → E → W} {s : Set X}
    (hT : ∀ i, ContDiffOn ℝ ∞ (fun x => T x ((k x).inverse (LinearMap.toContinuousLinearMap
      ((finBasis ℝ E).coord i))) (finBasis ℝ E i)) s) :
    ContDiffOn ℝ ∞ (fun x => metricTrace (k x) (T x)) s := by
  unfold metricTrace
  exact ContDiffOn.sum fun i _ => hT i

theorem smooth_dual (hm : MetricOn h Ω) (i : Fin (finrank ℝ E)) : ContDiffOn ℝ ∞ (fun u =>
    (h u).inverse (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i))) Ω :=
  (smooth_inverse hm.smooth hm.nondeg).clm_apply contDiffOn_const

theorem smooth_traceHess (hm : MetricOn h Ω) (H : SMap g U φ Ω) {V : E → F}
    (hV : ContDiffOn ℝ ∞ V Ω) : ContDiffOn ℝ ∞ (traceHess h g φ V) Ω := by
  unfold traceHess
  refine smooth_metricTrace fun i => ?_
  exact ((H.scov (H.scovY hV _)).clm_apply (smooth_dual hm i)).sub ((H.scov hV).clm_apply
    (((smooth_christoffel H.openΩ hm.smooth hm.nondeg).clm_apply (smooth_dual hm i)).clm_apply
      contDiffOn_const))

theorem smooth_tension (hm : MetricOn h Ω) (H : SMap g U φ Ω) :
    ContDiffOn ℝ ∞ (tensionOf h g φ) Ω := by
  unfold tensionOf
  refine smooth_metricTrace fun i => ?_
  exact ((H.scov (H.sdφ _)).clm_apply (smooth_dual hm i)).sub (H.sθ.clm_apply
    (((smooth_christoffel H.openΩ hm.smooth hm.nondeg).clm_apply (smooth_dual hm i)).clm_apply
      contDiffOn_const))

theorem smooth_traceCurv (hm : MetricOn h Ω) (H : SMap g U φ Ω) {W : E → F}
    (hW : ContDiffOn ℝ ∞ W Ω) : ContDiffOn ℝ ∞ (traceCurv h g φ W) Ω := by
  unfold traceCurv
  refine smooth_metricTrace fun i => ?_
  have sX := H.sθ.clm_apply (smooth_dual hm i)
  have sY := H.sdφ (finBasis ℝ E i)
  have sD : ContDiffOn ℝ ∞ (fun v => fderiv ℝ (christoffel g) (φ v)) Ω :=
    (smooth_fderiv H.openU (smooth_christoffel H.openU H.metric.smooth H.metric.nondeg)).comp
      H.smooth H.maps
  exact (((((sD.clm_apply sX).clm_apply hW).clm_apply sY).sub
    (((sD.clm_apply hW).clm_apply sX).clm_apply sY)).add
    ((H.sΓ.clm_apply sX).clm_apply ((H.sΓ.clm_apply hW).clm_apply sY))).sub
    ((H.sΓ.clm_apply hW).clm_apply ((H.sΓ.clm_apply sX).clm_apply sY))

theorem smooth_bitension (hm : MetricOn h Ω) (H : SMap g U φ Ω) :
    ContDiffOn ℝ ∞ (bitensionOf h g φ) Ω := by
  have e : bitensionOf h g φ = fun u =>
      traceHess h g φ (tensionOf h g φ) u - traceCurv h g φ (tensionOf h g φ) u :=
    funext fun u => bitensionOf_eq h g φ u
  rw [e]
  exact (smooth_traceHess hm H (smooth_tension hm H)).sub
    (smooth_traceCurv hm H (smooth_tension hm H))

end Smooth

section Time
variable {I : Set ℝ} {Φ : ℝ × E → F}

theorem snd_maps : MapsTo (Prod.snd : ℝ × E → E) (I ×ˢ Ω) Ω := fun _ hp => hp.2

theorem smooth_frozen (H : SMap g U Φ (I ×ˢ Ω)) (u : E) :
    ContDiffOn ℝ ∞ (frozen h g Φ u) (I ×ˢ Ω) := by
  unfold frozen
  refine smooth_metricTrace fun i => ?_
  exact (H.scovY (H.sdφ _) _).sub (H.sdφ _)

theorem smooth_dens (hΩ : IsOpen Ω) (hm : MetricOn h Ω) (H : SMap g U Φ (I ×ˢ Ω)) :
    ContDiffOn ℝ ∞ (dens h g Φ) (I ×ˢ Ω) := by
  have c0 : ContDiffOn ℝ ∞ (fun _ : ℝ × E => (0 : ℝ)) (I ×ˢ Ω) := contDiffOn_const
  have sf : ContDiffOn ℝ ∞ (fun p : ℝ × E => frozen h g Φ p.2 p) (I ×ˢ Ω) := by
    unfold frozen
    refine smooth_metricTrace (k := fun p : ℝ × E => h p.2) fun i => ?_
    have sd := (smooth_dual hm i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn
      (snd_maps (I := I))
    have sG := (((smooth_christoffel hΩ hm.smooth hm.nondeg).clm_apply
      (smooth_dual hm i)).clm_apply (contDiffOn_const (c := finBasis ℝ E i))).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn (snd_maps (I := I))
    exact ((H.scov (H.sdφ _)).clm_apply (c0.prodMk sd)).sub (H.sθ.clm_apply (c0.prodMk sG))
  exact (contDiffOn_const.mul ((H.sg.clm_apply sf).clm_apply sf)).mul
    ((smooth_volDensity hm.smooth hm.nondeg).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn snd_maps)

/-- The tension field of a slice. -/
theorem tension_slice (hΩ : IsOpen Ω) (H : SMap g U Φ (I ×ˢ Ω)) {t : ℝ} (ht : t ∈ I) {ψ : E → F}
    (hψ : ∀ v ∈ Ω, ψ v = Φ (t, v)) {u : E} (hu : u ∈ Ω) :
    tensionOf h g ψ u = frozen h g Φ u (t, u) := by
  have dΦ : ∀ v ∈ Ω, DifferentiableAt ℝ Φ (t, v) := fun v hv =>
    smooth_diff H.openΩ H.smooth ⟨ht, hv⟩
  unfold tensionOf frozen metricTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  rw [cov_slice hΩ hu hψ (dΦ u hu) (W := fun q => fderiv ℝ Φ q (0, finBasis ℝ E i))
    (fun v hv => fderiv_slice hΩ hv hψ (dΦ v hv) _)
    (smooth_diff H.openΩ (H.sdφ _) ⟨ht, hu⟩), fderiv_slice hΩ hu hψ (dΦ u hu)]

variable {V : E → F}

/-- Derivative in time of the tension field. -/
theorem cov_time (hΩ : IsOpen Ω) (H : SMap g U Φ (I ×ˢ Ω)) (h0 : (0 : ℝ) ∈ I)
    (hφ : ∀ v ∈ Ω, φ v = Φ (0, v)) (hV : ∀ v ∈ Ω, V v = fderiv ℝ Φ (0, v) (1, 0))
    {u : E} (hu : u ∈ Ω) :
    covAlong g Φ (frozen h g Φ u) (0, u) (1, 0) = traceHess h g φ V u +
      metricTrace (h u) fun X Y =>
        curv (christoffel g) (φ u) (V u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) := by
  have hS := H.openΩ
  have hp : ((0 : ℝ), u) ∈ I ×ˢ Ω := ⟨h0, hu⟩
  have dΦ : ∀ v ∈ Ω, DifferentiableAt ℝ Φ (0, v) := fun v hv =>
    smooth_diff hS H.smooth ⟨h0, hv⟩
  have sT := H.sdφ ((1 : ℝ), (0 : E))
  have covV : ∀ v ∈ Ω, ∀ Y, covAlong g φ V v Y =
      covAlong g Φ (fun q => fderiv ℝ Φ q (1, 0)) (0, v) (0, Y) := fun v hv Y =>
    cov_slice hΩ hv hφ (dΦ v hv) hV (smooth_diff hS sT ⟨h0, hv⟩) Y
  have term : ∀ X Y Z : E, covAlong g Φ (fun p => covAlong g Φ (fun q => fderiv ℝ Φ q (0, Y)) p
      (0, X) - fderiv ℝ Φ p (0, Z)) (0, u) (1, 0) =
      (covAlong g φ (fun v => covAlong g φ V v Y) u X - covAlong g φ V u Z) +
        curv (christoffel g) (φ u) (V u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) := by
    intro X Y Z
    rw [covAlong_sub (smooth_diff hS (H.scovY (H.sdφ _) _) hp) (smooth_diff hS (H.sdφ _) hp),
      H.torsion hp (1, 0) (0, Z), ← covV u hu Z]
    have r := H.ricci (H.sdφ ((0 : ℝ), Y)) hp (1, 0) (0, X)
    have e1 : (fun p => covAlong g Φ (fun q => fderiv ℝ Φ q ((0 : ℝ), Y)) p (1, 0)) =ᶠ[𝓝 (0, u)]
        fun p => covAlong g Φ (fun q => fderiv ℝ Φ q ((1 : ℝ), (0 : E))) p (0, Y) := by
      filter_upwards [hS.mem_nhds hp] with p hp using H.torsion hp (1, 0) (0, Y)
    rw [covAlong_congr e1, ← cov_slice hΩ hu hφ (dΦ u hu) (fun v hv => covV v hv Y)
      (smooth_diff hS (H.scovY sT _) hp) X, ← hV u hu, ← hφ u hu,
      ← fderiv_slice hΩ hu hφ (dΦ u hu) X, ← fderiv_slice hΩ hu hφ (dΦ u hu) Y] at r
    rw [eq_add_of_sub_eq r]
    abel
  have e : frozen h g Φ u = fun p => ∑ i, (covAlong g Φ (fun q => fderiv ℝ Φ q
      (0, finBasis ℝ E i)) p (0, (h u).inverse (LinearMap.toContinuousLinearMap
        ((finBasis ℝ E).coord i))) - fderiv ℝ Φ p (0, christoffel h u ((h u).inverse
        (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i))) (finBasis ℝ E i))) := rfl
  rw [e, covAlong_sum _ fun i _ => (smooth_diff hS (H.scovY (H.sdφ _) _) hp).fun_sub
    (smooth_diff hS (H.sdφ _) hp)]
  simp only [term]
  exact Finset.sum_add_distrib

/-- Derivative in time of the density of the bienergy. -/
theorem fderiv_dens (hΩ : IsOpen Ω) (hm : MetricOn h Ω) (H : SMap g U Φ (I ×ˢ Ω))
    (h0 : (0 : ℝ) ∈ I) {u : E} (hu : u ∈ Ω) :
    fderiv ℝ (dens h g Φ) (0, u) (1, 0) =
      g (Φ (0, u)) (covAlong g Φ (frozen h g Φ u) (0, u) (1, 0)) (frozen h g Φ u (0, u)) *
        volDensity h u := by
  have hp : ((0 : ℝ), u) ∈ I ×ˢ Ω := ⟨h0, hu⟩
  have dW := smooth_diff H.openΩ (smooth_frozen (h := h) H u) hp
  have d1 := (smooth_diff H.openΩ (smooth_dens hΩ hm H) hp).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (line_hasDerivAt 0 u)
  have dg : DifferentiableAt ℝ (fun p => g (Φ p) (frozen h g Φ u p) (frozen h g Φ u p)) (0, u) :=
    ((smooth_diff H.openΩ H.sg hp).clm_apply dW).clm_apply dW
  have d2 := ((dg.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul_const
    (volDensity h u)).comp_hasDerivAt (0 : ℝ) (line_hasDerivAt 0 u)
  have e := d1.unique d2
  rw [e]
  simp only [smul_apply, smul_eq_mul, H.deriv_g hp dW dW]
  rw [H.metric.symm _ (H.maps hp) (frozen h g Φ u (0, u))]
  ring

end Time
end Biharmonic
