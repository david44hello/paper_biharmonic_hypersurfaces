-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry.Inputs

@[expose] public section
noncomputable section
open Set Filter Topology Module MeasureTheory
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Jiang: volume density and the divergence theorem in coordinates
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of `h(T ·, ·)` with respect to `h`, for any endomorphism `T`. -/
theorem metricTrace_end {h : Bil E} (hs : ∀ X Y, h X Y = h Y X) (hnd : Nondeg h)
    (T : E →L[ℝ] E) : metricTrace h (fun X Y => h (T X) Y) = tr T := by
  have e : ∀ X Y, h (T X) Y = (h.comp T) X Y := fun X Y => rfl
  simp only [e]
  rw [metricTrace_swap hs hnd, tr_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change h (T _) _ = _
  rw [hs, hnd.apply_inverse]
  rfl

/-! ### Derivative of the determinant -/

/-- Determinant of a continuous endomorphism. -/
def edet (T : E →L[ℝ] E) : ℝ := LinearMap.det (T : E →ₗ[ℝ] E)

theorem edet_eq (T : E →L[ℝ] E) :
    edet T = (LinearMap.toMatrix (finBasis ℝ E) (finBasis ℝ E) (T : E →ₗ[ℝ] E)).det :=
  (LinearMap.det_toMatrix _ _).symm

theorem edet_one : edet (1 : E →L[ℝ] E) = 1 := by
  change LinearMap.det (1 : E →ₗ[ℝ] E) = 1
  exact map_one _

theorem contDiffOn_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) s := by
  simp only [Matrix.det_apply]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => hM _ _).const_smul _

theorem edet_contDiff : ContDiff ℝ ∞ (edet (E := E)) := by
  have e : (edet (E := E)) = fun T => (Matrix.of fun i j =>
      (finBasis ℝ E).coord i (T (finBasis ℝ E j))).det := by
    funext T
    rw [edet_eq]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [e, ← contDiffOn_univ]
  refine contDiffOn_det fun i j => ?_
  exact ((LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)).contDiff.comp
    ((ContinuousLinearMap.apply ℝ E (finBasis ℝ E j)).contDiff)).contDiffOn

/-- The derivative of the determinant at the identity is the trace. -/
theorem hasFDerivAt_edet_one : HasFDerivAt (edet (E := E)) trL 1 := by
  have d := ((edet_contDiff (E := E)).differentiable (by simp) 1).hasFDerivAt
  have key : fderiv ℝ (edet (E := E)) 1 = trL := by
    ext T
    have h1 : HasDerivAt (fun t : ℝ => (1 : E →L[ℝ] E) + t • T) T 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T).const_add 1
    have d' : HasFDerivAt (edet (E := E)) (fderiv ℝ (edet (E := E)) 1)
        ((fun t : ℝ => (1 : E →L[ℝ] E) + t • T) 0) := by simpa using d
    have h2 := d'.comp_hasDerivAt (0 : ℝ) h1
    set M := LinearMap.toMatrix (finBasis ℝ E) (finBasis ℝ E) (T : E →ₗ[ℝ] E) with hM
    set p : Polynomial ℝ := Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)
      with hp
    have h3 : ∀ t : ℝ, edet ((1 : E →L[ℝ] E) + t • T) = p.eval t := by
      intro t
      have e1 : LinearMap.toMatrix (finBasis ℝ E) (finBasis ℝ E)
          (((1 : E →L[ℝ] E) + t • T : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • M := by
        have : (((1 : E →L[ℝ] E) + t • T : E →L[ℝ] E) : E →ₗ[ℝ] E) =
            LinearMap.id + t • (T : E →ₗ[ℝ] E) := by ext; rfl
        rw [this, map_add, map_smul, LinearMap.toMatrix_id]
      rw [edet_eq, e1, hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    have h4 : (fun t : ℝ => edet ((1 : E →L[ℝ] E) + t • T)) = fun t => p.eval t := funext h3
    have h5 : HasDerivAt (fun t : ℝ => p.eval t) (p.derivative.eval 0) 0 := p.hasDerivAt 0
    have h6 : HasDerivAt (fun t : ℝ => edet ((1 : E →L[ℝ] E) + t • T))
        (fderiv ℝ (edet (E := E)) 1 T) 0 := h2
    rw [h4] at h6
    rw [h6.unique h5, hp, Matrix.derivative_det_one_add_X_smul, hM, trL_apply, tr,
      LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E)]
  rwa [key] at d

/-! ### The volume density -/

variable {h : E → Bil E} {Ω : Set E}

theorem volDensity_eq {u : E} (hnd : Nondeg (h u)) (v : E) :
    volDensity h v = volDensity h u * √|edet ((h u).inverse.comp (h v))| := by
  have key : (Matrix.of fun i j => h v (finBasis ℝ E i) (finBasis ℝ E j)) =
      (LinearMap.toMatrix (finBasis ℝ E) (finBasis ℝ E)
        (((h u).inverse.comp (h v) : E →L[ℝ] E) : E →ₗ[ℝ] E)).transpose *
      (Matrix.of fun i j => h u (finBasis ℝ E i) (finBasis ℝ E j)) := by
    ext i j
    have e1 : h v (finBasis ℝ E i) (finBasis ℝ E j) =
        h u (((h u).inverse.comp (h v)) (finBasis ℝ E i)) (finBasis ℝ E j) := by
      rw [ContinuousLinearMap.comp_apply, hnd.apply_inverse]
    have e2 := ((finBasis ℝ E).sum_repr (((h u).inverse.comp (h v)) (finBasis ℝ E i))).symm
    rw [Matrix.of_apply, e1, e2, map_sum, sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Matrix.of_apply]
    rfl
  rw [volDensity, volDensity, key, Matrix.det_mul, Matrix.det_transpose, ← edet_eq, abs_mul,
    Real.sqrt_mul (abs_nonneg _), mul_comm]

theorem volDensity_ne {u : E} (hnd : Nondeg (h u)) : volDensity h u ≠ 0 := by
  rw [volDensity]
  refine (Real.sqrt_pos.2 (abs_pos.2 ?_)).ne'
  intro h0
  obtain ⟨c, hc, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hc
  have h2 : ∑ i, c i • finBasis ℝ E i = 0 := by
    refine hnd _ fun Y => ?_
    rw [← (finBasis ℝ E).sum_repr Y, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h3 := congrFun h1 j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at h3
    rw [map_smul, map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul, h3, mul_zero]
  funext i
  exact Fintype.linearIndependent_iff.1 (finBasis ℝ E).linearIndependent c h2 i

theorem smooth_volDensity (hh : ContDiffOn ℝ ∞ h Ω) (hnd : ∀ u ∈ Ω, Nondeg (h u)) :
    ContDiffOn ℝ ∞ (volDensity h) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun u => (Matrix.of fun i j =>
      h u (finBasis ℝ E i) (finBasis ℝ E j)).det) Ω :=
    contDiffOn_det fun i j => (hh.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h0 : ∀ u ∈ Ω, (Matrix.of fun i j => h u (finBasis ℝ E i) (finBasis ℝ E j)).det ≠ 0 := by
    intro u hu h2
    apply volDensity_ne (hnd u hu)
    rw [volDensity, h2]; simp
  intro u hu
  exact ((h1 u hu).abs (h0 u hu)).sqrt (abs_pos.2 (h0 u hu)).ne'

/-- The volume density is parallel. -/
theorem fderiv_volDensity (hΩ : IsOpen Ω) (hm : MetricOn h Ω) {u : E} (hu : u ∈ Ω) (X : E) :
    fderiv ℝ (volDensity h) u X = volDensity h u * tr (christoffel h u X) := by
  have hnd := hm.nondeg u hu
  set S : E → E →L[ℝ] E := fun v => (h u).inverse.comp (h v) with hS
  have S1 : S u = 1 := by
    ext Y
    refine hnd.ext fun Z => ?_
    simp only [hS, ContinuousLinearMap.comp_apply, hnd.apply_inverse]
    rfl
  have dh := (smooth_diff hΩ hm.smooth hu).hasFDerivAt
  have dS : HasFDerivAt S ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (h u).inverse).comp
      (fderiv ℝ h u)) u :=
    ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (h u).inverse).hasFDerivAt).comp u dh
  have dd : HasFDerivAt (fun v => edet (S v)) (trL.comp
      ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (h u).inverse).comp (fderiv ℝ h u))) u := by
    have : HasFDerivAt (edet (E := E)) trL (S u) := by rw [S1]; exact hasFDerivAt_edet_one
    exact this.comp u dS
  have d1 : edet (S u) = 1 := by rw [S1, edet_one]
  have ev : volDensity h =ᶠ[𝓝 u] fun v => volDensity h u * √(edet (S v)) := by
    have : ∀ᶠ v in 𝓝 u, 0 < edet (S v) :=
      dd.continuousAt.eventually (lt_mem_nhds (show 0 < edet (S u) by rw [d1]; exact one_pos))
    filter_upwards [this] with v hv
    rw [volDensity_eq hnd v, abs_of_pos hv]
  have ds := (dd.sqrt (by rw [d1]; exact one_ne_zero)).const_mul (volDensity h u)
  rw [ev.fderiv_eq, ds.fderiv]
  have t1 : tr ((h u).inverse.comp (fderiv ℝ h u X)) = 2 * tr (christoffel h u X) := by
    have e1 : tr ((h u).inverse.comp (fderiv ℝ h u X)) =
        metricTrace (h u) (fun Y Z => h u (((h u).inverse.comp (fderiv ℝ h u X)) Y) Z) :=
      (metricTrace_end (hm.symm u hu) hnd _).symm
    have e2 : (fun Y Z => h u (((h u).inverse.comp (fderiv ℝ h u X)) Y) Z) = fun Y Z =>
        h u (christoffel h u X Y) Z + (h u).flip.comp (christoffel h u X) Z Y := by
      funext Y Z
      rw [ContinuousLinearMap.comp_apply, hnd.apply_inverse,
        christoffel_compat hΩ hm.smooth hm.symm hm.nondeg hu]
      rfl
    have e3 := metricTrace_swap (hm.symm u hu) hnd ((h u).flip.comp (christoffel h u X))
    have e4 : (fun Y Z => (h u).flip.comp (christoffel h u X) Y Z) =
        fun Y Z => h u (christoffel h u X Y) Z := by
      funext Y Z
      exact hm.symm u hu _ _
    rw [e1, e2, metricTrace_add, ← e3, e4, metricTrace_end (hm.symm u hu) hnd]
    ring
  simp only [smul_apply, ContinuousLinearMap.comp_apply, trL_apply, d1, Real.sqrt_one, smul_eq_mul]
  change volDensity h u * (1 / (2 * 1) * tr ((h u).inverse.comp (fderiv ℝ h u X))) = _
  rw [t1]; ring

/-- Divergence of a vector field in coordinates. -/
theorem tr_fderiv_density (hΩ : IsOpen Ω) (hm : MetricOn h Ω) {u : E} (hu : u ∈ Ω) {Z : E → E}
    (hZ : DifferentiableAt ℝ Z u) : tr (fderiv ℝ (fun v => volDensity h v • Z v) u) =
      volDensity h u * tr (covVec (christoffel h) Z u) := by
  have dv := (smooth_diff hΩ (smooth_volDensity hm.smooth hm.nondeg) hu).hasFDerivAt
  have e : covVec (christoffel h) Z u = fderiv ℝ Z u + christoffel h u (Z u) := by
    ext X
    rw [covVec_apply, christoffel_symm hΩ hm.smooth hm.symm hu X]; rfl
  rw [(dv.fun_smul hZ.hasFDerivAt).fderiv, tr_add, tr_smul, tr_smulRight,
    fderiv_volDensity hΩ hm hu, e, tr_add]
  ring

/-! ### The divergence theorem for fields with compact support -/

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_tr_fderiv {μ : Measure E} [μ.IsAddHaarMeasure] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hc : HasCompactSupport Z) : ∫ u, tr (fderiv ℝ Z u) ∂μ = 0 := by
  have dZ : Differentiable ℝ Z := hZ.differentiable (by simp)
  have cZ : Continuous (fderiv ℝ Z) := hZ.continuous_fderiv (by simp)
  have int : ∀ i, Integrable (fun u => (finBasis ℝ E).coord i (fderiv ℝ Z u (finBasis ℝ E i))) μ := by
    intro i
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)).continuous.comp
        (cZ.clm_apply continuous_const)
    · refine (hc.fderiv (𝕜 := ℝ)).mono' (subset_trans ?_ subset_closure)
      intro u hu h0
      apply hu
      simp only [h0, zero_apply, map_zero]
  simp only [tr_eq_sum]
  rw [integral_finsetSum _ fun i _ => int i]
  refine Finset.sum_eq_zero fun i _ => ?_
  set f : E → ℝ := fun u => (finBasis ℝ E).coord i (Z u) with hf
  have df : ∀ u, fderiv ℝ f u (finBasis ℝ E i) =
      (finBasis ℝ E).coord i (fderiv ℝ Z u (finBasis ℝ E i)) := by
    intro u
    have := ((LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)).hasFDerivAt).comp u
      (dZ u).hasFDerivAt
    have h2 : HasFDerivAt f _ u := this
    rw [h2.fderiv]; rfl
  have fd : Differentiable ℝ f := fun u =>
    ((LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)).differentiableAt).comp u (dZ u)
  have fi : Integrable f μ := by
    refine fd.continuous.integrable_of_hasCompactSupport (hc.mono' (subset_trans ?_ subset_closure))
    intro u hu h0
    exact hu (by simp only [hf, h0, map_zero])
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℝ))
    (g := f) (v := finBasis ℝ E i) (by simp) (by simpa [df] using int i) (by simpa using fi)
    (fun _ _ => differentiableAt_const _) (fun u _ => fd u)
  simpa [df] using this

/-- Divergence theorem for a field on `Ω` which vanishes outside the compact set `K`. -/
theorem setIntegral_tr_fderiv {μ : Measure E} [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {Z : E → E} (hZ : ContDiffOn ℝ 1 Z Ω)
    (h0 : ∀ u ∈ Ω \ K, Z u = 0) : ∫ u in K, tr (fderiv ℝ Z u) ∂μ = 0 := by
  set Z' : E → E := K.indicator Z with hZ'
  have e1 : ∀ u ∈ Ω, Z' =ᶠ[𝓝 u] Z := by
    intro u hu
    filter_upwards [hΩ.mem_nhds hu] with v hv
    by_cases hvK : v ∈ K
    · exact indicator_of_mem hvK _
    · rw [hZ', indicator_of_notMem hvK, h0 v ⟨hv, hvK⟩]
  have e2 : ∀ u ∉ K, Z' =ᶠ[𝓝 u] fun _ => 0 := by
    intro u hu
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hu] with v hv
    exact indicator_of_notMem hv _
  have s : ContDiff ℝ 1 Z' := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ K
    · exact (hZ.contDiffAt (hΩ.mem_nhds (hKΩ hu))).congr_of_eventuallyEq (e1 u (hKΩ hu))
    · exact contDiffAt_const.congr_of_eventuallyEq (e2 u hu)
  have hc : HasCompactSupport Z' := HasCompactSupport.intro hK fun u hu => indicator_of_notMem hu _
  rw [← integral_tr_fderiv (μ := μ) s hc, ← integral_indicator hK.measurableSet]
  congr 1
  funext u
  by_cases hu : u ∈ K
  · rw [indicator_of_mem hu, (e1 u (hKΩ hu)).fderiv_eq]
  · rw [indicator_of_notMem hu, (e2 u hu).fderiv_eq]
    simp [tr]

end Biharmonic
