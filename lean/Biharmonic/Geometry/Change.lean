-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Local

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # the mean curvature vector under changes of coordinates
-/

namespace Biharmonic

section Trace
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem metricTrace_pullback {h h₁ : Bil E} (hnd : Nondeg h) (hnd₁ : Nondeg h₁) {P : E →L[ℝ] E}
    (hP : Function.Surjective P) (hh : ∀ X Y, h X Y = h₁ (P X) (P Y))
    (T : E →L[ℝ] E →L[ℝ] W) :
    metricTrace h (fun X Y => T (P X) (P Y)) = metricTrace h₁ (fun X Y => T X Y) := by
  set b := finBasis ℝ E
  set f : Fin (finrank ℝ E) → (E →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i) with hf
  have hfb : ∀ i Z, f i Z = b.repr Z i := fun i Z => rfl
  have hinv : ∀ φ : E →L[ℝ] ℝ, P (h.inverse (φ.comp P)) = h₁.inverse φ := by
    intro φ
    refine hnd₁.ext fun Z => ?_
    obtain ⟨Z, rfl⟩ := hP Z
    rw [← hh, hnd.apply_inverse, hnd₁.apply_inverse]; rfl
  have hsum : ∀ j, ∑ i, f j (P (b i)) • P (h.inverse (f i)) = h₁.inverse (f j) := by
    intro j
    rw [← hinv, ← sum_dual hnd ((f j).comp P)]
    simp [metricTrace, map_sum]; rfl
  change ∑ i, T (P (h.inverse (f i))) (P (b i)) = ∑ j, T (h₁.inverse (f j)) (b j)
  have l1 : ∀ i, T (P (h.inverse (f i))) (P (b i)) =
      ∑ j, f j (P (b i)) • T (P (h.inverse (f i))) (b j) := by
    intro i
    conv_lhs => rw [← b.sum_repr (P (b i))]
    simp only [map_sum, map_smul, hfb]
  simp only [l1, ← hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_sum, sum_apply]

end Trace

section Christoffel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem christoffel_congr {g g' : F → Bil F} {v : F} (hg : g =ᶠ[𝓝 v] g') :
    christoffel g v = christoffel g' v := by
  simp only [christoffel, koszul, hg.fderiv_eq, hg.self_of_nhds]

end Christoffel

variable {E F F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {g : F → Bil F} {U : Set F} {g₁ : F₁ → Bil F₁} {U₁ : Set F₁}

/-- Transformation law of the Christoffel symbols. -/
theorem IsoImm.christoffel_change {τ : F → F₁} {V : Set F} (T : IsoImm g₁ U₁ τ V) {v : F}
    (hv : v ∈ V) (hsurj : Function.Surjective (fderiv ℝ τ v)) (X Y : F) :
    fderiv ℝ τ v (christoffel (induced g₁ τ) v X Y) =
      fderiv ℝ (fderiv ℝ τ) v X Y +
        christoffel g₁ (τ v) (fderiv ℝ τ v X) (fderiv ℝ τ v Y) := by
  refine (T.metric.nondeg _ (T.maps hv)).ext fun Z => ?_
  obtain ⟨Z, rfl⟩ := hsurj Z
  rw [← induced_apply, ← T.tangential hv, T.cov_dφ hv]; rfl

/-- The second fundamental form as a bilinear map. -/
def secondFFL (g : F → Bil F) (φ : E → F) (u : E) : E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ φ) u +
    ((ContinuousLinearMap.compL ℝ E F F).flip (fderiv ℝ φ u)).comp (pull g φ u) -
    ((ContinuousLinearMap.compL ℝ E E F) (fderiv ℝ φ u)).comp (christoffel (induced g φ) u)

theorem IsoImm.secondFF_eq {φ : E → F} {Ω : Set E} (H : IsoImm g U φ Ω) {u : E} (hu : u ∈ Ω)
    (X Y : E) : secondFF g φ u X Y = secondFFL g φ u X Y := by
  rw [secondFF, H.cov_dφ hu]; simp [secondFFL]

section Target
variable {φ : E → F} {φ₁ : E → F₁} {Ω : Set E} {τ : F → F₁} {V : Set F} {u : E}

/-- Change of coordinates in the ambient space by a local isometry `τ`. -/
theorem change_target (H : IsoImm g U φ Ω) (T : IsoImm g₁ U₁ τ V) (hu : u ∈ Ω) (hv : φ u ∈ V)
    (hiso : ∀ v ∈ V, induced g₁ τ v = g v) (hsurj : Function.Surjective (fderiv ℝ τ (φ u)))
    (hφ : φ₁ =ᶠ[𝓝 u] τ ∘ φ) :
    sqMean g₁ φ₁ u = sqMean g φ u := by
  have cφ : ContinuousAt φ u := (smooth_diff H.openΩ H.smooth hu).continuousAt
  have evV : ∀ᶠ w in 𝓝 u, φ w ∈ V := cφ.eventually_mem (T.openΩ.mem_nhds hv)
  have evΩ : ∀ᶠ w in 𝓝 u, w ∈ Ω := H.openΩ.mem_nhds hu
  have d1 : fderiv ℝ φ₁ =ᶠ[𝓝 u] fun w => (fderiv ℝ τ (φ w)).comp (fderiv ℝ φ w) := by
    filter_upwards [evV, evΩ, hφ.eventuallyEq_nhds] with w h1 h2 h3
    rw [h3.fderiv_eq]
    exact fderiv_comp w (smooth_diff T.openΩ T.smooth h1) (smooth_diff H.openΩ H.smooth h2)
  have i1 : induced g₁ φ₁ =ᶠ[𝓝 u] induced g φ := by
    filter_upwards [d1, evV, hφ] with w h1 h2 h3
    ext X Y
    have h4 := congrArg (fun B : Bil F => B (fderiv ℝ φ w X) (fderiv ℝ φ w Y)) (hiso _ h2)
    simp only [induced_apply] at h4
    rw [induced_apply, induced_apply, h1, h3, ← h4]; rfl
  have hφu : φ₁ u = τ (φ u) := hφ.self_of_nhds
  have d1u : fderiv ℝ φ₁ u = (fderiv ℝ τ (φ u)).comp (fderiv ℝ φ u) := d1.self_of_nhds
  have hΓ : christoffel (induced g₁ τ) (φ u) = christoffel g (φ u) :=
    christoffel_congr (by filter_upwards [T.openΩ.mem_nhds hv] with v hv using hiso v hv)
  have hII : ∀ X Y, secondFF g₁ φ₁ u X Y = fderiv ℝ τ (φ u) (secondFF g φ u X Y) := by
    intro X Y
    have dτ := (smooth_diff T.openΩ T.sθ hv).hasFDerivAt.comp u
      (smooth_diff H.openΩ H.smooth hu).hasFDerivAt
    have ddφ := (smooth_diff H.openΩ H.sθ hu).hasFDerivAt.clm_apply (hasFDerivAt_const Y u)
    have e1 : (fun w => fderiv ℝ φ₁ w Y) =ᶠ[𝓝 u]
        fun w => (fderiv ℝ τ ∘ φ) w (fderiv ℝ φ w Y) := by
      filter_upwards [d1] with w h1
      rw [h1]; rfl
    rw [secondFF, covAlong_apply, e1.fderiv_eq, (dτ.clm_apply ddφ).fderiv, secondFF, H.cov_dφ hu,
      christoffel_congr i1, d1u]
    have h5 := T.christoffel_change hv hsurj (fderiv ℝ φ u X) (fderiv ℝ φ u Y)
    rw [hΓ] at h5
    simp only [pull, hφu, d1u, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, map_sub, h5, zero_apply, map_zero, zero_add,
      Function.comp_apply]
    abel
  have hmv : meanVec g₁ φ₁ u = fderiv ℝ τ (φ u) (meanVec g φ u) := by
    have e : secondFF g₁ φ₁ u = fun X Y => fderiv ℝ τ (φ u) (secondFF g φ u X Y) := by
      funext X Y; exact hII X Y
    rw [meanVec, e, metricTrace_map, i1.self_of_nhds, meanVec, map_smul]
  have h4 := congrArg (fun B : Bil F => B (meanVec g φ u) (meanVec g φ u)) (hiso _ hv)
  simp only [induced_apply] at h4
  rw [sqMean, hmv, hφu, sqMean, ← h4]

end Target

section Source
variable {φ : E → F} {φ₁ : E → F} {Ω O : Set E} {ψ : E → E} {u : E}

/-- Change of the parametrization. -/
theorem change_source (H : IsoImm g U φ₁ Ω) (T : IsoImm (induced g φ₁) Ω ψ O) (hu : u ∈ O)
    (hsurj : Function.Surjective (fderiv ℝ ψ u)) (hφ : φ =ᶠ[𝓝 u] φ₁ ∘ ψ) :
    sqMean g φ u = sqMean g φ₁ (ψ u) := by
  have hv : ψ u ∈ Ω := T.maps hu
  have evO : ∀ᶠ w in 𝓝 u, w ∈ O := T.openΩ.mem_nhds hu
  have d1 : fderiv ℝ φ =ᶠ[𝓝 u] fun w => (fderiv ℝ φ₁ (ψ w)).comp (fderiv ℝ ψ w) := by
    filter_upwards [evO, hφ.eventuallyEq_nhds] with w h2 h3
    rw [h3.fderiv_eq]
    exact fderiv_comp w (smooth_diff H.openΩ H.smooth (T.maps h2))
      (smooth_diff T.openΩ T.smooth h2)
  have i1 : induced g φ =ᶠ[𝓝 u] induced (induced g φ₁) ψ := by
    filter_upwards [d1, hφ] with w h1 h3
    ext X Y
    rw [induced_apply, induced_apply, induced_apply, h1, h3]; rfl
  have hφu : φ u = φ₁ (ψ u) := hφ.self_of_nhds
  have d1u : fderiv ℝ φ u = (fderiv ℝ φ₁ (ψ u)).comp (fderiv ℝ ψ u) := d1.self_of_nhds
  have hII : ∀ X Y, secondFF g φ u X Y =
      secondFFL g φ₁ (ψ u) (fderiv ℝ ψ u X) (fderiv ℝ ψ u Y) := by
    intro X Y
    have dφ := (smooth_diff H.openΩ H.sθ hv).hasFDerivAt.comp u
      (smooth_diff T.openΩ T.smooth hu).hasFDerivAt
    have ddψ := (smooth_diff T.openΩ T.sθ hu).hasFDerivAt.clm_apply (hasFDerivAt_const Y u)
    have e1 : (fun w => fderiv ℝ φ w Y) =ᶠ[𝓝 u]
        fun w => (fderiv ℝ φ₁ ∘ ψ) w (fderiv ℝ ψ w Y) := by
      filter_upwards [d1] with w h1
      rw [h1]; rfl
    rw [secondFF, covAlong_apply, e1.fderiv_eq, (dφ.clm_apply ddψ).fderiv, ← H.secondFF_eq hv,
      secondFF, H.cov_dφ hv, christoffel_congr i1, d1u]
    have h5 := T.christoffel_change hu hsurj X Y
    simp only [pull, hφu, d1u, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, h5, zero_apply, map_zero, zero_add,
      Function.comp_apply]
    abel
  have hmv : meanVec g φ u = meanVec g φ₁ (ψ u) := by
    have e : secondFF g φ u = fun X Y =>
        secondFFL g φ₁ (ψ u) (fderiv ℝ ψ u X) (fderiv ℝ ψ u Y) := by
      funext X Y; exact hII X Y
    have e' : secondFF g φ₁ (ψ u) = fun X Y => secondFFL g φ₁ (ψ u) X Y := by
      funext X Y; exact H.secondFF_eq hv X Y
    rw [meanVec, e, i1.self_of_nhds, meanVec, e',
      metricTrace_pullback (T.nondeg u hu) (H.nondeg _ hv) hsurj
        (fun X Y => induced_apply _ _ _ _ _)]
  rw [sqMean, hmv, hφu, sqMean]

end Source
end Biharmonic
