-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Consequences: the Laplace operator on vector valued functions

`Δ W = - tr ∇dW` for a function `W` on a pseudo-Riemannian manifold with values in a fixed vector
space. We prove that each component is `- div ∇`, that `Δ` is linear and does not depend on the
chart, that it is the rough Laplacian for the flat target, and Beltrami's formula `Δ x = -n H⃗`. -/

namespace Biharmonic

section Coordinates
variable {E V V' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Hessian `∇dW (X,Y) = D²W(X,Y) - dW(Γ(X,Y))` for the Levi-Civita connection of `h`. -/
def hess (h : E → Bil E) (W : E → V) (u X Y : E) : V :=
  fderiv ℝ (fderiv ℝ W) u X Y - fderiv ℝ W u (christoffel h u X Y)

/-- The Hessian as a bilinear map. -/
def hessL (h : E → Bil E) (W : E → V) (u : E) : E →L[ℝ] E →L[ℝ] V :=
  fderiv ℝ (fderiv ℝ W) u -
    ((ContinuousLinearMap.compL ℝ E E V) (fderiv ℝ W u)).comp (christoffel h u)

theorem hessL_apply (h : E → Bil E) (W : E → V) (u X Y : E) :
    hessL h W u X Y = hess h W u X Y := by simp [hessL, hess]

/-- Laplace operator of the metric `h` on vector valued functions, `Δ W = - tr ∇dW`. -/
def lapVec [FiniteDimensional ℝ E] (h : E → Bil E) (W : E → V) (u : E) : V :=
  -metricTrace (h u) (hess h W u)

theorem hess_congr {h : E → Bil E} {W W' : E → V} {u : E} (hW : W =ᶠ[𝓝 u] W') :
    hess h W u = hess h W' u := by
  have h1 : fderiv ℝ W =ᶠ[𝓝 u] fderiv ℝ W' := hW.fderiv
  funext X Y
  rw [hess, hess, h1.fderiv_eq, hW.fderiv_eq]

variable [FiniteDimensional ℝ E] {h : E → Bil E} {W W' : E → V} {Ω : Set E} {u : E}

theorem lapVec_congr (hW : W =ᶠ[𝓝 u] W') : lapVec h W u = lapVec h W' u := by
  rw [lapVec, lapVec, hess_congr hW]

theorem lapVec_add (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) (hW' : ContDiffOn ℝ ∞ W' Ω)
    (hu : u ∈ Ω) : lapVec h (fun v => W v + W' v) u = lapVec h W u + lapVec h W' u := by
  have e1 : fderiv ℝ (fun v => W v + W' v) =ᶠ[𝓝 u] fun v => fderiv ℝ W v + fderiv ℝ W' v := by
    filter_upwards [hΩ.mem_nhds hu] with v hv
    exact fderiv_fun_add (smooth_diff hΩ hW hv) (smooth_diff hΩ hW' hv)
  have e2 : hess h (fun v => W v + W' v) u = fun X Y => hess h W u X Y + hess h W' u X Y := by
    funext X Y
    rw [hess, e1.fderiv_eq, e1.self_of_nhds, fderiv_fun_add
      (smooth_diff hΩ (smooth_fderiv hΩ hW) hu) (smooth_diff hΩ (smooth_fderiv hΩ hW') hu)]
    simp only [hess, add_apply]
    abel
  rw [lapVec, e2, metricTrace_add, lapVec, lapVec, neg_add]

/-- `Δ` commutes with linear maps of the target. -/
theorem lapVec_map (ℓ : V →L[ℝ] V') (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) (hu : u ∈ Ω) :
    lapVec h (fun v => ℓ (W v)) u = ℓ (lapVec h W u) := by
  have e1 : fderiv ℝ (fun v => ℓ (W v)) =ᶠ[𝓝 u]
      fun v => ContinuousLinearMap.compL ℝ E V V' ℓ (fderiv ℝ W v) := by
    filter_upwards [hΩ.mem_nhds hu] with v hv
    exact (ℓ.hasFDerivAt.comp v (smooth_diff hΩ hW hv).hasFDerivAt).fderiv
  have e2 := ((ContinuousLinearMap.compL ℝ E V V' ℓ).hasFDerivAt.comp u
    (smooth_diff hΩ (smooth_fderiv hΩ hW) hu).hasFDerivAt).fderiv
  have e3 : hess h (fun v => ℓ (W v)) u = fun X Y => ℓ (hess h W u X Y) := by
    funext X Y
    have e4 := congrArg (fun T : E →L[ℝ] E →L[ℝ] V' => T X Y) (e1.fderiv_eq.trans e2)
    rw [hess, e1.self_of_nhds, hess, map_sub]
    exact congrArg₂ _ e4 rfl
  rw [lapVec, e3, metricTrace_map, lapVec, map_neg]

theorem lapVec_smul (r : ℝ) (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) (hu : u ∈ Ω) :
    lapVec h (fun v => r • W v) u = r • lapVec h W u :=
  lapVec_map (r • ContinuousLinearMap.id ℝ V) hΩ hW hu

/-- On real functions `Δ` is `- div ∇`. -/
theorem lapVec_eq_lapl {f : E → ℝ} (hΩ : IsOpen Ω) (hh : MetricOn h Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : u ∈ Ω) : lapVec h f u = lapl h f u := by
  have sf := smooth_fderiv hΩ hf
  have sgr : ContDiffOn ℝ ∞ (grad h f) Ω := (smooth_inverse hh.smooth hh.nondeg).clm_apply sf
  have key : ∀ X Y, h u (covVec (christoffel h) (grad h f) u X) Y = hess h f u X Y := by
    intro X Y
    have e0 : (fun v => h v (grad h f v) Y) =ᶠ[𝓝 u] fun v => fderiv ℝ f v Y := by
      filter_upwards [hΩ.mem_nhds hu] with v hv using (hh.nondeg v hv).apply_inverse _ _
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    rw [deriv_h (smooth_diff hΩ hh.smooth hu)
      (christoffel_compat hΩ hh.smooth hh.symm hh.nondeg hu)
      (smooth_diff hΩ sgr hu) (differentiableAt_const Y), covVec_const,
      ((smooth_diff hΩ sf hu).hasFDerivAt.clm_apply (hasFDerivAt_const Y u)).fderiv] at e1
    have e2 : h u (grad h f u) (christoffel h u X Y) = fderiv ℝ f u (christoffel h u X Y) :=
      (hh.nondeg u hu).apply_inverse _ _
    rw [e2] at e1
    simp at e1
    rw [hess]
    linarith
  have hsymm : ∀ X Y, hess h f u X Y = hess h f u Y X := fun X Y => by
    rw [hess, hess, second_symm hΩ hf hu, christoffel_symm hΩ hh.smooth hh.symm hu]
  have e : hess h f u = fun X Y => h u (covVec (christoffel h) (grad h f) u X) Y := by
    funext X Y; exact (key X Y).symm
  rw [lapVec, e, metricTrace_tr (hh.nondeg u hu)
    (fun X Y => by rw [key, hsymm, ← key, hh.symm u hu]), lapl]

/-- Each component of `Δ W` is `- div ∇` of the component of `W`. -/
theorem lapVec_component (ℓ : V →L[ℝ] ℝ) (hΩ : IsOpen Ω) (hh : MetricOn h Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) (hu : u ∈ Ω) :
    ℓ (lapVec h W u) = lapl h (fun v => ℓ (W v)) u := by
  rw [← lapVec_map ℓ hΩ hW hu]
  exact lapVec_eq_lapl hΩ hh (ℓ.contDiff.comp_contDiffOn hW) hu

/-- Change of coordinates by a local isometry `ψ`. -/
theorem lapVec_change {h₁ : E → Bil E} {W₁ : E → V} {ψ : E → E} {O : Set E}
    (T : IsoImm h₁ Ω ψ O) (hW₁ : ContDiffOn ℝ ∞ W₁ Ω) (hu : u ∈ O)
    (hiso : ∀ v ∈ O, induced h₁ ψ v = h v) (hW : W =ᶠ[𝓝 u] W₁ ∘ ψ) :
    lapVec h W u = lapVec h₁ W₁ (ψ u) := by
  have hv : ψ u ∈ Ω := T.maps hu
  have hsurj := T.surj hu
  have sD := smooth_fderiv T.openU hW₁
  have d1 : fderiv ℝ W =ᶠ[𝓝 u] fun w => (fderiv ℝ W₁ (ψ w)).comp (fderiv ℝ ψ w) := by
    filter_upwards [T.openΩ.mem_nhds hu, hW.eventuallyEq_nhds] with w h2 h3
    rw [h3.fderiv_eq]
    exact fderiv_comp w (smooth_diff T.openU hW₁ (T.maps h2)) (smooth_diff T.openΩ T.smooth h2)
  have d1u : fderiv ℝ W u = (fderiv ℝ W₁ (ψ u)).comp (fderiv ℝ ψ u) := d1.self_of_nhds
  have hΓ : christoffel h u = christoffel (induced h₁ ψ) u :=
    christoffel_congr (by filter_upwards [T.openΩ.mem_nhds hu] with v hv using (hiso v hv).symm)
  have hH : hess h W u = fun X Y =>
      hessL h₁ W₁ (ψ u) (fderiv ℝ ψ u X) (fderiv ℝ ψ u Y) := by
    funext X Y
    have a1 := (smooth_diff T.openU sD hv).hasFDerivAt.comp u
      (smooth_diff T.openΩ T.smooth hu).hasFDerivAt
    have a2 := (smooth_diff T.openΩ T.sθ hu).hasFDerivAt
    have a3 := congrArg (fun S : E →L[ℝ] E →L[ℝ] V => S X Y)
      (d1.fderiv_eq.trans (a1.clm_comp a2).fderiv)
    have h5 := T.christoffel_change hu hsurj X Y
    rw [hess, a3, d1u, hΓ, hessL_apply, hess]
    simp only [ContinuousLinearMap.comp_apply, h5, map_add]
    simp
  have e' : hess h₁ W₁ (ψ u) = fun X Y => hessL h₁ W₁ (ψ u) X Y := by
    funext X Y; exact (hessL_apply _ _ _ _ _).symm
  have hnd : Nondeg (h u) := hiso u hu ▸ T.nondeg u hu
  rw [lapVec, hH, metricTrace_pullback hnd (T.metric.nondeg _ hv) hsurj
    (fun X Y => by rw [← hiso u hu, induced_apply]), lapVec, e']

end Coordinates

section Flat
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {φ W : E → V} {Ω : Set E} {u : E}

/-- For a flat ambient space the rough Laplacian along `φ` is the Laplacian of the induced metric
on vector valued functions. -/
theorem roughLap_flat (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) (hu : u ∈ Ω) :
    roughLap (flat V) φ W u = lapVec (induced (flat V) φ) W u := by
  have e : covAlong2 (flat V) φ W u = hess (induced (flat V) φ) W u := by
    funext X Y
    have e1 : (fun v => covAlong (flat V) φ W v Y) = fun v => fderiv ℝ W v Y :=
      funext fun v => flat_cov φ W v Y
    rw [covAlong2, e1, flat_cov, flat_cov, ((smooth_diff hΩ (smooth_fderiv hΩ hW)
      hu).hasFDerivAt.clm_apply (hasFDerivAt_const Y u)).fderiv, hess]
    simp
  rw [roughLap, e, lapVec]

/-- **Beltrami's formula** `Δ x = -n H⃗` for the position vector `x = φ`. -/
theorem beltrami [FiniteDimensional ℝ V] (H : IsoImm (flat V) univ φ Ω) (hu : u ∈ Ω) :
    lapVec (induced (flat V) φ) φ u = -((finrank ℝ E : ℝ) • meanVec (flat V) φ u) := by
  have e : hess (induced (flat V) φ) φ u = secondFF (flat V) φ u := by
    funext X Y
    rw [secondFF, H.cov_dφ hu, hess, pull, flat_christoffel]
    simp
  rw [lapVec, e, meanVec, smul_smul]
  by_cases hn : finrank ℝ E = 0
  · have : metricTrace (induced (flat V) φ u) (secondFF (flat V) φ u) = 0 := by
      have : IsEmpty (Fin (finrank ℝ E)) := by rw [hn]; infer_instance
      exact Finset.sum_of_isEmpty _
    rw [this, smul_zero]
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

end Flat

section Manifold
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Laplace operator of a pseudo-Riemannian manifold `(M, gM)` on functions with values in the
vector space `V`, computed in the preferred chart at the point. -/
def PseudoMetric.lap (gM : PseudoMetric E M) (W : M → V) (p : M) : V :=
  lapVec (gM.coord (chartAt E p)) (W ∘ (chartAt E p).symm) (chartAt E p p)

variable [IsManifold 𝓘(ℝ, E) ∞ M] {gM : PseudoMetric E M} {W W' : M → V}

theorem smooth_chart (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) : ContDiffOn ℝ ∞ (W ∘ e.symm) e.target :=
  (hW.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) he))).contDiffOn

/-- The Laplace operator may be computed in any chart of the atlas. -/
theorem PseudoMetric.lap_chart (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {u : E} (hu : u ∈ e.target) :
    lapVec (gM.coord e) (W ∘ e.symm) u = gM.lap W (e.symm u) := by
  set e₁ := chartAt E (e.symm u) with he₁
  have m₁ : e₁ ∈ atlas E M := chart_mem_atlas E _
  have s₁ : e.symm u ∈ e₁.source := mem_chart_source E _
  have T : IsoImm (gM.coord e₁) e₁.target (e₁ ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' e₁.source) :=
    { openU := e₁.open_target
      openΩ := transition_open e e₁
      metric := gM.metricOn e₁ m₁
      maps := fun v hv => e₁.map_source hv.2
      smooth := transition_smooth he m₁
      nondeg := fun v hv => by
        rw [gM.compat e he e₁ m₁ v hv]; exact (gM.metricOn e he).nondeg v hv.1 }
  refine lapVec_change T (smooth_chart hW m₁) ⟨hu, s₁⟩ (gM.compat e he e₁ m₁) ?_
  filter_upwards [T.openΩ.mem_nhds ⟨hu, s₁⟩] with w hw
  change W (e.symm w) = W (e₁.symm (e₁ (e.symm w)))
  rw [e₁.left_inv hw.2]

/-- In each chart the components of `Δ W` are `- div ∇` of the components of `W`. -/
theorem PseudoMetric.lap_component (ℓ : V →L[ℝ] ℝ) (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {u : E} (hu : u ∈ e.target) :
    ℓ (gM.lap W (e.symm u)) = lapl (gM.coord e) (fun v => ℓ (W (e.symm v))) u := by
  rw [← gM.lap_chart hW he hu]
  exact lapVec_component ℓ e.open_target (gM.metricOn e he) (smooth_chart hW he) hu

theorem PseudoMetric.lap_add (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W)
    (hW' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W') (p : M) :
    gM.lap (fun q => W q + W' q) p = gM.lap W p + gM.lap W' p :=
  lapVec_add (chartAt E p).open_target (smooth_chart hW (chart_mem_atlas E p))
    (smooth_chart hW' (chart_mem_atlas E p)) (mem_chart_target E p)

theorem PseudoMetric.lap_smul (r : ℝ) (hW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ W) (p : M) :
    gM.lap (fun q => r • W q) p = r • gM.lap W p :=
  lapVec_smul r (chartAt E p).open_target (smooth_chart hW (chart_mem_atlas E p))
    (mem_chart_target E p)

end Manifold
end Biharmonic
