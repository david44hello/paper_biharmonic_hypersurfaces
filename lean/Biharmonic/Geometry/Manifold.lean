-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Change

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Theorems 1.2 and 1.3 for immersed hypersurfaces of manifolds

`M` and `N` are smooth manifolds without boundary, modelled on `E` and `F`. A pseudo-Riemannian
metric is given by its components in the charts of the atlas. -/

namespace Biharmonic

section Defs
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  [ChartedSpace F N]

variable {F N}

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

variable [FiniteDimensional ℝ E]

/-- Biharmonic: the bitension field vanishes. By Jiang's first variation formula these are the
critical points of the bienergy. -/
def IsBiharmonic (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ u ∈ dom φ e e',
    bitension (gN.coord e') (loc φ e e') u = 0

/-- `⟨H⃗, H⃗⟩` as a function on `M`. -/
def sqMeanM (gN : PseudoMetric F N) (φ : M → N) (p : M) : ℝ :=
  sqMean (gN.coord (chartAt F (φ p))) (loc φ (chartAt E p) (chartAt F (φ p))) (chartAt E p p)

end Defs

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c L : ℝ}

theorem transition_smooth {e e' : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    (he' : e' ∈ atlas E M) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  have h1 := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) he)
  have h2 := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) he')
  exact (h2.comp (h1.mono inter_subset_left) fun x hx => hx.2).contDiffOn

theorem transition_open (e e' : OpenPartialHomeomorph M E) :
    IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
  e.symm.isOpen_inter_preimage e'.open_source

theorem IsoImm.surj {g : E → Bil E} {U V : Set E} {τ : E → E} (T : IsoImm g U τ V) {v : E}
    (hv : v ∈ V) : Function.Surjective (fderiv ℝ τ v) := by
  have hinj : Function.Injective (fderiv ℝ τ v : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun X hX => T.nondeg v hv X fun Y => ?_
    have hX' : fderiv ℝ τ v X = 0 := hX
    rw [induced_apply, hX']; simp
  exact LinearMap.injective_iff_surjective.1 hinj

theorem induced_comp {g : F → Bil F} {φ₁ φ' : E → F} {ψ : E → E} {v : E}
    (d₁ : DifferentiableAt ℝ φ₁ (ψ v)) (d₂ : DifferentiableAt ℝ ψ v) (h : φ' =ᶠ[𝓝 v] φ₁ ∘ ψ) :
    induced (induced g φ₁) ψ v = induced g φ' v := by
  ext X Y
  rw [induced_apply, induced_apply, induced_apply, h.fderiv_eq, h.self_of_nhds,
    fderiv_comp v d₁ d₂]; rfl

namespace ImmersedHypersurface
variable (H : ImmersedHypersurface (E := E) gN φ)
include H

theorem dom_open {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N F} :
    IsOpen (dom φ e e') :=
  e.symm.isOpen_inter_preimage (e'.open_source.preimage H.smooth.continuous)

theorem isoImm {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {e' : OpenPartialHomeomorph N F} (he' : e' ∈ atlas F N) :
    IsoImm (gN.coord e') e'.target (loc φ e e') (dom φ e e') where
  openU := e'.open_target
  openΩ := H.dom_open
  metric := gN.metricOn e' he'
  maps := fun u hu => e'.map_source hu.2
  smooth := by
    have h1 := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) he)
    have h2 := contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, F)) (n := ∞) he')
    have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (φ ∘ e.symm) (dom φ e e') :=
      H.smooth.comp_contMDiffOn (h1.mono inter_subset_left)
    exact (h2.comp h3 fun x hx => hx.2).contDiffOn
  nondeg := H.nondeg e he e' he'

theorem toLocal (hN : gN.ConstantCurvature c) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) {e' : OpenPartialHomeomorph N F} (he' : e' ∈ atlas F N) :
    Hypersurface c (gN.coord e') e'.target (loc φ e e') (dom φ e e') :=
  { H.isoImm he he' with
    codim := H.codim
    curvature := (hN e' he').curvature }

/-- `⟨H⃗, H⃗⟩` does not depend on the charts. -/
theorem sqMean_chart {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {e' : OpenPartialHomeomorph N F} (he' : e' ∈ atlas F N) {u : E} (hu : u ∈ dom φ e e') :
    sqMean (gN.coord e') (loc φ e e') u = sqMeanM (E := E) gN φ (e.symm u) := by
  set p := e.symm u with hp
  set e₁ := chartAt E p with he₁
  set e₁' := chartAt F (φ p) with he₁'
  have m₁ : e₁ ∈ atlas E M := chart_mem_atlas E p
  have m₁' : e₁' ∈ atlas F N := chart_mem_atlas F (φ p)
  have s₁ : p ∈ e₁.source := mem_chart_source E p
  have s₁' : φ p ∈ e₁'.source := mem_chart_source F (φ p)
  have hu₁ : u ∈ dom φ e e₁' := ⟨hu.1, s₁'⟩
  -- change of the chart of `N`
  have T : IsoImm (gN.coord e₁') e₁'.target (e₁' ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' e₁'.source) :=
    { openU := e₁'.open_target
      openΩ := transition_open e' e₁'
      metric := gN.metricOn e₁' m₁'
      maps := fun v hv => e₁'.map_source hv.2
      smooth := transition_smooth he' m₁'
      nondeg := fun v hv => by
        rw [gN.compat e' he' e₁' m₁' v hv]; exact (gN.metricOn e' he').nondeg v hv.1 }
  have hv : loc φ e e' u ∈ e'.target ∩ e'.symm ⁻¹' e₁'.source := by
    refine ⟨e'.map_source hu.2, ?_⟩
    change e'.symm (e' (φ p)) ∈ e₁'.source
    rw [e'.left_inv hu.2]; exact s₁'
  have step1 : sqMean (gN.coord e₁') (loc φ e e₁') u = sqMean (gN.coord e') (loc φ e e') u := by
    refine change_target (H.isoImm he he') T hu hv (gN.compat e' he' e₁' m₁')
      (T.surj hv) ?_
    filter_upwards [H.dom_open.mem_nhds hu] with w hw
    change e₁' (φ (e.symm w)) = e₁' (e'.symm (e' (φ (e.symm w))))
    rw [e'.left_inv hw.2]
  -- change of the chart of `M`
  have I₁ := H.isoImm m₁ m₁'
  have I := H.isoImm he m₁'
  have hO : IsOpen ((e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁') :=
    (transition_open e e₁).inter H.dom_open
  have hmaps : MapsTo (e₁ ∘ e.symm) ((e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁')
      (dom φ e₁ e₁') := by
    intro w hw
    refine ⟨e₁.map_source hw.1.2, ?_⟩
    change φ (e₁.symm (e₁ (e.symm w))) ∈ e₁'.source
    rw [e₁.left_inv hw.1.2]; exact hw.2.2
  have hloc : ∀ w ∈ (e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁',
      loc φ e e₁' =ᶠ[𝓝 w] loc φ e₁ e₁' ∘ (e₁ ∘ e.symm) := by
    intro w hw
    filter_upwards [hO.mem_nhds hw] with x hx
    change e₁' (φ (e.symm x)) = e₁' (φ (e₁.symm (e₁ (e.symm x))))
    rw [e₁.left_inv hx.1.2]
  have hsm : ContDiffOn ℝ ∞ (e₁ ∘ e.symm) ((e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁') :=
    (transition_smooth he m₁).mono inter_subset_left
  have T' : IsoImm (induced (gN.coord e₁') (loc φ e₁ e₁')) (dom φ e₁ e₁') (e₁ ∘ e.symm)
      ((e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁') :=
    { openU := H.dom_open
      openΩ := hO
      metric := ⟨I₁.sind, fun v hv => I₁.isymm hv, I₁.nondeg⟩
      maps := hmaps
      smooth := hsm
      nondeg := fun v hv => by
        rw [induced_comp (smooth_diff I₁.openΩ I₁.smooth (hmaps hv)) (smooth_diff hO hsm hv)
          (hloc v hv)]
        exact I.nondeg v hv.2 }
  have huO : u ∈ (e.target ∩ e.symm ⁻¹' e₁.source) ∩ dom φ e e₁' := ⟨⟨hu.1, s₁⟩, hu₁⟩
  have step2 := change_source I₁ T' huO
    (T'.surj huO) (hloc u huO)
  rw [← step1, step2]; rfl

/-- Local vanishing of the differential of the signed square implies constancy. -/
theorem sqMean_const_of_derivative [PreconnectedSpace M]
    (hdiff : ∀ e ∈ atlas E M, ∀ e' ∈ atlas F N, ∀ u ∈ dom φ e e',
      HasFDerivAt (sqMean (gN.coord e') (loc φ e e')) (0 : E →L[ℝ] ℝ) u) (p q : M) :
    sqMeanM (E := E) (F := F) gN φ p = sqMeanM (E := E) gN φ q := by
  have hlc : IsLocallyConstant (sqMeanM (E := E) gN φ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    set e := chartAt E p
    set e' := chartAt F (φ p)
    have he : e ∈ atlas E M := chart_mem_atlas E p
    have he' : e' ∈ atlas F N := chart_mem_atlas F (φ p)
    have hp : p ∈ e.source := mem_chart_source E p
    have hp' : φ p ∈ e'.source := mem_chart_source F (φ p)
    have hu : e p ∈ dom φ e e' := by
      refine ⟨e.map_source hp, ?_⟩
      change φ (e.symm (e p)) ∈ e'.source
      rw [e.left_inv hp]; exact hp'
    have hd := hdiff e he e' he'
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 H.dom_open _ hu
    have ev : ∀ᶠ q in 𝓝 p, e q ∈ Metric.ball (e p) r :=
      (e.continuousAt hp).eventually_mem (Metric.ball_mem_nhds _ hr)
    filter_upwards [ev, e.open_source.mem_nhds hp] with q h1 h2
    have h3 := H.sqMean_chart he he' (hball h1)
    have h4 := H.sqMean_chart he he' hu
    rw [e.left_inv h2] at h3
    rw [e.left_inv hp] at h4
    rw [← h3, ← h4]
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball (e p) r).isPreconnected
      (fun x hx => (hd x (hball hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (hball hx)).fderiv) h1 (Metric.mem_ball_self hr)
  exact hlc.apply_eq_of_preconnectedSpace p q

/-- The signed square of the mean curvature vector is constant on a connected
hypersurface satisfying the eigenvalue equation under either condition of Theorem 1.3. -/
theorem sqMean_const [PreconnectedSpace M] (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E)
    (hN : gN.ConstantCurvature c) (heq : MeanEquation (E := E) gN φ L)
    (hcase : DefiniteInduced (E := E) gN φ ∨ DiagonalizableShape (E := E) gN φ) (p q : M) :
    sqMeanM (E := E) (F := F) gN φ p = sqMeanM (E := E) gN φ q :=
  H.sqMean_const_of_derivative (fun e he e' he' _ hu =>
    (H.toLocal hN he he').sqMean_deriv hNo hn (heq e he e' he')
      (hcase.imp (fun h => h e he e' he') (fun h => h e he e' he')) hu) p q

/-- **Theorem 1.3**, first part: the gradient of the mean curvature is null. -/
theorem null_gradient (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E)
    (hN : gN.ConstantCurvature c) (heq : MeanEquation (E := E) gN φ L) :
    ForNormals (E := E) gN φ fun ε g f ξ u =>
      induced g f u (grad (induced g f) (meanCurv ε g f ξ) u)
        (grad (induced g f) (meanCurv ε g f ξ) u) = 0 := by
  intro e he e' he' ε ξ O N hs u hu
  exact (H.toLocal hN he he').null_gradient N hs hNo hn (heq e he e' he') hu

/-- **Theorem 1.3**, second part: constant mean curvature if the induced metric is definite or
if each shape operator is diagonalizable over the reals. -/
theorem constant_mean_curvature [PreconnectedSpace M] (hNo : NoMatrixPath)
    (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c) (heq : MeanEquation (E := E) gN φ L)
    (hcase : DefiniteInduced (E := E) gN φ ∨ DiagonalizableShape (E := E) gN φ) :
    ConstantMeanCurvature (E := E) gN φ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · refine ⟨0, fun e he e' he' ε ξ O N hs u hu => (hM.false (e.symm u)).elim⟩
  refine ⟨|sqMeanM (E := E) gN φ p|, fun e he e' he' ε ξ O N hs u hu => ?_⟩
  have h1 := (H.toLocal hN he he').sqMean_eq N hs hu
  rw [H.sqMean_chart he he' (hs hu), H.sqMean_const hNo hn hN heq hcase _ p] at h1
  rw [h1, abs_mul, abs_of_nonneg (sq_nonneg (meanCurv ε _ _ ξ u))]
  have : |ε| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, N.epsq, one_pow]
  rw [this, one_mul]

/-- The two cases at the end of Theorems 1.1 and 1.2, for any signature. -/
theorem minimal_or [PreconnectedSpace M] (hNo : NoMatrixPath)
    (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c) (heq : MeanEquation (E := E) gN φ L)
    (hcase : DefiniteInduced (E := E) gN φ ∨ DiagonalizableShape (E := E) gN φ) :
    IsMinimal (E := E) gN φ ∨ ForNormals (E := E) gN φ fun ε g f ξ u =>
      ε * tr ((shape g f ξ u).comp (shape g f ξ u)) = L := by
  by_cases h0 : ∃ p, sqMeanM (E := E) gN φ p ≠ 0
  · right
    obtain ⟨p, hp⟩ := h0
    intro e he e' he' ε ξ O N hs u hu
    have Hl := H.toLocal hN he he'
    refine Hl.trace_sq N hs hn (heq e he e' he') (fun v hv => Hl.grad_zero N hs hNo hn
      (heq e he e' he') (hcase.imp (fun h => h e he e' he') (fun h => h e he e' he')) hv) hu ?_
    rw [H.sqMean_chart he he' (hs hu), H.sqMean_const hNo hn hN heq hcase _ p]
    exact hp
  · left
    push Not at h0
    intro e he e' he' u hu
    exact (H.toLocal hN he he').meanVec_zero hu (by rw [H.sqMean_chart he he' hu]; exact h0 _)

theorem definite_of_riemannian (hN : gN.ConstantCurvature c) (hR : gN.Riemannian) :
    DefiniteInduced (E := E) gN φ := by
  intro e he e' he'
  refine (H.toLocal hN he he').definite_of_ambient fun v hv X hX => ?_
  by_contra hne
  exact (hR e' he' v hv X hne).ne' hX

/-- **Theorem 1.2.** A connected hypersurface of a Riemannian manifold of constant curvature with
`Δ H⃗ = L H⃗` has constant mean curvature. It is minimal or `|A|² = L`. -/
theorem theorem_1_2 [PreconnectedSpace M] (hNo : NoMatrixPath)
    (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c) (hR : gN.Riemannian)
    (heq : MeanEquation (E := E) gN φ L) :
    ConstantMeanCurvature (E := E) gN φ ∧
      (IsMinimal (E := E) gN φ ∨ ForNormals (E := E) gN φ fun _ g f ξ u =>
        tr ((shape g f ξ u).comp (shape g f ξ u)) = L) := by
  have hd := H.definite_of_riemannian hN hR
  refine ⟨H.constant_mean_curvature hNo hn hN heq (Or.inl hd),
    (H.minimal_or hNo hn hN heq (Or.inl hd)).imp id fun h => ?_⟩
  intro e he e' he' ε ξ O N hs u hu
  have h1 := h e he e' he' ε ξ O N hs u hu
  have h2 := N.unit u hu
  have h3 : ξ u ≠ 0 := by
    intro h0
    rw [h0] at h2
    have : ε = 0 := by simpa using h2.symm
    have h4 := N.epsq
    rw [this] at h4; simp at h4
  have h4 := hR e' he' _ ((H.isoImm he he').maps (hs hu)) _ h3
  rw [h2] at h4
  have h5 : ε = 1 := by nlinarith [N.epsq]
  simp only at h1 ⊢
  rwa [h5, one_mul] at h1

/-- Biharmonic hypersurfaces are the solutions of (1.1) with `L = n c`. -/
theorem biharmonic_iff (hn : finrank ℝ E ≠ 0) (hN : gN.ConstantCurvature c) :
    IsBiharmonic (E := E) gN φ ↔ MeanEquation (E := E) gN φ (finrank ℝ E * c) := by
  constructor
  · intro h e he e' he' u hu
    exact ((H.toLocal hN he he').biharmonic_iff hn hu).1 (h e he e' he' u hu)
  · intro h e he e' he' u hu
    exact ((H.toLocal hN he he').biharmonic_iff hn hu).2 (h e he e' he' u hu)

end ImmersedHypersurface
end Biharmonic
