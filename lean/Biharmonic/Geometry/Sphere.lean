-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Scalar

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # the unit sphere, Theorem 1.1, and a nonzero example
-/

namespace Biharmonic

section Flat
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {V}

@[simp] theorem flat_apply (v X Y : V) : flat V v X Y = inner ℝ X Y := rfl

theorem flat_metricOn : MetricOn (flat V) univ where
  smooth := contDiffOn_const
  symm _ _ _ _ := real_inner_comm _ _
  nondeg _ _ X hX := inner_self_eq_zero.1 (hX X)

theorem flat_christoffel : christoffel (flat V) = 0 := by
  funext v
  have : koszul (flat V) v = 0 := by
    have h0 : fderiv ℝ (flat V) v = 0 := by
      have : flat V = fun _ => innerSL ℝ := rfl
      rw [this, fderiv_fun_const]
    ext X Y Z
    rw [koszul_apply, h0]; simp
  rw [christoffel, this]; simp

theorem flat_curv : ConstCurvMetric 0 (flat V) univ :=
  { flat_metricOn with
    curvature := fun v _ X Y Z => by
      have h0 : fderiv ℝ (0 : V → V →L[ℝ] V →L[ℝ] V) v = 0 := by
        rw [fderiv_zero]; rfl
      rw [flat_christoffel, curv, h0]; simp }

theorem flat_cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ W : E → V) (u X : E) :
    covAlong (flat V) φ W u X = fderiv ℝ W u X := by
  rw [covAlong, flat_christoffel]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V]

/-- Parametrizations of open sets of the unit sphere. -/
structure SpherePatch (ψ : E → V) (O : Set E) : Prop extends IsoImm (flat V) univ ψ O where
  codim : finrank ℝ V = finrank ℝ E + 1
  norm_one : ∀ u ∈ O, ‖ψ u‖ = 1

namespace SpherePatch
variable {ψ : E → V} {O : Set E} (P : SpherePatch ψ O) {u : E}
include P

theorem hyper : Hypersurface 0 (flat V) univ ψ O :=
  { P.toIsoImm with
    codim := P.codim
    curvature := flat_curv.curvature }

/-- The position vector is a unit normal field. -/
theorem normal : UnitNormal 1 (flat V) ψ O ψ where
  isOpen := P.openΩ
  epsq := by norm_num
  smooth := P.smooth
  unit u hu := by rw [flat_apply, real_inner_self_eq_norm_sq, P.norm_one u hu]; norm_num
  normal u hu X := by
    have d := smooth_diff P.openΩ P.smooth hu
    have e0 : (fun v => flat V (ψ v) (ψ v) (ψ v)) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [P.openΩ.mem_nhds hu] with v hv
      rw [flat_apply, real_inner_self_eq_norm_sq, P.norm_one v hv]; norm_num
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    rw [P.toIsoImm.deriv_g hu d d, flat_cov, flat_apply, flat_apply,
      real_inner_comm (ψ u), fderiv_fun_const] at e1
    have e2 : inner ℝ (ψ u) (fderiv ℝ ψ u X) + inner ℝ (ψ u) (fderiv ℝ ψ u X) = 0 := e1
    rw [flat_apply]
    linarith

theorem shape_eq (hu : u ∈ O) : shape (flat V) ψ ψ u = -1 := by
  ext X
  refine (P.nondeg u hu).ext fun Y => ?_
  rw [shape_spec (P.nondeg u hu), flat_cov, ← induced_apply]; simp

/-- The unit sphere has constant curvature one. -/
theorem curvature_one : ConstCurvMetric 1 (induced (flat V) ψ) O where
  smooth := P.toIsoImm.sind
  symm u hu := P.toIsoImm.isymm hu
  nondeg := P.nondeg
  curvature u hu X Y Z := by
    have h1 := ((P.hyper.gw P.normal subset_rfl).gauss_codazzi hu X Y Z).1
    rw [h1, P.shape_eq hu]; simp

theorem meanCurv_eq (hn : finrank ℝ E ≠ 0) (hu : u ∈ O) :
    meanCurv 1 (flat V) ψ ψ u = -1 := by
  have hn1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  have : tr (1 : E →L[ℝ] E) = finrank ℝ E := LinearMap.trace_id ℝ E
  rw [meanCurv, P.shape_eq hu, tr_neg, this]
  field_simp

/-- Nonzero example: `Δ H⃗ = n H⃗` for the unit sphere in Euclidean space. -/
theorem meanEq (hn : finrank ℝ E ≠ 0) : MeanEq (flat V) ψ (finrank ℝ E) O := by
  intro u hu
  have t1 : tr (1 : E →L[ℝ] E) = finrank ℝ E := LinearMap.trace_id ℝ E
  have hg : ∀ (f : E → ℝ) (a : ℝ), (∀ v ∈ O, f v = a) → ∀ v ∈ O,
      grad (induced (flat V) ψ) f v = 0 := by
    intro f a hf v hv
    have e0 : f =ᶠ[𝓝 v] fun _ => a := by
      filter_upwards [P.openΩ.mem_nhds hv] with w hw using hf w hw
    rw [grad, e0.fderiv_eq]; simp
  have hH : ∀ v ∈ O, meanCurv 1 (flat V) ψ ψ v = -1 := fun v hv => P.meanCurv_eq hn hv
  have hT : ∀ v ∈ O, tr (shape (flat V) ψ ψ v) = -finrank ℝ E := fun v hv => by
    rw [P.shape_eq hv, tr_neg, t1]
  refine ((P.hyper.split_iff P.normal subset_rfl hu hn (L := finrank ℝ E))).2 ⟨?_, ?_⟩
  · rw [hg _ (-1) hH u hu]; simp
  · have h2 : lapl (induced (flat V) ψ) (meanCurv 1 (flat V) ψ ψ) u = 0 := by
      have e0 : grad (induced (flat V) ψ) (meanCurv 1 (flat V) ψ ψ) =ᶠ[𝓝 u]
          fun _ => (0 : E) := by
        filter_upwards [P.openΩ.mem_nhds hu] with v hv using hg _ (-1) hH v hv
      have : covVec (christoffel (induced (flat V) ψ))
          (grad (induced (flat V) ψ) (meanCurv 1 (flat V) ψ ψ)) u = 0 := by
        ext X
        rw [covVec_apply, e0.fderiv_eq, hg _ (-1) hH u hu]; simp
      rw [lapl, this]; simp [tr]
    have h3 : (-1 : E →L[ℝ] E).comp (-1 : E →L[ℝ] E) = 1 := by ext X; simp
    rw [h2, hH u hu, P.shape_eq hu, h3, t1]; ring

theorem sqMean_one (hn : finrank ℝ E ≠ 0) (hu : u ∈ O) : sqMean (flat V) ψ u = 1 := by
  rw [P.hyper.sqMean_eq P.normal subset_rfl hu, P.meanCurv_eq hn hu]; norm_num

end SpherePatch
end Flat

section Injective
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] {φ : M → N}

/-- Immersions have injective derivative in charts. -/
theorem loc_injective (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p))
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {e' : OpenPartialHomeomorph N F}
    (he' : e' ∈ atlas F N) {u : E} (hu : u ∈ dom φ e e') :
    Function.Injective (fderiv ℝ (loc φ e e') u) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, F) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have d1 := mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) he
  have d2 := mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, F)) he'
  have m1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u := d1.mdifferentiableAt_symm hu.1
  have m2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ (e.symm u) :=
    (hφ (e.symm u)).mdifferentiableAt (by simp)
  have m3 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) e' (φ (e.symm u)) := d2.mdifferentiableAt hu.2
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (loc φ e e') u =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e' (φ (e.symm u))).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (e.symm u)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u)) := by
    have h2 := mfderiv_comp u (m2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ (e.symm u)) m1
    have h3 := mfderiv_comp u (g := e') (f := φ ∘ e.symm) m3 (m2.comp u m1)
    rw [h2] at h3
    exact h3
  have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (loc φ e e') u : E →L[ℝ] F) = fderiv ℝ (loc φ e e') u := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [← h4, h1]
  exact (d2.mfderiv_injective hu.2).comp ((hinj _).comp (d1.symm.mfderiv_injective hu.1))

end Injective

section Induced
variable {F N V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : N → V}

theorem isoImm_flat (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ ι)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) ι p))
    {e : OpenPartialHomeomorph N F} (he : e ∈ atlas F N) :
    IsoImm (flat V) univ (ι ∘ e.symm) e.target where
  openU := isOpen_univ
  openΩ := e.open_target
  metric := flat_metricOn
  maps := mapsTo_univ _ _
  smooth := (hι.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, F)) (n := ∞) he))).contDiffOn
  nondeg u hu X hX := by
    have h1 := hX X
    rw [induced_apply, flat_apply, inner_self_eq_zero] at h1
    have h2 := loc_injective hι hinj he (chart_mem_atlas V (0 : V)) (u := u)
      ⟨hu, by simp⟩
    have h3 : loc ι e (chartAt V (0 : V)) = ι ∘ e.symm := by
      funext x; simp [loc]
    rw [h3] at h2
    exact h2 (h1.trans (map_zero _).symm)

/-- The Riemannian metric induced by an immersion into a Euclidean space. -/
def inducedMetric (ι : N → V) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ ι)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) ι p)) : PseudoMetric F N where
  coord e := induced (flat V) (ι ∘ e.symm)
  metricOn e he :=
    ⟨(isoImm_flat hι hinj he).sind, fun v hv => (isoImm_flat hι hinj he).isymm hv,
      (isoImm_flat hι hinj he).nondeg⟩
  compat e he e' he' v hv := by
    have I' := isoImm_flat hι hinj he'
    have hO := transition_open e e'
    refine induced_comp (smooth_diff I'.openΩ I'.smooth (e'.map_source hv.2))
      (smooth_diff hO (transition_smooth he he') hv) ?_
    filter_upwards [hO.mem_nhds hv] with w hw
    change ι (e.symm w) = ι (e'.symm (e' (e.symm w)))
    rw [e'.left_inv hw.2]

theorem inducedMetric_riemannian (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ ι)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) ι p)) :
    (inducedMetric ι hι hinj).Riemannian := by
  intro e he v hv X hX
  change 0 < induced (flat V) (ι ∘ e.symm) v X X
  rw [induced_apply, flat_apply]
  refine lt_of_le_of_ne real_inner_self_nonneg fun h0 => hX ?_
  refine (isoImm_flat hι hinj he).nondeg v hv X fun Y => ?_
  rw [induced_apply, inner_self_eq_zero.1 h0.symm]; simp

end Induced

section Riem
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] {φ : M → N}

/-- In a Riemannian manifold each smooth immersion of codimension one is a hypersurface in the
sense used here. -/
theorem ImmersedHypersurface.of_immersion {gN : PseudoMetric F N} (hR : gN.Riemannian)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p)) :
    ImmersedHypersurface (E := E) gN φ where
  codim := hdim
  smooth := hφ
  nondeg e he e' he' u hu X hX := by
    have h1 := hX X
    rw [induced_apply] at h1
    have h2 : fderiv ℝ (loc φ e e') u X = 0 := by
      by_contra h0
      exact (hR e' he' _ (e'.map_source hu.2) _ h0).ne' h1
    exact loc_injective hφ hinj he he' hu (h2.trans (map_zero _).symm)

end Riem

section Sphere

theorem sph_smooth (n : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
    ((↑) : Sph n → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_coe_sphere

/-- The round components are smooth, symmetric, nondegenerate and compatible in the atlas. -/
theorem round_metric_laws (n : ℕ) :
    (∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n), MetricOn (roundCoord n e) e.target) ∧
    (∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n),
      ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n),
      ∀ v ∈ e.target ∩ e.symm ⁻¹' e'.source,
      induced (roundCoord n e') (e' ∘ e.symm) v = roundCoord n e v) := by
  let g := inducedMetric ((↑) : Sph n → EuclideanSpace ℝ (Fin (n + 1))) (sph_smooth n)
    (fun p => injective_mvfderiv_subtypeVal_sphere p)
  exact ⟨g.metricOn, g.compat⟩

/-- The round metric of the unit sphere `S^n`, for the smooth structure of Mathlib. -/
def roundMetric (n : ℕ) : PseudoMetric (EuclideanSpace ℝ (Fin n)) (Sph n) :=
  ⟨roundCoord n, (round_metric_laws n).1, (round_metric_laws n).2⟩

theorem sph_patch {n : ℕ} {e : OpenPartialHomeomorph (Sph n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n)) :
    SpherePatch (((↑) : Sph n → EuclideanSpace ℝ (Fin (n + 1))) ∘ e.symm) e.target :=
  { isoImm_flat (sph_smooth n) (fun p => injective_mvfderiv_subtypeVal_sphere p) he with
    codim := by simp
    norm_one := fun u _ => norm_eq_of_mem_sphere (e.symm u) }

/-- The unit sphere has constant curvature one. -/
theorem round_curvature (n : ℕ) : (roundMetric n).ConstantCurvature 1 := fun _ he =>
  (sph_patch he).curvature_one

theorem round_riemannian (n : ℕ) : (roundMetric n).Riemannian :=
  inducedMetric_riemannian (sph_smooth n) (fun p => injective_mvfderiv_subtypeVal_sphere p)

/-- **Theorem 1.1.** Every connected biharmonic hypersurface of the unit sphere `S^(n+1)`,
`n ≥ 2`, has constant mean curvature. If it is nonminimal, then `|A|² = n` and the scalar curvature is
constant. -/
theorem theorem_1_1 (hNo : NoMatrixPath) {n : ℕ} (hn : 2 ≤ n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M]
    {φ : M → Sph (n + 1)} (hφ : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p))
    (hb : IsBiharmonic (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ) :
    ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ ∧
      (IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ ∨
        (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ fun _ g f ξ u =>
          tr ((shape g f ξ u).comp (shape g f ξ u)) = n) ∧
        ConstantScalarCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have H : ImmersedHypersurface (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ :=
    ImmersedHypersurface.of_immersion (round_riemannian _) (by simp) hφ hinj
  have heq := (H.biharmonic_iff (by rw [hd]; omega) (round_curvature _)).1 hb
  rw [hd, mul_one] at heq
  obtain ⟨h1, h2⟩ :=
    H.theorem_1_2 hNo (by rw [hd]; exact hn) (round_curvature _) (round_riemannian _) heq
  exact ⟨h1, h2.imp id fun h => ⟨h, H.constant_scalar (round_curvature _) (round_riemannian _)
    (by rw [hd]; omega) h1 h⟩⟩

/-- The Euclidean metric as a metric on the manifold `V`. -/
def flatMetric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    PseudoMetric V V where
  coord _ := flat V
  metricOn e _ := ⟨contDiffOn_const, fun v _ => flat_metricOn.symm v trivial,
    fun v _ => flat_metricOn.nondeg v trivial⟩
  compat e he e' he' v _ := by
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    ext X Y
    have : fderiv ℝ ((OpenPartialHomeomorph.refl V : V → V) ∘
        (OpenPartialHomeomorph.refl V).symm) v = ContinuousLinearMap.id ℝ V := fderiv_id
    rw [induced_apply, this]; rfl

/-- **Nonzero example.** The unit sphere `S^n ⊂ ℝ^(n+1)`, `n ≥ 1`, is a hypersurface which
satisfies `Δ H⃗ = n H⃗` and `⟨H⃗, H⃗⟩ = 1`. -/
theorem sphere_example {n : ℕ} (hn : n ≠ 0) :
    ImmersedHypersurface (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) ((↑) : Sph n → _) ∧
    (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))).ConstantCurvature 0 ∧
    MeanEquation (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) ((↑) : Sph n → _) n ∧
    ∀ p, sqMeanM (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) ((↑) : Sph n → _) p = 1 := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hR : (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))).Riemannian := by
    intro e _ v _ X hX
    exact real_inner_self_pos.2 hX
  have H : ImmersedHypersurface (E := EuclideanSpace ℝ (Fin n))
      (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) ((↑) : Sph n → _) :=
    ImmersedHypersurface.of_immersion hR (by simp) (sph_smooth n)
      fun p => injective_mvfderiv_subtypeVal_sphere p
  refine ⟨H, fun e _ => ⟨⟨contDiffOn_const, fun v _ => flat_metricOn.symm v trivial,
    fun v _ => flat_metricOn.nondeg v trivial⟩, fun v _ => flat_curv.curvature v trivial⟩, ?_, ?_⟩
  · intro e he e' he' u hu
    rw [chartedSpaceSelf_atlas] at he'
    subst he'
    have := (sph_patch he).meanEq (by rw [hd]; exact hn) u hu.1
    rw [hd] at this
    exact this
  · intro p
    exact (sph_patch (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) p)).sqMean_one
      (by rw [hd]; exact hn) ((chartAt (EuclideanSpace ℝ (Fin n)) p).map_source
        (mem_chart_source (EuclideanSpace ℝ (Fin n)) p))

end Sphere
end Biharmonic
