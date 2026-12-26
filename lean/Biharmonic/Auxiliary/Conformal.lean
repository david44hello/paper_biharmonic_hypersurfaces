-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Auxiliary.Frame

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3

/-! # Auxiliary: Remark 2.4, the conformal metric and its geodesics

`OpenMetric F N D` is a Riemannian metric on the open subset `D` of a manifold, given by its
components in the charts. `OpenMetric.IsGeodesicOn` is the usual definition of a geodesic,
`∇_σ' σ' = 0`, with the Christoffel symbols of the metric (`covAlong`, `christoffel` in
`Geometry/Tensor.lean`; by `koszul_unique` this is the torsion free metric connection).
`conformalMetric L` is `(∏ |Lᵢ|)^(2/3)` times the round metric of `Sph 2`, on the open set where
no `Lᵢ` vanishes. `cov_eq_zero_iff` computes its geodesic equation as a vector equation in `ℝ³`,
from the definition of the Christoffel symbols. -/

namespace Biharmonic

section Defs
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N]
  [ChartedSpace F N]

/-- A smooth Riemannian metric on the subset `D` of `N`: smooth symmetric positive definite
components in each chart of the atlas, with the transformation law of a tensor. -/
structure OpenMetric (D : Set N) where
  coord : OpenPartialHomeomorph N F → F → Bil F
  metricOn : ∀ e ∈ atlas F N, MetricOn (coord e) (e.target ∩ e.symm ⁻¹' D)
  pos : ∀ e ∈ atlas F N, ∀ v ∈ e.target ∩ e.symm ⁻¹' D, ∀ X, X ≠ 0 → 0 < coord e v X X
  compat : ∀ e ∈ atlas F N, ∀ e' ∈ atlas F N, ∀ v ∈ e.target ∩ e.symm ⁻¹' e'.source,
    e.symm v ∈ D → induced (coord e') (e' ∘ e.symm) v = coord e v

variable {F N}

/-- The curve `σ : J → D` of class `C²` is a geodesic of the metric `g`: the covariant derivative
of its velocity along the curve vanishes, `∇_σ' σ' = 0`, in all charts. -/
structure OpenMetric.IsGeodesicOn {D : Set N} (g : OpenMetric F N D) (σ : ℝ → N) (J : Set ℝ) :
    Prop where
  maps : MapsTo σ J D
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 σ J
  cov : ∀ e ∈ atlas F N, ∀ r ∈ J, σ r ∈ e.source →
    covAlong (g.coord e) (e ∘ σ) (deriv (e ∘ σ)) r 1 = 0

/-- The Christoffel symbols used in `IsGeodesicOn` are those of the Levi-Civita connection: they
are symmetric (no torsion) and compatible with the metric, and they are unique with this
property. -/
theorem OpenMetric.leviCivita [FiniteDimensional ℝ F] {D : Set N} (g : OpenMetric F N D)
    (hD : IsOpen D) {e : OpenPartialHomeomorph N F} (he : e ∈ atlas F N) {v : F}
    (hv : v ∈ e.target ∩ e.symm ⁻¹' D) :
    (∀ X Y, christoffel (g.coord e) v X Y = christoffel (g.coord e) v Y X) ∧
    (∀ X Y Z, fderiv ℝ (g.coord e) v X Y Z = g.coord e v (christoffel (g.coord e) v X Y) Z +
      g.coord e v Y (christoffel (g.coord e) v X Z)) ∧
    ∀ Γ : F → F → F, (∀ X Y, Γ X Y = Γ Y X) →
      (∀ X Y Z, fderiv ℝ (g.coord e) v X Y Z = g.coord e v (Γ X Y) Z + g.coord e v Y (Γ X Z)) →
      ∀ X Y, Γ X Y = christoffel (g.coord e) v X Y := by
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' D) := e.symm.isOpen_inter_preimage hD
  have M := g.metricOn e he
  refine ⟨christoffel_symm hO M.smooth M.symm hv,
    christoffel_compat hO M.smooth M.symm M.nondeg hv, fun Γ hs hc X Y => ?_⟩
  refine (M.nondeg v hv).ext fun Z => ?_
  rw [g_christoffel (M.nondeg v hv)]
  refine koszul_unique (fun X Y Z => g.coord e v (Γ X Y) Z) (fun X Y Z => ?_) (fun X Y Z => ?_)
    X Y Z
  · rw [hs]
  · rw [hc, M.symm v hv Y]

end Defs

section Weight
variable {m : ℕ} (L : Fin m → E3 →L[ℝ] ℝ)

/-- The conformal factor `(∏ |Lᵢ|)^(2/3)`. -/
def weight (x : E3) : ℝ := (∏ i, |L i x|) ^ (2 / 3 : ℝ)

/-- The open subset of the sphere where no `Lᵢ` vanishes. -/
def offLines : Set (Sph 2) := {p | ∀ i, L i p ≠ 0}

variable {L}

theorem weight_pos {x : E3} (hx : ∀ i, L i x ≠ 0) : 0 < weight L x :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => abs_pos.2 (hx i)) _

theorem weight_eq {x : E3} (hx : ∀ i, L i x ≠ 0) :
    weight L x = Real.exp (2 / 3 * ∑ i, Real.log (L i x)) := by
  rw [weight, Real.rpow_def_of_pos (Finset.prod_pos fun i _ => abs_pos.2 (hx i)),
    Real.log_prod fun i _ => (abs_pos.2 (hx i)).ne', mul_comm]
  simp only [Real.log_abs]

theorem nonzero_nhds {x : E3} (hx : ∀ i, L i x ≠ 0) : ∀ᶠ z in 𝓝 x, ∀ i, L i z ≠ 0 :=
  eventually_all.2 fun i => (L i).continuous.continuousAt.eventually_ne (hx i)

theorem weight_eventuallyEq {x : E3} (hx : ∀ i, L i x ≠ 0) :
    weight L =ᶠ[𝓝 x] fun z => Real.exp (2 / 3 * ∑ i, Real.log (L i z)) := by
  filter_upwards [nonzero_nhds hx] with z hz using weight_eq hz

theorem weight_contDiffAt {x : E3} (hx : ∀ i, L i x ≠ 0) : ContDiffAt ℝ ∞ (weight L) x := by
  have h : ContDiffAt ℝ ∞ (fun z => Real.exp (2 / 3 * ∑ i, Real.log (L i z))) x :=
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      (L i).contDiff.contDiffAt.log (hx i))).exp
  exact h.congr_of_eventuallyEq (weight_eventuallyEq hx)

/-- The logarithmic derivative of the conformal factor. -/
theorem weight_fderiv {x : E3} (hx : ∀ i, L i x ≠ 0) (u : E3) :
    fderiv ℝ (weight L) x u = 2 / 3 * weight L x * ∑ i, L i u / L i x := by
  have h := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((L i).hasFDerivAt (x := x)).log (hx i)).const_mul (2 / 3 : ℝ)).exp
  rw [(weight_eventuallyEq hx).fderiv_eq, h.fderiv, weight_eq hx]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => (by ring : L i u / L i x = (L i x)⁻¹ * L i u)]
  ring

theorem offLines_open : IsOpen (offLines L) := by
  have h : offLines L = ⋂ i, {p : Sph 2 | L i p ≠ 0} := by
    ext p; simp [offLines]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((L i).continuous.comp continuous_subtypeVal) continuous_const

variable (L)

/-- Components of the conformal metric in the chart `e`. -/
def confCoord (e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : Bil (EuclideanSpace ℝ (Fin 2)) :=
  weight L (e.symm v) • roundCoord 2 e v

theorem confCoord_apply (e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2)))
    (v X Y : EuclideanSpace ℝ (Fin 2)) :
    confCoord L e v X Y = weight L (e.symm v) * roundCoord 2 e v X Y := by
  rw [confCoord, smul_apply, smul_apply, smul_eq_mul]

/-- **The metric of Remark 2.4**, `(∏ |yᵢ|)^(2/3)` times the round metric of the unit sphere, on
the open set where no `yᵢ` vanishes. -/
def conformalMetric : OpenMetric (EuclideanSpace ℝ (Fin 2)) (Sph 2) (offLines L) where
  coord := confCoord L
  metricOn e he := by
    have h := (round_metric_laws 2).1 e he
    refine ⟨?_, fun v hv X Y => ?_, fun v hv X hX => ?_⟩
    · have h2 : ContDiffOn ℝ ∞ (fun v => weight L (e.symm v))
          (e.target ∩ e.symm ⁻¹' offLines L) := by
        intro v hv
        have h1 := (sph_patch he).smooth.contDiffAt (e.open_target.mem_nhds hv.1)
        exact ((weight_contDiffAt (L := L) hv.2).comp v h1).contDiffWithinAt
      exact h2.smul (h.smooth.mono inter_subset_left)
    · rw [confCoord_apply, confCoord_apply, h.symm v hv.1]
    · refine h.nondeg v hv.1 X fun Y => ?_
      have h1 := hX Y
      rw [confCoord_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_left (weight_pos hv.2).ne'
  pos e he v hv X hX := by
    rw [confCoord_apply]
    exact mul_pos (weight_pos hv.2) (round_riemannian 2 e he v hv.1 X hX)
  compat e he e' he' v hv _ := by
    have h := (round_metric_laws 2).2 e he e' he' v hv
    ext X Y
    have h1 := congrArg (fun B : Bil (EuclideanSpace ℝ (Fin 2)) => B X Y) h
    simp only [induced_apply] at h1
    rw [induced_apply, confCoord_apply, confCoord_apply, h1, Function.comp_apply,
      e'.left_inv hv.2]

end Weight

section Accel
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ψ : F → V} {Ω : Set F} {w : V → ℝ} {G : F → Bil F}

/-- Derivative of the components of a metric which is conformal to a first fundamental form. -/
theorem conf_fderiv (H : IsoImm (flat V) univ ψ Ω)
    (hG : ∀ v, G v = w (ψ v) • induced (flat V) ψ v) {p : F} (hp : p ∈ Ω)
    (hw : DifferentiableAt ℝ w (ψ p)) (X Y Z : F) :
    fderiv ℝ G p X Y Z =
      fderiv ℝ w (ψ p) (fderiv ℝ ψ p X) * inner ℝ (fderiv ℝ ψ p Y) (fderiv ℝ ψ p Z) +
      w (ψ p) * (inner ℝ (fderiv ℝ (fderiv ℝ ψ) p X Y) (fderiv ℝ ψ p Z) +
        inner ℝ (fderiv ℝ ψ p Y) (fderiv ℝ (fderiv ℝ ψ) p X Z)) := by
  have dψ := (smooth_diff H.openΩ H.smooth hp).hasFDerivAt
  have ddψ := (smooth_diff H.openΩ H.sθ hp).hasFDerivAt
  have dw : HasFDerivAt (fun v => w (ψ v)) ((fderiv ℝ w (ψ p)).comp (fderiv ℝ ψ p)) p :=
    hw.hasFDerivAt.comp p dψ
  have dG : DifferentiableAt ℝ G p := by
    have e : G = fun v => w (ψ v) • induced (flat V) ψ v := funext hG
    rw [e]
    exact dw.differentiableAt.smul (smooth_diff H.openΩ H.sind hp)
  have e1 := ((dG.hasFDerivAt.clm_apply (hasFDerivAt_const Y p)).clm_apply
    (hasFDerivAt_const Z p))
  have e2 := dw.mul ((ddψ.clm_apply (hasFDerivAt_const Y p)).inner ℝ
    (ddψ.clm_apply (hasFDerivAt_const Z p)))
  have e3 : (fun v => G v Y Z) =
      fun v => w (ψ v) * inner ℝ (fderiv ℝ ψ v Y) (fderiv ℝ ψ v Z) := by
    funext v
    rw [hG, smul_apply, smul_apply, induced_apply, flat_apply, smul_eq_mul]
  rw [e3] at e1
  have h := congrArg (fun A : F →L[ℝ] ℝ => A X) (e1.unique e2)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, smul_apply, smul_eq_mul, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at h
  rw [h]
  ring

/-- **The acceleration for a conformal metric.** The covariant derivative of the velocity of a
curve `c` in coordinates, computed from the Christoffel symbols of the metric `w ⟨dψ, dψ⟩`, in
terms of the curve `σ = ψ ∘ c` of the ambient Euclidean space. -/
theorem conf_accel (H : IsoImm (flat V) univ ψ Ω)
    (hG : ∀ v, G v = w (ψ v) • induced (flat V) ψ v) {c c' : ℝ → F} {c'' : F} {r : ℝ}
    (hr : c r ∈ Ω) (hw : DifferentiableAt ℝ w (ψ (c r))) (hw0 : w (ψ (c r)) ≠ 0)
    (hc : ∀ᶠ x in 𝓝 r, HasDerivAt c (c' x) x) (hc' : HasDerivAt c' c'' r)
    {σ σ' : ℝ → V} {σ'' : V} (hσ : ∀ᶠ x in 𝓝 r, HasDerivAt σ (σ' x) x)
    (hσ' : HasDerivAt σ' σ'' r) (he : σ =ᶠ[𝓝 r] ψ ∘ c) (Z : F) :
    G (c r) (covAlong G c (deriv c) r 1) Z =
      w (σ r) * inner ℝ σ'' (fderiv ℝ ψ (c r) Z) +
      fderiv ℝ w (σ r) (σ' r) * inner ℝ (σ' r) (fderiv ℝ ψ (c r) Z) -
      1 / 2 * inner ℝ (σ' r) (σ' r) * fderiv ℝ w (σ r) (fderiv ℝ ψ (c r) Z) := by
  have hcr : HasDerivAt c (c' r) r := hc.self_of_nhds
  have ev1 : ∀ᶠ x in 𝓝 r, c x ∈ Ω := hcr.continuousAt.eventually_mem (H.openΩ.mem_nhds hr)
  -- first and second derivative of `σ`
  have hσ1 : σ' =ᶠ[𝓝 r] fun x => fderiv ℝ ψ (c x) (c' x) := by
    filter_upwards [hc, hσ, ev1, he.eventually_nhds] with x h1 h2 h3 h4
    have h5 := (smooth_diff H.openΩ H.smooth h3).hasFDerivAt.comp_hasDerivAt x h1
    exact h2.unique (h5.congr_of_eventuallyEq h4)
  have hσ2 : σ'' = fderiv ℝ (fderiv ℝ ψ) (c r) (c' r) (c' r) + fderiv ℝ ψ (c r) c'' := by
    have h1 := (smooth_diff H.openΩ H.sθ hr).hasFDerivAt.comp_hasDerivAt r hcr
    exact hσ'.unique ((h1.clm_apply hc').congr_of_eventuallyEq hσ1)
  have hσr : σ r = ψ (c r) := he.self_of_nhds
  -- the covariant derivative
  have hdc : deriv c =ᶠ[𝓝 r] c' := hc.mono fun x hx => hx.deriv
  have hnd : Nondeg (G (c r)) := fun X hX => by
    refine H.nondeg _ hr X fun Y => ?_
    have h1 := hX Y
    rw [hG, smul_apply, smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hw0
  have hcov : covAlong G c (deriv c) r 1 = c'' + christoffel G (c r) (c' r) (c' r) := by
    rw [covAlong_apply, hdc.fderiv_eq, hdc.self_of_nhds]
    simp only [pull, ContinuousLinearMap.comp_apply]
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, hc'.deriv, hcr.deriv]
  rw [hcov, map_add, add_apply, g_christoffel hnd, koszul_apply, conf_fderiv H hG hr hw,
    conf_fderiv H hG hr hw, hG, smul_apply, smul_apply, induced_apply, flat_apply, smul_eq_mul,
    H.closed hr Z (c' r), hσ1.self_of_nhds, hσ2, hσr, inner_add_left,
    real_inner_comm (fderiv ℝ (fderiv ℝ ψ) (c r) (c' r) Z)]
  ring

end Accel

section Chart

theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by
  have h : ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  exact h

/-- The charts of the sphere are restrictions of maps which are smooth in the ambient space. -/
theorem chart_extension {e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2)) :
    ∃ f : E3 → EuclideanSpace ℝ (Fin 2), (∀ p : Sph 2, e p = f p) ∧
      ∀ p ∈ e.source, ContDiffAt ℝ ∞ f p := by
  obtain ⟨v, rfl⟩ := he
  refine ⟨fun x => (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere v)).repr (stereoToFun (v : E3) x), fun p => rfl, fun p hp => ?_⟩
  have hpv : p ≠ v := by simpa using hp
  have h1 : innerSL ℝ (v : E3) (p : E3) ≠ (1 : ℝ) := by
    rw [innerSL_apply_apply]
    intro h2
    have h3 := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere v)
      (norm_eq_of_mem_sphere p)).1 h2
    exact hpv (Subtype.ext h3.symm)
  have h2 : IsOpen {x : E3 | innerSL ℝ (v : E3) x ≠ (1 : ℝ)} :=
    isOpen_ne_fun (innerSL ℝ (v : E3)).continuous continuous_const
  exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp _
    ((contDiffOn_stereoToFun (n := ∞)).contDiffAt (h2.mem_nhds h1))

theorem sph_continuousAt {σ : ℝ → Sph 2} {r : ℝ}
    (h : ContinuousAt (fun x => (σ x : E3)) r) : ContinuousAt σ r :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.2 h

/-- A curve in the sphere is of class `C²` if it is so in the ambient space. -/
theorem sph_contMDiffAt {σ : ℝ → Sph 2} {r : ℝ}
    (h : ContDiffAt ℝ 2 (fun x => (σ x : E3)) r) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) 2 σ r := by
  rw [contMDiffAt_iff_target]
  refine ⟨sph_continuousAt h.continuousAt, ?_⟩
  obtain ⟨f, hf, hf'⟩ := chart_extension (chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) (σ r))
  have h1 : extChartAt (𝓡 2) (σ r) ∘ σ = fun x => f (σ x) := by
    funext x; simp [extChartAt, hf]
  rw [h1]
  have h2 := ((hf' _ (mem_chart_source (EuclideanSpace ℝ (Fin 2)) (σ r))).of_le
    two_le_infty)
  exact (h2.comp r h).contMDiffAt

/-- The vectors orthogonal to the position vector are the tangent vectors of the sphere. -/
theorem tangent_surj {e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ e.target) (u : E3) :
    (∃ Z, fderiv ℝ (((↑) : Sph 2 → E3) ∘ e.symm) v Z = u) ↔ inner ℝ (e.symm v : E3) u = 0 := by
  have P := sph_patch he
  set A := fderiv ℝ (((↑) : Sph 2 → E3) ∘ e.symm) v with hA
  have hinj : Function.Injective (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E3) := by
    refine (injective_iff_map_eq_zero _).2 fun X hX => P.nondeg v hv X fun Y => ?_
    have hX' : A X = 0 := hX
    rw [induced_apply, ← hA, hX']; simp
  have hle : LinearMap.range (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E3) ≤
      (ℝ ∙ (e.symm v : E3))ᗮ := by
    rintro _ ⟨Z, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (P.normal.normal v hv Z)
  have hdim : finrank ℝ (LinearMap.range (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E3)) =
      finrank ℝ (ℝ ∙ (e.symm v : E3))ᗮ := by
    rw [LinearMap.finrank_range_of_inj hinj,
      Submodule.finrank_orthogonal_span_singleton (n := 2)
        (ne_zero_of_mem_unit_sphere (e.symm v))]
    simp
  have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), ← heq]
  exact Iff.rfl

variable {m : ℕ} {L : Fin m → E3 →L[ℝ] ℝ}

/-- A curve in the sphere, seen in a chart. -/
theorem chart_curve {e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2)) {σ : ℝ → Sph 2} {σ' : ℝ → E3} {σ'' : E3}
    {r : ℝ} (hσ : ∀ᶠ x in 𝓝 r, HasDerivAt (fun x => (σ x : E3)) (σ' x) x)
    (hσ' : HasDerivAt σ' σ'' r) (hr : σ r ∈ e.source) :
    ((fun x => (σ x : E3)) =ᶠ[𝓝 r] (((↑) : Sph 2 → E3) ∘ e.symm) ∘ (e ∘ σ)) ∧
    ∃ (c' : ℝ → EuclideanSpace ℝ (Fin 2)) (c'' : EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ x in 𝓝 r, HasDerivAt (e ∘ σ) (c' x) x) ∧ HasDerivAt c' c'' r := by
  have h0 := hσ.self_of_nhds
  have ev : ∀ᶠ x in 𝓝 r, σ x ∈ e.source :=
    (sph_continuousAt h0.continuousAt).eventually_mem (e.open_source.mem_nhds hr)
  obtain ⟨f, hf, hf'⟩ := chart_extension he
  have hef : e ∘ σ = fun x => f (σ x) := funext fun x => hf (σ x)
  refine ⟨?_, fun x => fderiv ℝ f (σ x) (σ' x),
    fderiv ℝ (fderiv ℝ f) (σ r) (σ' r) (σ' r) + fderiv ℝ f (σ r) σ'', ?_, ?_⟩
  · filter_upwards [ev] with x hx
    change (σ x : E3) = e.symm (e (σ x))
    rw [e.left_inv hx]
  · filter_upwards [ev, hσ] with x h1 h2
    rw [hef]
    exact ((hf' _ h1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x h2
  · have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (σ r) :=
      (hf' _ hr).fderiv_right (one_add_one_eq_two.trans_le two_le_infty)
    exact ((h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h0).clm_apply hσ'

/-- **The geodesic equation of the conformal metric in `ℝ³`.** In every chart the covariant
derivative of the velocity vanishes if and only if the vector
`w σ'' + dw(σ') σ' - ½ |σ'|² ∇w` has no component tangent to the sphere, where `w` is the conformal
factor. -/
theorem cov_eq_zero_iff {e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2)) {σ : ℝ → Sph 2} {σ' : ℝ → E3} {σ'' : E3}
    {r : ℝ} (hσ : ∀ᶠ x in 𝓝 r, HasDerivAt (fun x => (σ x : E3)) (σ' x) x)
    (hσ' : HasDerivAt σ' σ'' r) (hr : σ r ∈ e.source) (hL : σ r ∈ offLines L) :
    covAlong ((conformalMetric L).coord e) (e ∘ σ) (deriv (e ∘ σ)) r 1 = 0 ↔
      ∀ u : E3, inner ℝ (σ r : E3) u = 0 →
        weight L (σ r) * inner ℝ σ'' u + fderiv ℝ (weight L) (σ r) (σ' r) * inner ℝ (σ' r) u -
          1 / 2 * inner ℝ (σ' r) (σ' r) * fderiv ℝ (weight L) (σ r) u = 0 := by
  obtain ⟨h1, c', c'', h2, h3⟩ := chart_curve he hσ hσ' hr
  have ht : (e ∘ σ) r ∈ e.target := e.map_source hr
  have hb : e.symm ((e ∘ σ) r) = σ r := e.left_inv hr
  have hψ : (((↑) : Sph 2 → E3) ∘ e.symm) ((e ∘ σ) r) = σ r := congrArg _ hb
  have key := conf_accel (G := (conformalMetric L).coord e) (w := weight L)
    (sph_patch he).toIsoImm (fun v => rfl) ht
    (by rw [hψ]; exact (weight_contDiffAt hL).differentiableAt (by simp))
    (by rw [hψ]; exact (weight_pos hL).ne') h2 h3 hσ hσ' h1
  have hmem : (e ∘ σ) r ∈ e.target ∩ e.symm ⁻¹' offLines L := by
    refine ⟨ht, ?_⟩
    rw [mem_preimage, hb]; exact hL
  have hnd := ((conformalMetric L).metricOn e he).nondeg _ hmem
  constructor
  · intro h0 u hu
    obtain ⟨Z, hZ⟩ := (tangent_surj he ht u).2 (by rw [hb]; exact hu)
    have h4 := key Z
    rw [h0, map_zero, zero_apply, hZ] at h4
    exact h4.symm
  · intro h0
    refine hnd _ fun Z => (key Z).trans (h0 _ ?_)
    have h4 := (tangent_surj he ht _).1 ⟨Z, rfl⟩
    rwa [hb] at h4

end Chart
end Biharmonic
