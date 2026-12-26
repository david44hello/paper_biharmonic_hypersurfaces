-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Flow
public import Biharmonic.Geometry.Diagonal
public import Biharmonic.Geometry.Gauss

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # immersed hypersurfaces in coordinates

From an immersion `φ` into a space of constant curvature to its unit normal fields, the shape
operator, the formulas of Gauss and Weingarten, and Lemma 2.1. -/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The connection of the ambient space, pulled back by `φ`. -/
def pull (g : F → Bil F) (φ : E → F) (u : E) : E →L[ℝ] F →L[ℝ] F :=
  (christoffel g (φ u)).comp (fderiv ℝ φ u)

theorem covAlong_apply (g : F → Bil F) (φ V : E → F) (u X : E) :
    covAlong g φ V u X = fderiv ℝ V u X + pull g φ u X (V u) := by simp [covAlong, pull]

theorem induced_apply (g : F → Bil F) (φ : E → F) (u X Y : E) :
    induced g φ u X Y = g (φ u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) := by simp [induced]

/-- Laplace operator on functions, `Δ = - div ∇`. -/
def lapl (h : E → Bil E) (f : E → ℝ) (u : E) : ℝ :=
  -tr (covVec (christoffel h) (grad h f) u)

/-- A smooth map `φ : Ω → U` into an open set with the metric `g`, with nondegenerate induced
metric. The map is an immersion because of `nondeg`. -/
structure IsoImm (g : F → Bil F) (U : Set F) (φ : E → F) (Ω : Set E) : Prop where
  openU : IsOpen U
  openΩ : IsOpen Ω
  metric : MetricOn g U
  maps : MapsTo φ Ω U
  smooth : ContDiffOn ℝ ∞ φ Ω
  nondeg : ∀ u ∈ Ω, Nondeg (induced g φ u)

/-- An immersed hypersurface with nondegenerate induced metric in a space of constant
curvature `c`. -/
structure Hypersurface (c : ℝ) (g : F → Bil F) (U : Set F) (φ : E → F) (Ω : Set E) : Prop
    extends IsoImm g U φ Ω where
  codim : finrank ℝ F = finrank ℝ E + 1
  curvature : ∀ v ∈ U, ∀ X Y Z,
    curv (christoffel g) v X Y Z = c • (g v Y Z • X - g v X Z • Y)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {c ε L : ℝ} {g : F → Bil F} {U : Set F} {φ ξ : E → F} {Ω O : Set E}

theorem shape_spec {u : E} (hnd : Nondeg (induced g φ u)) (X Y : E) :
    induced g φ u (shape g φ ξ u X) Y =
      -g (φ u) (covAlong g φ ξ u X) (fderiv ℝ φ u Y) := by
  simp only [shape, neg_apply, map_neg, ContinuousLinearMap.comp_apply, hnd.apply_inverse]
  simp

namespace IsoImm
variable (H : IsoImm g U φ Ω) {u : E}
include H

theorem mono (hO : IsOpen O) (hs : O ⊆ Ω) : IsoImm g U φ O where
  openU := H.openU
  openΩ := hO
  metric := H.metric
  maps := H.maps.mono_left hs
  smooth := H.smooth.mono hs
  nondeg u hu := H.nondeg u (hs hu)

theorem sθ : ContDiffOn ℝ ∞ (fderiv ℝ φ) Ω := smooth_fderiv H.openΩ H.smooth

theorem sg : ContDiffOn ℝ ∞ (fun v => g (φ v)) Ω := H.metric.smooth.comp H.smooth H.maps

theorem spull : ContDiffOn ℝ ∞ (pull g φ) Ω :=
  ((smooth_christoffel H.openU H.metric.smooth H.metric.nondeg).comp H.smooth H.maps).clm_comp
    H.sθ

theorem sind : ContDiffOn ℝ ∞ (induced g φ) Ω := by
  have e : induced g φ = fun u => ((ContinuousLinearMap.compL ℝ E F ℝ).flip
      (fderiv ℝ φ u)).comp ((g (φ u)).comp (fderiv ℝ φ u)) := by
    funext u; ext X Y; simp [induced]
  rw [e]
  exact ((ContinuousLinearMap.compL ℝ E F ℝ).flip.contDiff.comp_contDiffOn H.sθ).clm_comp
    (H.sg.clm_comp H.sθ)

theorem scov {V : E → F} (hO : IsOpen O) (hs : O ⊆ Ω) (hV : ContDiffOn ℝ ∞ V O) :
    ContDiffOn ℝ ∞ (covAlong g φ V) O :=
  (smooth_fderiv hO hV).add
    ((((ContinuousLinearMap.flipₗᵢ ℝ F F F).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (((smooth_christoffel H.openU H.metric.smooth H.metric.nondeg).comp H.smooth
        H.maps).mono hs)).clm_apply hV).clm_comp (H.sθ.mono hs))

theorem isymm (hu : u ∈ Ω) (X Y : E) : induced g φ u X Y = induced g φ u Y X := by
  rw [induced_apply, induced_apply, H.metric.symm _ (H.maps hu)]

theorem closed (hu : u ∈ Ω) (X Y : E) :
    fderiv ℝ (fderiv ℝ φ) u X Y = fderiv ℝ (fderiv ℝ φ) u Y X :=
  second_symm H.openΩ H.smooth hu X Y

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
  simp only [covAlong_apply, pull, map_add, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hc]
  ring

theorem cov_dφ (hu : u ∈ Ω) (X Y : E) : covAlong g φ (fun v => fderiv ℝ φ v Y) u X =
    fderiv ℝ (fderiv ℝ φ) u X Y + pull g φ u X (fderiv ℝ φ u Y) := by
  rw [covAlong_apply, ((smooth_diff H.openΩ H.sθ hu).hasFDerivAt.clm_apply
    (hasFDerivAt_const Y u)).fderiv]
  simp

theorem cov_dφ_symm (hu : u ∈ Ω) (X Y : E) : covAlong g φ (fun v => fderiv ℝ φ v Y) u X =
    covAlong g φ (fun v => fderiv ℝ φ v X) u Y := by
  rw [H.cov_dφ hu, H.cov_dφ hu, H.closed hu]
  simp only [pull, ContinuousLinearMap.comp_apply]
  rw [christoffel_symm H.openU H.metric.smooth H.metric.symm (H.maps hu)]

theorem dφ_diff (hu : u ∈ Ω) (Y : E) : DifferentiableAt ℝ (fun v => fderiv ℝ φ v Y) u :=
  (smooth_diff H.openΩ H.sθ hu).clm_apply (differentiableAt_const Y)

/-- The tangential part of `∇̃_X dφ(Y)` is given by the Levi-Civita connection of the first
fundamental form. -/
theorem tangential (hu : u ∈ Ω) (X Y Z : E) :
    g (φ u) (covAlong g φ (fun v => fderiv ℝ φ v Y) u X) (fderiv ℝ φ u Z) =
      induced g φ u (christoffel (induced g φ) u X Y) Z := by
  rw [g_christoffel (H.nondeg u hu)]
  refine koszul_unique (fun X Y Z =>
    g (φ u) (covAlong g φ (fun v => fderiv ℝ φ v Y) u X) (fderiv ℝ φ u Z)) ?_ ?_ X Y Z
  · intro X Y Z; rw [H.cov_dφ_symm hu]
  · intro X Y Z
    have e1 := H.deriv_g hu (H.dφ_diff hu Y) (H.dφ_diff hu Z) X
    have e2 : (fun v => g (φ v) (fderiv ℝ φ v Y) (fderiv ℝ φ v Z)) =
        fun v => induced g φ v Y Z := by funext v; rw [induced_apply]
    rw [e2, (((smooth_diff H.openΩ H.sind hu).hasFDerivAt.clm_apply
      (hasFDerivAt_const Y u)).clm_apply (hasFDerivAt_const Z u)).fderiv] at e1
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at e1
    rw [e1, H.metric.symm _ (H.maps hu) (fderiv ℝ φ u Y)]

end IsoImm

namespace Hypersurface
variable (H : Hypersurface c g U φ Ω) {u : E}
include H

/-- Tangent vectors and one normal vector span the ambient tangent space. -/
theorem complete (hu : u ∈ Ω) {n : F} (hn : ∀ Y, g (φ u) n (fderiv ℝ φ u Y) = 0) (hn0 : n ≠ 0)
    {w : F} (hw : ∀ Y, g (φ u) w (fderiv ℝ φ u Y) = 0) (hwn : g (φ u) w n = 0) : w = 0 := by
  let Φ : E × ℝ →ₗ[ℝ] F := (fderiv ℝ φ u : E →ₗ[ℝ] F).coprod (LinearMap.toSpanSingleton ℝ F n)
  have hΦ : ∀ p : E × ℝ, Φ p = fderiv ℝ φ u p.1 + p.2 • n := fun p => by simp [Φ]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp => ?_
    rw [hΦ] at hp
    have h1 : p.1 = 0 := by
      refine H.nondeg u hu _ fun Y => ?_
      have := congrArg (fun v => g (φ u) v (fderiv ℝ φ u Y)) hp
      simpa [hn, induced_apply] using this
    have h2 : p.2 = 0 := by
      rw [h1, map_zero, zero_add] at hp
      exact (smul_eq_zero.1 hp).resolve_right hn0
    exact Prod.ext h1 h2
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [H.codim])).1 hinj
  refine H.metric.nondeg _ (H.maps hu) w fun Z => ?_
  obtain ⟨p, rfl⟩ := hsurj Z
  rw [hΦ]; simp [hw, hwn]

/-- Local unit normal fields exist. -/
theorem exists_normal (hu : u ∈ Ω) : ∃ (ε : ℝ) (ξ : E → F) (O : Set E), u ∈ O ∧ O ⊆ Ω ∧
    UnitNormal ε g φ O ξ := by
  obtain ⟨w, hw⟩ : ∃ w : F, w ∉ LinearMap.range (fderiv ℝ φ u : E →ₗ[ℝ] F) := by
    by_contra hc
    push Not at hc
    have h1 : LinearMap.range (fderiv ℝ φ u : E →ₗ[ℝ] F) = ⊤ := eq_top_iff.2 fun x _ => hc x
    have h2 := LinearMap.finrank_range_le (fderiv ℝ φ u : E →ₗ[ℝ] F)
    rw [h1, finrank_top, H.codim] at h2
    omega
  set ν : E → F := fun v => w - fderiv ℝ φ v
    ((induced g φ v).inverse ((g (φ v) w).comp (fderiv ℝ φ v))) with hν
  have sν : ContDiffOn ℝ ∞ ν Ω := contDiffOn_const.sub (H.sθ.clm_apply
    ((smooth_inverse H.sind H.nondeg).clm_apply ((H.sg.clm_apply contDiffOn_const).clm_comp H.sθ)))
  have hνn : ∀ v ∈ Ω, ∀ Y, g (φ v) (ν v) (fderiv ℝ φ v Y) = 0 := by
    intro v hv Y
    have := (H.nondeg v hv).apply_inverse ((g (φ v) w).comp (fderiv ℝ φ v)) Y
    rw [induced_apply] at this
    simp only [hν, map_sub, sub_apply]
    rw [this]; simp
  have hν0 : ν u ≠ 0 := fun h0 => hw ⟨_, (sub_eq_zero.1 h0).symm⟩
  set q : E → ℝ := fun v => g (φ v) (ν v) (ν v) with hq
  have sq' : ContDiffOn ℝ ∞ q Ω := (H.sg.clm_apply sν).clm_apply sν
  have hne : q u ≠ 0 := fun h0 => hν0 (H.complete hu (hνn u hu) hν0 (hνn u hu) h0)
  obtain ⟨ε, h0, hpos⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < ε * q u := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set O : Set E := Ω ∩ (fun v => ε * q v) ⁻¹' Ioi 0 with hOdef
  have hO : IsOpen O := (continuousOn_const.mul sq'.continuousOn).isOpen_inter_preimage H.openΩ
    isOpen_Ioi
  have hsub : O ⊆ Ω := inter_subset_left
  set r : E → ℝ := fun v => √(ε * q v) with hr
  have rpos : ∀ v ∈ O, 0 < r v := fun v hv => Real.sqrt_pos.2 hv.2
  have sr : ContDiffOn ℝ ∞ r O :=
    (contDiffOn_const.mul (sq'.mono hsub)).sqrt fun v hv => ne_of_gt hv.2
  refine ⟨ε, fun v => (r v)⁻¹ • ν v, O, ⟨hu, hpos⟩, hsub, hO, h0,
    (sr.inv fun v hv => (rpos v hv).ne').smul (sν.mono hsub), fun v hv X => ?_, fun v hv => ?_⟩
  · simp [hνn v (hsub hv)]
  · have h1 : r v * r v = ε * q v := Real.mul_self_sqrt (le_of_lt hv.2)
    have h2 := (rpos v hv).ne'
    have h3 : g (φ v) (ν v) (ν v) = ε * (r v * r v) := by
      rw [h1, ← mul_assoc, ← sq, h0, one_mul]
    simp only [map_smul, smul_apply, smul_eq_mul, h3]
    field_simp

variable (N : UnitNormal ε g φ O ξ) (hs : O ⊆ Ω)
include N hs

/-- Formulas of Gauss and Weingarten. -/
theorem gw : GW c ε O (fun v => g (φ v)) (fderiv ℝ φ) (pull g φ) (induced g φ)
    (christoffel (induced g φ)) ξ (shape g φ ξ) := by
  have sΓ := smooth_christoffel H.openΩ H.sind H.nondeg
  have sA : ContDiffOn ℝ ∞ (shape g φ ξ) O :=
    (((smooth_inverse H.sind H.nondeg).mono hs).clm_comp
      (((ContinuousLinearMap.compL ℝ E F ℝ).flip.contDiff.comp_contDiffOn
        (H.sθ.mono hs)).clm_comp ((H.sg.mono hs).clm_comp (H.scov N.isOpen hs N.smooth)))).neg
  have epsne : ε ≠ 0 := by rintro rfl; simpa using N.epsq
  have ξne : ∀ u ∈ O, ξ u ≠ 0 := by
    intro u hu h0
    have := N.unit u hu
    rw [h0] at this
    exact epsne (by simpa using this.symm)
  -- `⟨ξ, ∇̃_X dφ Y⟩ = ⟨A X, Y⟩`
  have nor : ∀ u ∈ O, ∀ X Y, g (φ u) (ξ u) (covAlong g φ (fun v => fderiv ℝ φ v Y) u X) =
      induced g φ u (shape g φ ξ u X) Y := by
    intro u hu X Y
    have e0 : (fun v => g (φ v) (ξ v) (fderiv ℝ φ v Y)) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [N.isOpen.mem_nhds hu] with v hv using N.normal v hv Y
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    rw [H.deriv_g (hs hu) (smooth_diff N.isOpen N.smooth hu) (H.dφ_diff (hs hu) Y)] at e1
    rw [shape_spec (H.nondeg u (hs hu))]
    simp at e1
    linarith
  refine
    { isOpen := N.isOpen
      sθ := H.sθ.mono hs
      sOm := H.spull.mono hs
      sh := H.sind.mono hs
      sΓ := sΓ.mono hs
      sξ := N.smooth
      sA := sA
      epsq := N.epsq
      Gsymm := fun u hu => H.metric.symm _ (H.maps (hs hu))
      first := fun u _ => induced_apply g φ u
      nondeg := fun u hu => H.nondeg u (hs hu)
      tors := fun u hu => christoffel_symm H.openΩ H.sind (fun v hv => H.isymm hv) (hs hu)
      compat := fun u hu => christoffel_compat H.openΩ H.sind (fun v hv => H.isymm hv) H.nondeg
        (hs hu)
      normal := N.normal
      unit := N.unit
      closed := fun u hu => H.closed (hs hu)
      self := fun u hu X Y => ?_
      gaussF := fun u hu X Y => ?_
      wein := fun u hu X => ?_
      curvature := fun u hu X Y Z => ?_ }
  · rw [← nor u hu, H.cov_dφ_symm (hs hu), nor u hu, H.isymm (hs hu)]
  · rw [← H.cov_dφ (hs hu), ← sub_eq_zero]
    refine H.complete (hs hu) (N.normal u hu) (ξne u hu) (fun Z => ?_) ?_
    · simp [N.normal u hu, H.tangential (hs hu), ← induced_apply]
    · rw [H.metric.symm _ (H.maps (hs hu))]
      simp only [map_sub, map_add, map_smul, N.normal u hu, N.unit u hu, nor u hu, smul_eq_mul]
      linear_combination (-(induced g φ u (shape g φ ξ u X) Y)) * N.epsq
  · rw [← covAlong_apply, ← sub_eq_zero]
    refine H.complete (hs hu) (N.normal u hu) (ξne u hu) (fun Z => ?_) ?_
    · have := shape_spec (ξ := ξ) (H.nondeg u (hs hu)) X Z
      rw [induced_apply] at this
      simp [this]
    · have e0 : (fun v => g (φ v) (ξ v) (ξ v)) =ᶠ[𝓝 u] fun _ => ε := by
        filter_upwards [N.isOpen.mem_nhds hu] with v hv using N.unit v hv
      have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
      have dξ := smooth_diff N.isOpen N.smooth hu
      rw [H.deriv_g (hs hu) dξ dξ, H.metric.symm _ (H.maps (hs hu)) (ξ u)] at e1
      have e2 : g (φ u) (fderiv ℝ φ u (shape g φ ξ u X)) (ξ u) = 0 := by
        rw [H.metric.symm _ (H.maps (hs hu)), N.normal u hu]
      simp only [fderiv_fun_const, zero_apply] at e1
      simp only [sub_neg_eq_add, map_add, add_apply, e2]
      linarith
  · have dΓ := (smooth_diff H.openU (smooth_christoffel H.openU H.metric.smooth H.metric.nondeg)
      (H.maps (hs hu))).hasFDerivAt
    have dφ := (smooth_diff H.openΩ H.smooth (hs hu)).hasFDerivAt
    have ddφ := (smooth_diff H.openΩ H.sθ (hs hu)).hasFDerivAt
    have d : HasFDerivAt (fun v => christoffel g (φ v))
        ((fderiv ℝ (christoffel g) (φ u)).comp (fderiv ℝ φ u)) u := dΓ.comp u dφ
    have key : ∀ X Y w, fderiv ℝ (pull g φ) u X Y w =
        fderiv ℝ (christoffel g) (φ u) (fderiv ℝ φ u X) (fderiv ℝ φ u Y) w +
          christoffel g (φ u) (fderiv ℝ (fderiv ℝ φ) u X Y) w := by
      intro X Y w
      have e1 := ((smooth_diff N.isOpen (H.spull.mono hs) hu).hasFDerivAt.clm_apply
        (hasFDerivAt_const Y u))
      have e2 := d.clm_apply (ddφ.clm_apply (hasFDerivAt_const Y u))
      have e3 := congrArg (fun L : E →L[ℝ] F →L[ℝ] F => L X w) (e1.unique e2)
      simpa [add_comm] using e3
    have h1 := H.curvature _ (H.maps (hs hu)) (fderiv ℝ φ u X) (fderiv ℝ φ u Y)
      (fderiv ℝ φ u Z)
    rw [induced_apply, induced_apply, ← h1, curv, key, key, H.closed (hs hu) Y X]
    simp only [pull, ContinuousLinearMap.comp_apply]
    abel

theorem secondFF_eq (hu : u ∈ O) (X Y : E) : secondFF g φ u X Y =
    induced g φ u (shape g φ ξ u X) Y • (ε • ξ u) := by
  rw [secondFF, H.cov_dφ (hs hu), (H.gw N hs).gaussF u hu]
  module

theorem tension_eq (hu : u ∈ O) : tension g φ u = (ε * tr (shape g φ ξ u)) • ξ u := by
  have e : secondFF g φ u = fun X Y => induced g φ u (shape g φ ξ u X) Y • (ε • ξ u) := by
    funext X Y; exact H.secondFF_eq N hs hu X Y
  rw [tension, e, metricTrace_smul_const,
    metricTrace_tr (H.nondeg u (hs hu)) ((H.gw N hs).self u hu), smul_smul, mul_comm]

/-- `H⃗ = H ξ` with `n H = ε tr A`. -/
theorem meanVec_eq (hu : u ∈ O) : meanVec g φ u = meanCurv ε g φ ξ u • ξ u := by
  have := H.tension_eq N hs hu
  rw [tension] at this
  rw [meanVec, this, smul_smul, meanCurv]

theorem smooth_meanCurv : ContDiffOn ℝ ∞ (meanCurv ε g φ ξ) O := by
  have : ContDiffOn ℝ ∞ (fun v => trL (shape g φ ξ v)) O :=
    (trL (E := E)).contDiff.comp_contDiffOn (H.gw N hs).sA
  exact contDiffOn_const.mul (contDiffOn_const.mul this)

theorem trace_shape (u : E) (hn : finrank ℝ E ≠ 0) :
    tr (shape g φ ξ u) = (finrank ℝ E * ε) * meanCurv ε g φ ξ u := by
  have h1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  have h2 := N.epsq
  rw [meanCurv]
  field_simp
  linear_combination (-tr (shape g φ ξ u)) * h2

/-- The rough Laplacian of the mean curvature vector. -/
theorem roughLap_smul (hu : u ∈ O) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f O) {V : E → F}
    (hV : ∀ v ∈ O, V v = f v • ξ v) :
    roughLap g φ V u = (lapl (induced g φ) f u +
        ε * f u * tr ((shape g φ ξ u).comp (shape g φ ξ u))) • ξ u +
      fderiv ℝ φ u ((2 : ℝ) • shape g φ ξ u (grad (induced g φ) f u) +
        f u • grad (induced g φ) (fun v => tr (shape g φ ξ v)) u) := by
  have S := H.gw N hs
  have hD : ∀ v ∈ O, ∀ Y, covAlong g φ V v Y =
      fderiv ℝ f v Y • ξ v - f v • fderiv ℝ φ v (shape g φ ξ v Y) := by
    intro v hv Y
    have e0 : V =ᶠ[𝓝 v] fun w => f w • ξ w := by
      filter_upwards [N.isOpen.mem_nhds hv] with w hw using hV w hw
    rw [covAlong_apply, e0.fderiv_eq, hV v hv]
    exact S.cov_smul hv (smooth_diff N.isOpen hf hv) Y
  have h1 := S.trace_cov2 hu hf hD
  have e : covAlong2 g φ V u = fun X Y =>
      fderiv ℝ (fun v => covAlong g φ V v Y) u X + pull g φ u X (covAlong g φ V u Y) -
        covAlong g φ V u (christoffel (induced g φ) u X Y) := by
    funext X Y; rw [covAlong2, covAlong_apply]
  have e2 : (fun v => (induced g φ v).inverse (fderiv ℝ f v)) = grad (induced g φ) f := rfl
  have e3 : (induced g φ u).inverse (fderiv ℝ f u) = grad (induced g φ) f u := rfl
  have e4 : (induced g φ u).inverse (fderiv ℝ (fun v => tr (shape g φ ξ v)) u) =
    grad (induced g φ) (fun v => tr (shape g φ ξ v)) u := rfl
  rw [roughLap, e, h1, e2, e3, e4, lapl]
  module

/-- **Lemma 2.1.** The equation `Δ H⃗ = L H⃗` is equivalent to its tangential and normal part. -/
theorem split_iff (hu : u ∈ O) (hn : finrank ℝ E ≠ 0) :
    roughLap g φ (meanVec g φ) u = L • meanVec g φ u ↔
      (2 : ℝ) • shape g φ ξ u (grad (induced g φ) (meanCurv ε g φ ξ) u) =
          -(finrank ℝ E * ε * meanCurv ε g φ ξ u) • grad (induced g φ) (meanCurv ε g φ ξ) u ∧
        lapl (induced g φ) (meanCurv ε g φ ξ) u +
            ε * meanCurv ε g φ ξ u * tr ((shape g φ ξ u).comp (shape g φ ξ u)) =
          L * meanCurv ε g φ ξ u := by
  have S := H.gw N hs
  have sH := H.smooth_meanCurv N hs
  have hgr : grad (induced g φ) (fun v => tr (shape g φ ξ v)) u =
      (finrank ℝ E * ε) • grad (induced g φ) (meanCurv ε g φ ξ) u := by
    have : (fun v => tr (shape g φ ξ v)) =
        fun v => (finrank ℝ E * ε) * meanCurv ε g φ ξ v :=
      funext fun v => H.trace_shape N hs v hn
    rw [grad, grad, this, fderiv_const_mul (smooth_diff N.isOpen sH hu), map_smul]
  rw [H.roughLap_smul N hs hu sH (fun v hv => H.meanVec_eq N hs hv), H.meanVec_eq N hs hu, hgr]
  constructor
  · intro heq
    have h1 := S.pair hu (a := (2 : ℝ) • shape g φ ξ u (grad (induced g φ) (meanCurv ε g φ ξ) u) +
      meanCurv ε g φ ξ u • (finrank ℝ E * ε) • grad (induced g φ) (meanCurv ε g φ ξ) u)
      (b := 0) (s := lapl (induced g φ) (meanCurv ε g φ ξ) u +
        ε * meanCurv ε g φ ξ u * tr ((shape g φ ξ u).comp (shape g φ ξ u)) -
          L * meanCurv ε g φ ξ u) (by
        rw [map_zero, sub_smul, mul_smul L, ← heq]; abel)
    refine ⟨?_, sub_eq_zero.1 h1.2⟩
    rw [← sub_eq_zero, ← h1.1]
    module
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    have : -(finrank ℝ E * ε * meanCurv ε g φ ξ u) •
          grad (induced g φ) (meanCurv ε g φ ξ) u +
        meanCurv ε g φ ξ u • (finrank ℝ E * ε) • grad (induced g φ) (meanCurv ε g φ ξ) u = 0 := by
      module
    rw [this, map_zero, add_zero, mul_smul]

/-- The tangential equation suffices for the first-order reduction. -/
theorem intrinsic_of_split {Λ : Option ℝ} (hn : finrank ℝ E ≠ 0)
    (htan : ∀ u ∈ O, (2 : ℝ) • shape g φ ξ u (grad (induced g φ) (meanCurv ε g φ ξ) u) =
      -(finrank ℝ E * ε * meanCurv ε g φ ξ u) • grad (induced g φ) (meanCurv ε g φ ξ) u)
    (hnorm : ∀ l : ℝ, Λ = some l → ∀ u ∈ O, lapl (induced g φ) (meanCurv ε g φ ξ) u +
        ε * meanCurv ε g φ ξ u * tr ((shape g φ ξ u).comp (shape g φ ξ u)) =
          l * meanCurv ε g φ ξ u) :
    Intrinsic c ε Λ O (induced g φ) (christoffel (induced g φ)) (shape g φ ξ)
      (fun v => -(finrank ℝ E * ε / 2) * meanCurv ε g φ ξ v)
      (fun v => -(finrank ℝ E * ε / 2) • grad (induced g φ) (meanCurv ε g φ ξ) v) := by
  have S := H.gw N hs
  have sH := H.smooth_meanCurv N hs
  have sgr : ContDiffOn ℝ ∞ (grad (induced g φ) (meanCurv ε g φ ξ)) O :=
    ((smooth_inverse H.sind H.nondeg).mono hs).clm_apply (smooth_fderiv N.isOpen sH)
  refine
    { isOpen := S.isOpen
      sh := S.sh
      sΓ := S.sΓ
      sA := S.sA
      sκ := contDiffOn_const.mul sH
      sG := sgr.const_smul _
      epsq := S.epsq
      symm := fun u hu => H.isymm (hs hu)
      nondeg := S.nondeg
      tors := S.tors
      compat := S.compat
      self := S.self
      gauss := fun u hu X Y Z => (S.gauss_codazzi hu X Y Z).1
      codazzi := fun u hu X Y => S.codazzi hu X Y
      trace := fun u hu => by rw [H.trace_shape N hs u hn]; ring
      grad := fun u hu X => ?_
      eig := fun u hu => ?_
      lap := fun l hl u hu => ?_ }
  · rw [fderiv_const_mul (smooth_diff N.isOpen sH hu), map_smul, smul_apply, smul_apply,
      Biharmonic.grad, (S.nondeg u hu).apply_inverse]
  · have h1 := htan u hu
    have h2 : shape g φ ξ u (Biharmonic.grad (induced g φ) (meanCurv ε g φ ξ) u) =
        (-(finrank ℝ E * ε / 2) * meanCurv ε g φ ξ u) •
          Biharmonic.grad (induced g φ) (meanCurv ε g φ ξ) u := by
      have h3 := congrArg (fun v => (1 / 2 : ℝ) • v) h1
      simp only [smul_smul] at h3
      norm_num at h3
      rw [h3]; module
    rw [map_smul, h2, smul_comm]
  · have h1 := hnorm l hl u hu
    have h2 : covVec (christoffel (induced g φ))
        (fun v => -(finrank ℝ E * ε / 2) • Biharmonic.grad (induced g φ) (meanCurv ε g φ ξ) v) u =
        -(finrank ℝ E * ε / 2) • covVec (christoffel (induced g φ))
          (Biharmonic.grad (induced g φ) (meanCurv ε g φ ξ)) u := by
      ext X
      rw [covVec_smul (differentiableAt_const _) (smooth_diff N.isOpen sgr hu)]
      simp
    rw [lapl] at h1
    rw [h2, tr_smul]
    linear_combination (-(finrank ℝ E * ε / 2)) * h1

/-- All equations used in Section 2, for `κ = -(n ε / 2) H`. -/
theorem intrinsic (hn : finrank ℝ E ≠ 0)
    (heq : ∀ u ∈ O, roughLap g φ (meanVec g φ) u = L • meanVec g φ u) :
    Intrinsic c ε (some L) O (induced g φ) (christoffel (induced g φ)) (shape g φ ξ)
      (fun v => -(finrank ℝ E * ε / 2) * meanCurv ε g φ ξ v)
      (fun v => -(finrank ℝ E * ε / 2) • grad (induced g φ) (meanCurv ε g φ ξ) v) := by
  refine H.intrinsic_of_split N hs hn (fun u hu => ((H.split_iff N hs hu hn).1 (heq u hu)).1) ?_
  rintro l hl u hu
  cases hl
  exact ((H.split_iff N hs hu hn).1 (heq u hu)).2

end Hypersurface
end Biharmonic
