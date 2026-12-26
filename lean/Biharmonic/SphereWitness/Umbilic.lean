-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # hyperplane sections of the unit sphere, in coordinates

`ψ` parametrizes an open set of the unit sphere of `V` and `f` is an immersion of codimension one
such that `ψ ∘ f` lies in the hyperplane `⟨x, p⟩ = t`, where `‖p‖ = 1` and `s² + t² = 1`, `s ≠ 0`.
The normal field is the lift of `(t x - p) / s`, and the shape operator is `-(t / s)`. -/

namespace Biharmonic
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The tangent vector of the sphere which is represented by `w ∈ V`, for `w ⊥ ψ v`. -/
def sphLift (ψ : F → V) (v : F) (w : V) : F :=
  (induced (flat V) ψ v).inverse ((innerSL ℝ w).comp (fderiv ℝ ψ v))

namespace SpherePatch
variable {ψ : F → V} {U : Set F} (P : SpherePatch ψ U) {v : F}
include P

theorem fderiv_sphLift (hv : v ∈ U) {w : V} (hw : inner ℝ w (ψ v) = 0) :
    fderiv ℝ ψ v (sphLift ψ v w) = w := by
  have h0 : ψ v ≠ 0 := by
    intro h; have := P.norm_one v hv; rw [h, norm_zero] at this; exact zero_ne_one this
  have key : w - fderiv ℝ ψ v (sphLift ψ v w) = 0 := by
    refine P.hyper.complete hv (P.normal.normal v hv) h0 (fun Y => ?_) ?_
    · have h1 := (P.nondeg v hv).apply_inverse ((innerSL ℝ w).comp (fderiv ℝ ψ v)) Y
      rw [induced_apply, flat_apply] at h1
      rw [flat_apply, inner_sub_left, sphLift, h1]; simp
    · have h1 := P.normal.normal v hv (sphLift ψ v w)
      rw [flat_apply, real_inner_comm] at h1
      rw [flat_apply, inner_sub_left, hw, h1, sub_zero]
  exact (sub_eq_zero.1 key).symm

/-- Second derivative of the position vector. -/
theorem second (hv : v ∈ U) (X Y : F) : fderiv ℝ (fderiv ℝ ψ) v X Y =
    fderiv ℝ ψ v (christoffel (induced (flat V) ψ) v X Y) -
      induced (flat V) ψ v X Y • ψ v := by
  have h1 := (P.hyper.gw P.normal subset_rfl).gaussF v hv X Y
  rw [P.shape_eq hv, pull, flat_christoffel] at h1
  simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp, zero_apply, add_zero, neg_apply,
    map_neg, one_mul, neg_smul] at h1
  rw [h1, sub_eq_add_neg]; rfl

end SpherePatch

/-- A piece of hypersurface of the unit sphere in the hyperplane `⟨x, p⟩ = t`. -/
structure Slice (ψ : F → V) (U : Set F) (f : E → F) (Ω : Set E) (p : V) (s t : ℝ) : Prop where
  patch : SpherePatch ψ U
  imm : IsoImm (induced (flat V) ψ) U f Ω
  codim : finrank ℝ F = finrank ℝ E + 1
  unit : ‖p‖ = 1
  height : ∀ u ∈ Ω, inner ℝ (ψ (f u)) p = t
  circle : s ^ 2 + t ^ 2 = 1
  pos : s ≠ 0

/-- The unit normal, as a vector of `V`. -/
def sliceNu (ψ : F → V) (f : E → F) (p : V) (s t : ℝ) (u : E) : V :=
  s⁻¹ • (t • ψ (f u) - p)

/-- The unit normal field in coordinates. -/
def sliceXi (ψ : F → V) (f : E → F) (p : V) (s t : ℝ) (u : E) : F :=
  sphLift ψ (f u) (sliceNu ψ f p s t u)

namespace Slice
variable {ψ : F → V} {U : Set F} {f : E → F} {Ω : Set E} {p : V} {s t : ℝ}
  (S : Slice ψ U f Ω p s t) {u : E}
include S

theorem hyper : Hypersurface 1 (induced (flat V) ψ) U f Ω :=
  { S.imm with
    codim := S.codim
    curvature := S.patch.curvature_one.curvature }

theorem sq_one (hu : u ∈ Ω) : inner ℝ (ψ (f u)) (ψ (f u)) = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, S.patch.norm_one _ (S.imm.maps hu)]; norm_num

theorem nu_perp (hu : u ∈ Ω) : inner ℝ (sliceNu ψ f p s t u) (ψ (f u)) = 0 := by
  rw [sliceNu, inner_smul_left, inner_sub_left, inner_smul_left, S.sq_one hu,
    real_inner_comm, S.height u hu]
  simp

theorem lift_xi (hu : u ∈ Ω) :
    fderiv ℝ ψ (f u) (sliceXi ψ f p s t u) = sliceNu ψ f p s t u :=
  S.patch.fderiv_sphLift (S.imm.maps hu) (S.nu_perp hu)

theorem hasFDerivAt_comp (hu : u ∈ Ω) :
    HasFDerivAt (fun v => ψ (f v)) ((fderiv ℝ ψ (f u)).comp (fderiv ℝ f u)) u :=
  (smooth_diff S.patch.openΩ S.patch.smooth (S.imm.maps hu)).hasFDerivAt.comp u
    (smooth_diff S.imm.openΩ S.imm.smooth hu).hasFDerivAt

theorem height_deriv (hu : u ∈ Ω) (X : E) :
    inner ℝ p (fderiv ℝ ψ (f u) (fderiv ℝ f u X)) = 0 := by
  have h1 := ((innerSL ℝ p).hasFDerivAt (x := ψ (f u))).comp u (S.hasFDerivAt_comp hu)
  have h2 : (innerSL ℝ p ∘ fun v => ψ (f v)) =ᶠ[𝓝 u] fun _ => t := by
    filter_upwards [S.imm.openΩ.mem_nhds hu] with v hv
    change inner ℝ p (ψ (f v)) = t
    rw [real_inner_comm, S.height v hv]
  have h3 := h1.unique ((hasFDerivAt_const t u).congr_of_eventuallyEq h2)
  exact congrArg (fun L : E →L[ℝ] ℝ => L X) h3

theorem hasFDerivAt_nu (hu : u ∈ Ω) : HasFDerivAt (sliceNu ψ f p s t)
    ((t / s) • (fderiv ℝ ψ (f u)).comp (fderiv ℝ f u)) u := by
  have h1 := (((S.hasFDerivAt_comp hu).const_smul t).sub_const p).const_smul s⁻¹
  rw [smul_smul, inv_mul_eq_div] at h1
  exact h1

theorem smooth_nu : ContDiffOn ℝ ∞ (sliceNu ψ f p s t) Ω :=
  (((S.patch.smooth.comp S.imm.smooth S.imm.maps).const_smul t).sub contDiffOn_const).const_smul _

theorem smooth_xi : ContDiffOn ℝ ∞ (sliceXi ψ f p s t) Ω := by
  have h1 := (smooth_inverse S.patch.toIsoImm.sind S.patch.nondeg).comp S.imm.smooth S.imm.maps
  have h2 := S.patch.toIsoImm.sθ.comp S.imm.smooth S.imm.maps
  have h3 : ContDiffOn ℝ ∞ (fun v => innerSL ℝ (sliceNu ψ f p s t v)) Ω :=
    (innerSL ℝ (E := V)).contDiff.comp_contDiffOn S.smooth_nu
  exact h1.clm_apply (h3.clm_comp h2)

theorem normal : UnitNormal 1 (induced (flat V) ψ) f Ω (sliceXi ψ f p s t) where
  isOpen := S.imm.openΩ
  epsq := by norm_num
  smooth := S.smooth_xi
  normal u hu X := by
    have h1 := S.patch.normal.normal _ (S.imm.maps hu) (fderiv ℝ f u X)
    rw [flat_apply] at h1
    rw [induced_apply, flat_apply, S.lift_xi hu, sliceNu, inner_smul_left, inner_sub_left,
      inner_smul_left, h1, S.height_deriv hu]
    simp
  unit u hu := by
    have hs := S.pos
    have hp : inner ℝ p p = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, S.unit]; norm_num
    rw [induced_apply, flat_apply, S.lift_xi hu, sliceNu]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, S.sq_one hu,
      S.height u hu, real_inner_comm (ψ (f u)) p, hp, conj_trivial]
    field_simp
    linear_combination -S.circle

/-- The section is totally umbilic, with shape operator `-(t / s)`. -/
theorem shape_eq (hu : u ∈ Ω) : shape (induced (flat V) ψ) f (sliceXi ψ f p s t) u =
    (-(t / s)) • (1 : E →L[ℝ] E) := by
  have hv := S.imm.maps hu
  -- `dψ (∇̃_X ξ) = (t / s) dψ (df X) + ⟨df X, ξ⟩ ψ`
  have key : ∀ X, fderiv ℝ ψ (f u) (covAlong (induced (flat V) ψ) f (sliceXi ψ f p s t) u X) =
      (t / s) • fderiv ℝ ψ (f u) (fderiv ℝ f u X) +
        induced (flat V) ψ (f u) (fderiv ℝ f u X) (sliceXi ψ f p s t u) • ψ (f u) := by
    intro X
    have d1 := (smooth_diff S.patch.openΩ S.patch.toIsoImm.sθ hv).hasFDerivAt.comp u
      (smooth_diff S.imm.openΩ S.imm.smooth hu).hasFDerivAt
    have d2 := d1.clm_apply (smooth_diff S.imm.openΩ S.smooth_xi hu).hasFDerivAt
    have e0 : (fun v => (fderiv ℝ ψ ∘ f) v (sliceXi ψ f p s t v)) =ᶠ[𝓝 u]
        sliceNu ψ f p s t := by
      filter_upwards [S.imm.openΩ.mem_nhds hu] with v hv using S.lift_xi hv
    have e1 := congrArg (fun L : E →L[ℝ] V => L X)
      (d2.unique ((S.hasFDerivAt_nu hu).congr_of_eventuallyEq e0))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      smul_apply, Function.comp_apply] at e1
    rw [S.patch.second hv] at e1
    rw [covAlong_apply, map_add, ← e1]
    simp only [pull, ContinuousLinearMap.comp_apply]
    abel
  ext X
  refine (S.imm.nondeg u hu).ext fun Y => ?_
  have h1 := S.patch.normal.normal _ hv (fderiv ℝ f u Y)
  rw [flat_apply] at h1
  rw [shape_spec (S.imm.nondeg u hu), induced_apply (flat V), flat_apply, key, inner_add_left,
    inner_smul_left, inner_smul_left, h1]
  simp [induced_apply]

theorem tr_one : tr (1 : E →L[ℝ] E) = finrank ℝ E := LinearMap.trace_id ℝ E

theorem meanCurv_eq (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t) u = -(t / s) := by
  have hn1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [meanCurv, S.shape_eq hu, tr_smul, S.tr_one]
  field_simp

theorem tr_sq (hu : u ∈ Ω) : tr ((shape (induced (flat V) ψ) f (sliceXi ψ f p s t) u).comp
    (shape (induced (flat V) ψ) f (sliceXi ψ f p s t) u)) = finrank ℝ E * (t / s) ^ 2 := by
  have : ((-(t / s)) • (1 : E →L[ℝ] E)).comp ((-(t / s)) • (1 : E →L[ℝ] E)) =
      ((t / s) ^ 2) • (1 : E →L[ℝ] E) := by
    ext X; simp [smul_smul, sq]
  rw [S.shape_eq hu, this, tr_smul, S.tr_one, mul_comm]

theorem grad_zero (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) : grad (induced (induced (flat V) ψ) f)
    (meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t)) u = 0 := by
  have e0 : meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t) =ᶠ[𝓝 u]
      fun _ => -(t / s) := by
    filter_upwards [S.imm.openΩ.mem_nhds hu] with w hw using S.meanCurv_eq hn hw
  rw [grad, e0.fderiv_eq]; simp

theorem lapl_zero (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) : lapl (induced (induced (flat V) ψ) f)
    (meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t)) u = 0 := by
  have e0 : grad (induced (induced (flat V) ψ) f)
      (meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t)) =ᶠ[𝓝 u] fun _ => (0 : E) := by
    filter_upwards [S.imm.openΩ.mem_nhds hu] with v hv using S.grad_zero hn hv
  have : covVec (christoffel (induced (induced (flat V) ψ) f))
      (grad (induced (induced (flat V) ψ) f)
        (meanCurv 1 (induced (flat V) ψ) f (sliceXi ψ f p s t))) u = 0 := by
    ext X
    rw [covVec_apply, e0.fderiv_eq, S.grad_zero hn hu]; simp
  rw [lapl, this]; simp [tr]

/-- Equation (1.1) for the section: `t = 0` or `n (t / s)² = L`. -/
theorem meanEq_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) (L : ℝ) :
    roughLap (induced (flat V) ψ) f (meanVec (induced (flat V) ψ) f) u =
        L • meanVec (induced (flat V) ψ) f u ↔
      t = 0 ∨ finrank ℝ E * (t / s) ^ 2 = L := by
  rw [S.hyper.split_iff S.normal subset_rfl hu hn, S.grad_zero hn hu, S.lapl_zero hn hu,
    S.meanCurv_eq hn hu, S.tr_sq hu]
  have hs := S.pos
  constructor
  · rintro ⟨-, h⟩
    by_cases h0 : t = 0
    · exact Or.inl h0
    · right
      have h1 : t / s ≠ 0 := div_ne_zero h0 hs
      exact mul_left_cancel₀ h1 (by linear_combination -h)
  · rintro (h | h)
    · simp [h]
    · refine ⟨by simp, ?_⟩
      rw [h]; ring

/-- The bitension field of the section vanishes exactly if `t = 0` or `t² = s²`. -/
theorem bitension_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    bitension (induced (flat V) ψ) f u = 0 ↔ t = 0 ∨ t ^ 2 = s ^ 2 := by
  have hn1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  have hs := S.pos
  rw [S.hyper.biharmonic_iff hn hu, S.meanEq_iff hn hu]
  refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := mul_left_cancel₀ hn1 h
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hs)] at h1
    exact h1
  · rw [div_pow, h, div_self (pow_ne_zero 2 hs)]

/-- `⟨H⃗, H⃗⟩ = (t / s)²`. -/
theorem sqMean_eq (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    sqMean (induced (flat V) ψ) f u = (t / s) ^ 2 := by
  rw [S.hyper.sqMean_eq S.normal subset_rfl hu, S.meanCurv_eq hn hu]; ring

/-- The scalar curvature is `n (n - 1) / s²`, as for a sphere of radius `s`. -/
theorem scalar_eq (hu : u ∈ Ω) : scalarCurv (induced (induced (flat V) ψ) f) u =
    finrank ℝ E * (finrank ℝ E - 1) / s ^ 2 := by
  have hs := S.pos
  rw [S.hyper.scalar_eq S.normal subset_rfl hu, S.tr_sq hu, S.shape_eq hu, tr_smul, S.tr_one]
  field_simp
  linear_combination (finrank ℝ E * (finrank ℝ E - 1) : ℝ) * S.circle

end Slice
end Biharmonic
