-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # tensor calculus in coordinates, any signature

A metric on an open subset of a finite dimensional space `F` is a field `g : F → Bil F` of
symmetric nondegenerate bilinear forms. -/

namespace Biharmonic

section Defs
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Tension field of an isometric immersion. -/
def tension [FiniteDimensional ℝ E] (g : F → Bil F) (φ : E → F) (u : E) : F :=
  metricTrace (induced g φ u) (secondFF g φ u)

/-- Bitension field, Jiang's first variation of the bienergy. -/
def bitension [FiniteDimensional ℝ E] (g : F → Bil F) (φ : E → F) (u : E) : F :=
  -roughLap g φ (tension g φ) u -
    metricTrace (induced g φ u) (fun X Y =>
      curv (christoffel g) (φ u) (fderiv ℝ φ u X) (tension g φ u) (fderiv ℝ φ u Y))

end Defs

section Basic
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem smooth_fderiv {f : E → W} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

theorem smooth_diff {f : E → W} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {u : E} (hu : u ∈ U) : DifferentiableAt ℝ f u :=
  (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)

theorem second_symm {f : E → W} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {u : E} (hu : u ∈ U) (X Y : E) : fderiv ℝ (fderiv ℝ f) u X Y = fderiv ℝ (fderiv ℝ f) u Y X :=
  ((hf.contDiffAt (hU.mem_nhds hu)).isSymmSndFDerivAt (by simp)) X Y

theorem Nondeg.invertible [FiniteDimensional ℝ F] {B : Bil F} (hB : Nondeg B) :
    B.IsInvertible := by
  have hinj : Function.Injective (B : F →ₗ[ℝ] (F →L[ℝ] ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun X hX => hB X fun Y => ?_
    simpa using congrArg (fun f : F →L[ℝ] ℝ => f Y) hX
  have hdim : finrank ℝ F = finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, by ext; rfl⟩

theorem Nondeg.apply_inverse [FiniteDimensional ℝ F] {B : Bil F} (hB : Nondeg B)
    (f : F →L[ℝ] ℝ) (Y : F) : B (B.inverse f) Y = f Y := by
  have := (hB.invertible.inverse_apply_eq (x := B.inverse f) (y := f)).1 rfl
  rw [← this]

theorem Nondeg.ext {B : Bil F} (hB : Nondeg B) {X Y : F} (h : ∀ Z, B X Z = B Y Z) : X = Y :=
  sub_eq_zero.1 (hB _ fun Z => by simp [h Z])

theorem koszul_apply (g : F → Bil F) (u X Y Z : F) : koszul g u X Y Z =
    1 / 2 * (fderiv ℝ g u X Y Z + fderiv ℝ g u Y X Z - fderiv ℝ g u Z X Y) := by
  simp [koszul]

theorem christoffel_apply (g : F → Bil F) (u X Y : F) :
    christoffel g u X Y = (g u).inverse (koszul g u X Y) := rfl

variable [FiniteDimensional ℝ F] {g : F → Bil F} {U : Set F}

theorem smooth_inverse (hg : ContDiffOn ℝ ∞ g U) (hnd : ∀ v ∈ U, Nondeg (g v)) :
    ContDiffOn ℝ ∞ (fun v => (g v).inverse) U := fun v hv =>
  ((hnd v hv).invertible.contDiffAt_map_inverse).comp_contDiffWithinAt v (hg v hv)

theorem smooth_christoffel (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hnd : ∀ v ∈ U, Nondeg (g v)) : ContDiffOn ℝ ∞ (christoffel g) U := by
  have h1 := smooth_fderiv hU hg
  have h2 := smooth_inverse hg hnd
  have h3 : ContDiffOn ℝ ∞ (fun v => (fderiv ℝ g v).flip) U :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F (F →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      h1
  have h4 : ContDiffOn ℝ ∞ (koszul g) U :=
    ((h1.add h3).sub (contDiffOn_const.clm_comp h3)).const_smul _
  exact ((ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) F).contDiff.comp_contDiffOn h2).clm_comp h4

theorem g_christoffel {v : F} (hnd : Nondeg (g v)) (X Y Z : F) :
    g v (christoffel g v X Y) Z = koszul g v X Y Z := by
  rw [christoffel_apply, hnd.apply_inverse]

/-- Symmetry of the derivative of a symmetric form. -/
theorem fderiv_bil_symm (hU : IsOpen U) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F → Bil W} (hg : ContDiffOn ℝ ∞ G U)
    (hs : ∀ v ∈ U, ∀ X Y, G v X Y = G v Y X) {v : F} (hv : v ∈ U) (X : F) (Y Z : W) :
    fderiv ℝ G v X Y Z = fderiv ℝ G v X Z Y := by
  have hd := (smooth_diff hU hg hv).hasFDerivAt
  have e1 := ((hd.clm_apply (hasFDerivAt_const Y v)).clm_apply (hasFDerivAt_const Z v))
  have e2 := ((hd.clm_apply (hasFDerivAt_const Z v)).clm_apply (hasFDerivAt_const Y v))
  have e3 : (fun u => G u Y Z) =ᶠ[𝓝 v] fun u => G u Z Y := by
    filter_upwards [hU.mem_nhds hv] with u hu using hs u hu Y Z
  have := congrArg (fun L : F →L[ℝ] ℝ => L X) (e1.unique (e2.congr_of_eventuallyEq e3))
  simpa using this

theorem christoffel_symm (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ v ∈ U, ∀ X Y, g v X Y = g v Y X) {v : F} (hv : v ∈ U)
    (X Y : F) : christoffel g v X Y = christoffel g v Y X := by
  rw [christoffel_apply, christoffel_apply]
  congr 1
  ext Z
  rw [koszul_apply, koszul_apply, fderiv_bil_symm hU hg hs hv Z X Y]
  ring

theorem christoffel_compat (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ v ∈ U, ∀ X Y, g v X Y = g v Y X) (hnd : ∀ v ∈ U, Nondeg (g v)) {v : F} (hv : v ∈ U)
    (X Y Z : F) : fderiv ℝ g v X Y Z =
      g v (christoffel g v X Y) Z + g v Y (christoffel g v X Z) := by
  rw [hs v hv Y, g_christoffel (hnd v hv), g_christoffel (hnd v hv), koszul_apply, koszul_apply,
    fderiv_bil_symm hU hg hs hv X Z Y, fderiv_bil_symm hU hg hs hv Z X Y,
    fderiv_bil_symm hU hg hs hv Y X Z]
  ring

/-- Koszul: a torsion free metric connection is given by the Christoffel symbols. -/
theorem koszul_unique {v : F} (T : F → F → F → ℝ) (hT : ∀ X Y Z, T X Y Z = T Y X Z)
    (hc : ∀ X Y Z, fderiv ℝ g v X Y Z = T X Y Z + T X Z Y) (X Y Z : F) :
    T X Y Z = koszul g v X Y Z := by
  rw [koszul_apply, hc, hc, hc, hT Z X Y, hT Z Y X, hT Y X Z]
  ring

end Basic

section Trace
variable {E W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

@[simp] theorem tr_add (S T : E →L[ℝ] E) : tr (S + T) = tr S + tr T := by simp [tr]
@[simp] theorem tr_sub (S T : E →L[ℝ] E) : tr (S - T) = tr S - tr T := by simp [tr]
@[simp] theorem tr_neg (S : E →L[ℝ] E) : tr (-S) = -tr S := by simp [tr]
@[simp] theorem tr_smul (r : ℝ) (S : E →L[ℝ] E) : tr (r • S) = r * tr S := by simp [tr]
theorem tr_comm (S T : E →L[ℝ] E) : tr (S.comp T) = tr (T.comp S) :=
  LinearMap.trace_mul_comm ℝ (S : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] E)
theorem tr_smulRight (f : E →L[ℝ] ℝ) (e : E) : tr (f.smulRight e) = f e := by
  have : ((f.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E) = (f : E →ₗ[ℝ] ℝ).smulRight e := by ext; rfl
  rw [tr, this, LinearMap.trace_smulRight]; rfl

/-- The trace as a continuous linear map. -/
def trL : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := tr, map_add' := tr_add, map_smul' := fun r S => by simp } :
      (E →L[ℝ] E) →ₗ[ℝ] ℝ)

@[simp] theorem trL_apply (T : E →L[ℝ] E) : trL T = tr T := rfl

theorem tr_eq_sum (T : E →L[ℝ] E) : tr T = ∑ i, (finBasis ℝ E).coord i (T (finBasis ℝ E i)) := by
  rw [tr, LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem metricTrace_tr {h : Bil E} (hnd : Nondeg h)
    {T : E →L[ℝ] E} (hT : ∀ X Y, h (T X) Y = h X (T Y)) :
    metricTrace h (fun X Y => h (T X) Y) = tr T := by
  rw [tr_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change h (T _) _ = _
  rw [hT, hnd.apply_inverse]
  rfl

theorem metricTrace_add (h : Bil E) (S T : E → E → W) :
    metricTrace h (fun X Y => S X Y + T X Y) = metricTrace h S + metricTrace h T :=
  Finset.sum_add_distrib

theorem metricTrace_sub (h : Bil E) (S T : E → E → W) :
    metricTrace h (fun X Y => S X Y - T X Y) = metricTrace h S - metricTrace h T :=
  Finset.sum_sub_distrib _ _

theorem metricTrace_map (h : Bil E) (L : W →L[ℝ] W') (T : E → E → W) :
    metricTrace h (fun X Y => L (T X Y)) = L (metricTrace h T) := by
  simp [metricTrace, map_sum]

theorem metricTrace_smul_const (h : Bil E) (T : E → E → ℝ) (w : W) :
    metricTrace h (fun X Y => T X Y • w) = metricTrace h T • w := by
  simp [metricTrace, Finset.sum_smul]

/-- `∑ f(bᵢ) h⁻¹ bⁱ` is the vector dual to `f`. -/
theorem sum_dual {h : Bil E} (hnd : Nondeg h) (f : E →L[ℝ] ℝ) :
    metricTrace h (fun X Y => f Y • X) = h.inverse f := by
  refine hnd.ext fun Z => ?_
  rw [hnd.apply_inverse]
  conv_rhs => rw [← (finBasis ℝ E).sum_repr Z]
  simp only [metricTrace, map_sum, sum_apply, map_smul,
    smul_apply, hnd.apply_inverse, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A symmetric trace may be taken in either order. -/
theorem metricTrace_swap {h : Bil E} (hs : ∀ X Y, h X Y = h Y X) (hnd : Nondeg h)
    (T : E →L[ℝ] E →L[ℝ] W) :
    metricTrace h (fun X Y => T X Y) = metricTrace h (fun X Y => T Y X) := by
  set b := finBasis ℝ E
  set d : Fin _ → E := fun i => h.inverse (LinearMap.toContinuousLinearMap (b.coord i)) with hd
  have hdual : ∀ i Z, h (d i) Z = b.repr Z i := fun i Z => hnd.apply_inverse _ _
  have expand : ∀ Z, Z = ∑ i, h Z (b i) • d i := fun Z => by
    refine hnd.ext fun Y => ?_
    conv_lhs => rw [← b.sum_repr Y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hdual, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have expand' : ∀ Z, Z = ∑ i, h (d i) Z • b i := fun Z => by
    simp only [hdual]; exact (b.sum_repr Z).symm
  change ∑ i, T (d i) (b i) = ∑ i, T (b i) (d i)
  have l1 : ∀ i, T (b i) (d i) = ∑ j, h (b i) (b j) • T (d j) (d i) := fun i => by
    conv_lhs => rw [expand (b i)]
    simp [map_sum]
  have l2 : ∀ j, T (d j) (b j) = ∑ i, h (b j) (b i) • T (d j) (d i) := fun j => by
    conv_lhs => rw [expand (b j)]
    simp [map_sum]
  simp only [l1, l2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]

end Trace
end Biharmonic
