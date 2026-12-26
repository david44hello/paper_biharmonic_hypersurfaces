-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Extrinsic

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # the theorems of the introduction in one coordinate chart
-/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- `⟨H⃗, H⃗⟩`, which is `ε H²` for each unit normal field. -/
def sqMean (g : F → Bil F) (φ : E → F) (u : E) : ℝ :=
  g (φ u) (meanVec g φ u) (meanVec g φ u)

variable {c ε L : ℝ} {g : F → Bil F} {U : Set F} {φ ξ : E → F} {Ω O : Set E}

namespace Hypersurface
variable (H : Hypersurface c g U φ Ω) (N : UnitNormal ε g φ O ξ) (hs : O ⊆ Ω) {u : E}
include H N hs

/-- `⟨∇H, ∇H⟩ = 0`. First statement of Theorem 1.3. -/
theorem null_gradient (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E) (heq : MeanEq g φ L Ω)
    (hu : u ∈ O) : induced g φ u (grad (induced g φ) (meanCurv ε g φ ξ) u)
      (grad (induced g φ) (meanCurv ε g φ ξ) u) = 0 := by
  have hn0 : finrank ℝ E ≠ 0 := by omega
  have I := H.intrinsic N hs hn0 (L := L) fun v hv => heq v (hs hv)
  have h1 := I.null_gradient hNo hn hu
  have hε : ε ≠ 0 := by rintro rfl; simpa using N.epsq
  have hk : -((finrank ℝ E : ℝ) * ε / 2) ≠ 0 := by
    have : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn0
    exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero this hε) two_ne_zero)
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hk)).resolve_left hk

/-- The gradient of `H` vanishes in the two cases of Theorem 1.3. -/
theorem grad_zero (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E) (heq : MeanEq g φ L Ω)
    (hcase : DefiniteOn (induced g φ) Ω ∨ ShapeDiagonalizable g φ Ω) (hu : u ∈ O) :
    grad (induced g φ) (meanCurv ε g φ ξ) u = 0 := by
  rcases hcase with hd | hd
  · exact hd u (hs hu) _ (H.null_gradient N hs hNo hn heq hu)
  · have hn0 : finrank ℝ E ≠ 0 := by omega
    have I := H.intrinsic N hs hn0 (L := L) fun v hv => heq v (hs hv)
    have h1 := I.gradient_zero_of_diagonalizable (fun v hv => I.null_gradient hNo hn hv)
      (hd ε ξ O N hs) hu
    have hε : ε ≠ 0 := by rintro rfl; simpa using N.epsq
    have hk : -((finrank ℝ E : ℝ) * ε / 2) ≠ 0 := by
      have : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn0
      exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero this hε) two_ne_zero)
    exact (smul_eq_zero.1 h1).resolve_left hk

theorem fderiv_meanCurv_zero (hgr : grad (induced g φ) (meanCurv ε g φ ξ) u = 0) (hu : u ∈ O) :
    fderiv ℝ (meanCurv ε g φ ξ) u = 0 := by
  ext Y
  rw [← (H.nondeg u (hs hu)).apply_inverse (fderiv ℝ (meanCurv ε g φ ξ) u) Y]
  have : (induced g φ u).inverse (fderiv ℝ (meanCurv ε g φ ξ) u) = 0 := hgr
  rw [this]; simp

theorem sqMean_eq (hu : u ∈ O) : sqMean g φ u = ε * meanCurv ε g φ ξ u ^ 2 := by
  rw [sqMean, H.meanVec_eq N hs hu]
  simp only [map_smul, smul_apply, N.unit u hu, smul_eq_mul]
  ring

/-- If `H` is constant and not zero, then `ε tr A² = L`. -/
theorem trace_sq (hn : 2 ≤ finrank ℝ E) (heq : MeanEq g φ L Ω)
    (hgr : ∀ v ∈ O, grad (induced g φ) (meanCurv ε g φ ξ) v = 0) (hu : u ∈ O)
    (h0 : sqMean g φ u ≠ 0) :
    ε * tr ((shape g φ ξ u).comp (shape g φ ξ u)) = L := by
  have h1 := ((H.split_iff N hs hu (by omega)).1 (heq u (hs hu))).2
  have h2 : lapl (induced g φ) (meanCurv ε g φ ξ) u = 0 := by
    have e0 : grad (induced g φ) (meanCurv ε g φ ξ) =ᶠ[𝓝 u] fun _ => (0 : E) := by
      filter_upwards [N.isOpen.mem_nhds hu] with v hv using hgr v hv
    have : covVec (christoffel (induced g φ)) (grad (induced g φ) (meanCurv ε g φ ξ)) u = 0 := by
      ext X
      rw [covVec_apply, e0.fderiv_eq, hgr u hu]
      simp
    rw [lapl, this]; simp [tr]
  have h3 : meanCurv ε g φ ξ u ≠ 0 := by
    intro h3
    rw [H.sqMean_eq N hs hu, h3] at h0
    simp at h0
  rw [h2, zero_add] at h1
  exact mul_right_cancel₀ h3 (by linear_combination h1)

omit N hs in
/-- `⟨H⃗, H⃗⟩` has zero derivative. -/
theorem sqMean_deriv (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E) (heq : MeanEq g φ L Ω)
    (hcase : DefiniteOn (induced g φ) Ω ∨ ShapeDiagonalizable g φ Ω) (hu : u ∈ Ω) :
    HasFDerivAt (sqMean g φ) (0 : E →L[ℝ] ℝ) u := by
  obtain ⟨ε, ξ, O, huO, hs, N⟩ := H.exists_normal hu
  have h1 := H.fderiv_meanCurv_zero N hs (H.grad_zero N hs hNo hn heq hcase huO) huO
  have h2 := (smooth_diff N.isOpen (H.smooth_meanCurv N hs) huO).hasFDerivAt
  rw [h1] at h2
  have h3 := (h2.pow 2).const_mul ε
  have e0 : sqMean g φ =ᶠ[𝓝 u] fun v => ε * meanCurv ε g φ ξ v ^ 2 := by
    filter_upwards [N.isOpen.mem_nhds huO] with v hv using H.sqMean_eq N hs hv
  refine HasFDerivAt.congr_of_eventuallyEq ?_ e0
  simpa using h3

omit N hs in
/-- If `⟨H⃗, H⃗⟩ = 0`, then the hypersurface is minimal at the point. -/
theorem meanVec_zero (hu : u ∈ Ω) (h0 : sqMean g φ u = 0) : meanVec g φ u = 0 := by
  obtain ⟨ε, ξ, O, huO, hs, N⟩ := H.exists_normal hu
  have hε : ε ≠ 0 := by rintro rfl; simpa using N.epsq
  rw [H.sqMean_eq N hs huO] at h0
  have h1 : meanCurv ε g φ ξ u = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h0).resolve_left hε)
  rw [H.meanVec_eq N hs huO, h1, zero_smul]

omit N hs in
/-- Induced metrics of a definite ambient metric are definite. -/
theorem definite_of_ambient (hd : DefiniteOn g U) : DefiniteOn (induced g φ) Ω := by
  intro u hu X hX
  rw [induced_apply] at hX
  refine H.nondeg u hu X fun Y => ?_
  rw [induced_apply, hd _ (H.maps hu) _ hX]; simp

omit N hs in
/-- A hypersurface is biharmonic exactly if equation (1.1) holds with `L = n c`, see Lemma 2.1. -/
theorem biharmonic_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    bitension g φ u = 0 ↔
      roughLap g φ (meanVec g φ) u = ((finrank ℝ E : ℝ) * c) • meanVec g φ u := by
  obtain ⟨ε, ξ, O, huO, hs, N⟩ := H.exists_normal hu
  have hn1 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ E : ℝ) with hnd
  have hT : ∀ v, tension g φ v = n • meanVec g φ v := by
    intro v
    rw [meanVec, tension, smul_smul, mul_inv_cancel₀ hn1, one_smul]
  have sH := H.smooth_meanCurv N hs
  have r1 := H.roughLap_smul N hs huO sH (fun v hv => H.meanVec_eq N hs hv)
  have r2 : roughLap g φ (tension g φ) u = n • roughLap g φ (meanVec g φ) u := by
    have hc : ∀ (V : E → F) (v : E), DifferentiableAt ℝ V v →
        covAlong g φ (fun w => n • V w) v = n • covAlong g φ V v := by
      intro V v hV
      ext Y
      rw [covAlong_apply, smul_apply, covAlong_apply, fderiv_fun_const_smul hV]
      simp
    have sV : ContDiffOn ℝ ∞ (meanVec g φ) O :=
      (sH.smul N.smooth).congr fun v hv => H.meanVec_eq N hs hv
    have dV : ∀ v ∈ O, DifferentiableAt ℝ (meanVec g φ) v := fun v hv =>
      smooth_diff N.isOpen sV hv
    have e0 : tension g φ = fun w => n • meanVec g φ w := funext hT
    have h2 : covAlong2 g φ (tension g φ) u = fun X Y =>
        (n • ContinuousLinearMap.id ℝ F) (covAlong2 g φ (meanVec g φ) u X Y) := by
      funext X Y
      have e1 : (fun v => covAlong g φ (tension g φ) v Y) =ᶠ[𝓝 u]
          fun v => n • covAlong g φ (meanVec g φ) v Y := by
        filter_upwards [N.isOpen.mem_nhds huO] with v hv
        rw [e0, hc _ v (dV v hv)]; rfl
      have dW : DifferentiableAt ℝ (fun v => covAlong g φ (meanVec g φ) v Y) u :=
        (smooth_diff N.isOpen (H.toIsoImm.scov N.isOpen hs sV) huO).clm_apply
          (differentiableAt_const Y)
      have e3 : covAlong g φ (tension g φ) u Y = n • covAlong g φ (meanVec g φ) u Y :=
        e1.self_of_nhds
      rw [covAlong2, covAlong_apply, e1.fderiv_eq, e3,
        ← covAlong_apply g φ (fun v => n • covAlong g φ (meanVec g φ) v Y), hc _ u dW, e0,
        hc _ u (dV u huO), covAlong2]
      simp [smul_sub]
    rw [roughLap, h2, metricTrace_map, roughLap]; simp
  have hnor : ∀ X, g (φ u) (meanVec g φ u) (fderiv ℝ φ u X) = 0 := fun X => by
    rw [H.meanVec_eq N hs huO]; simp [N.normal u huO]
  have r3 : metricTrace (induced g φ u) (fun X Y =>
      curv (christoffel g) (φ u) (fderiv ℝ φ u X) (tension g φ u) (fderiv ℝ φ u Y)) =
      -((n * c) • tension g φ u) := by
    have e1 : (fun X Y => curv (christoffel g) (φ u) (fderiv ℝ φ u X) (tension g φ u)
        (fderiv ℝ φ u Y)) = fun X Y =>
        (induced g φ u (((-c) • ContinuousLinearMap.id ℝ E) X)) Y •
          tension g φ u := by
      funext X Y
      rw [H.curvature _ (H.maps hu), hT u, map_smul, smul_apply, hnor, ← induced_apply]
      simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul]
      module
    have e2 : tr ((-c) • ContinuousLinearMap.id ℝ E) = -c * n := by
      have e3 : tr (ContinuousLinearMap.id ℝ E) = n := LinearMap.trace_id ℝ E
      rw [tr_smul, e3]
    rw [e1, metricTrace_smul_const, metricTrace_tr (H.nondeg u hu) (fun X Y => by simp), e2]
    module
  rw [bitension, r2, r3, hT u]
  constructor
  · intro h0
    refine smul_right_injective F hn1 ?_
    simp only
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    module
  · intro h0
    rw [h0]
    module

end Hypersurface
end Biharmonic
