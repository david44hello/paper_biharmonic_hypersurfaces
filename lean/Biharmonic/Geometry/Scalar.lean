-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Manifold

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # scalar curvature (last statement of Theorem 1.1)
-/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {c ε L : ℝ} {g : F → Bil F} {U : Set F} {φ ξ : E → F} {Ω O : Set E}

/-- `scal = n (n - 1) c + ε ((tr A)² - tr A²)`. -/
theorem Hypersurface.scalar_eq (H : Hypersurface c g U φ Ω) (N : UnitNormal ε g φ O ξ)
    (hs : O ⊆ Ω) {u : E} (hu : u ∈ O) : scalarCurv (induced g φ) u =
      finrank ℝ E * (finrank ℝ E - 1) * c +
        ε * (tr (shape g φ ξ u) ^ 2 - tr ((shape g φ ξ u).comp (shape g φ ξ u))) := by
  have S := H.gw N hs
  set h := induced g φ u with hh
  set A := shape g φ ξ u with hA
  set n : ℝ := (finrank ℝ E : ℝ)
  have tid : tr (ContinuousLinearMap.id ℝ E) = n := LinearMap.trace_id ℝ E
  set T : E →L[ℝ] E := (c * (n - 1)) • ContinuousLinearMap.id ℝ E + (ε * tr A) • A -
    ε • A.comp A with hT
  have hself : ∀ X Y, h (A X) Y = h X (A Y) := S.self u hu
  have hric : ricci (christoffel (induced g φ)) u = fun Y Z => h (T Y) Z := by
    funext Y Z
    have e1 : ∀ X, curv (christoffel (induced g φ)) u X Y Z =
        (c • (h Y Z • ContinuousLinearMap.id ℝ E - (h.flip Z).smulRight Y) +
          ε • (h (A Y) Z • A - ((h.flip Z).comp A).smulRight (A Y))) X := by
      intro X
      rw [(S.gauss_codazzi hu X Y Z).1]
      simp [hh, hA]
    simp only [ricci, e1]
    rw [← tr_eq_sum, tr_add, tr_smul, tr_smul, tr_sub, tr_sub, tr_smul, tr_smul, tr_smulRight,
      tr_smulRight, tid]
    simp only [hT, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, smul_eq_mul]
    ring
  have hTs : ∀ X Y, h (T X) Y = h X (T Y) := fun X Y => by
    simp only [hT, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, smul_eq_mul, hself]
  rw [scalarCurv, hric, metricTrace_tr (S.nondeg u hu) hTs, hT,
    tr_sub, tr_add, tr_smul, tr_smul, tr_smul, tid]
  ring

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- `H²` and `|A|²` constant imply constant scalar curvature in a Riemannian space form. -/
theorem ImmersedHypersurface.constant_scalar {gN : PseudoMetric F N} {φ : M → N}
    (H : ImmersedHypersurface (E := E) gN φ) (hN : gN.ConstantCurvature c) (hR : gN.Riemannian)
    (hn : finrank ℝ E ≠ 0) (hH : ConstantMeanCurvature (E := E) gN φ)
    (hA : ForNormals (E := E) gN φ fun _ g f ξ u =>
      tr ((shape g f ξ u).comp (shape g f ξ u)) = L) :
    ConstantScalarCurvature (E := E) gN φ := by
  obtain ⟨C, hC⟩ := hH
  refine ⟨finrank ℝ E * (finrank ℝ E - 1) * c + ((finrank ℝ E : ℝ) ^ 2 * C - L), ?_⟩
  intro e he e' he' u hu
  have Hl := H.toLocal hN he he'
  obtain ⟨ε, ξ, O, huO, hs, N⟩ := Hl.exists_normal hu
  have h1 := hC e he e' he' ε ξ O N hs u huO
  have h2 := hA e he e' he' ε ξ O N hs u huO
  have h3 := N.unit u huO
  have h4 := N.epsq
  have h5 : ξ u ≠ 0 := by
    intro h0
    rw [h0] at h3
    have : ε = 0 := by simpa using h3.symm
    rw [this] at h4; simp at h4
  have h6 := hR e' he' _ (Hl.maps hu) _ h5
  rw [h3] at h6
  have h7 : ε = 1 := by nlinarith
  simp only at h1 h2
  rw [Hl.scalar_eq N hs huO, h2, Hl.trace_shape N hs u hn, mul_pow, h1, h7]
  ring

end Biharmonic
