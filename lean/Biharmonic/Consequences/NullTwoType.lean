-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Consequences.Nonpositive
public import Biharmonic.Consequences.Laplacian

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Consequences: null 2-type hypersurfaces of Euclidean space

If the position vector is `x = x₀ + x₁` with `Δ x₀ = 0` and `Δ x₁ = Λ x₁`, then
`-n H⃗ = Δ x = Λ x₁`, so `Δ H⃗ = Λ H⃗`, and Theorem 1.2 applies. -/

namespace Biharmonic

section Local
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {φ x₀ x₁ : E → V} {Ω : Set E} {L : ℝ}

/-- One chart: `Δ x₀ = 0` and `Δ x₁ = L x₁` for `φ = x₀ + x₁` imply `Δ H⃗ = L H⃗`. -/
theorem meanEq_of_split (H : IsoImm (flat V) univ φ Ω) (hn : finrank ℝ E ≠ 0)
    (s₀ : ContDiffOn ℝ ∞ x₀ Ω) (s₁ : ContDiffOn ℝ ∞ x₁ Ω) (hx : ∀ u ∈ Ω, φ u = x₀ u + x₁ u)
    (h₀ : ∀ u ∈ Ω, lapVec (induced (flat V) φ) x₀ u = 0)
    (h₁ : ∀ u ∈ Ω, lapVec (induced (flat V) φ) x₁ u = L • x₁ u) : MeanEq (flat V) φ L Ω := by
  have hn1 : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- `H⃗ = -(L / n) x₁`
  have hH : ∀ u ∈ Ω, meanVec (flat V) φ u = (-(L / finrank ℝ E)) • x₁ u := by
    intro u hu
    have e0 : φ =ᶠ[𝓝 u] fun v => x₀ v + x₁ v := by
      filter_upwards [H.openΩ.mem_nhds hu] with v hv using hx v hv
    have e1 : (finrank ℝ E : ℝ) • meanVec (flat V) φ u = -(L • x₁ u) := by
      rw [← neg_eq_iff_eq_neg, ← beltrami H hu, lapVec_congr e0, lapVec_add H.openΩ s₀ s₁ hu,
        h₀ u hu, h₁ u hu, zero_add]
    rw [← inv_smul_smul₀ hn1 (meanVec (flat V) φ u), e1, ← smul_neg, smul_smul, smul_neg,
      ← neg_smul]
    congr 2
    rw [div_eq_inv_mul]
  intro u hu
  have e0 : meanVec (flat V) φ =ᶠ[𝓝 u] fun v => (-(L / finrank ℝ E)) • x₁ v := by
    filter_upwards [H.openΩ.mem_nhds hu] with v hv using hH v hv
  have sH : ContDiffOn ℝ ∞ (meanVec (flat V) φ) Ω :=
    (contDiffOn_const.smul s₁).congr hH
  rw [roughLap_flat H.openΩ sH hu, lapVec_congr e0, lapVec_smul _ H.openΩ s₁ hu, h₁ u hu,
    hH u hu, smul_comm]

end Local

section Manifold
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {φ x₀ x₁ : M → V} {L : ℝ}

theorem flatMetric_riemannian : (flatMetric V).Riemannian := fun _ _ _ _ _ hX =>
  real_inner_self_pos.2 hX

theorem flatMetric_curvature : (flatMetric V).ConstantCurvature 0 := fun _ _ =>
  ⟨⟨contDiffOn_const, fun v _ => flat_metricOn.symm v trivial,
    fun v _ => flat_metricOn.nondeg v trivial⟩, fun v _ => flat_curv.curvature v trivial⟩

/-- Beltrami's formula on the manifold: `Δ φ = -n H⃗` in each chart, where `Δ` is the Laplace
operator of the induced metric on `M`. -/
theorem lap_position (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p))
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {u : E} (hu : u ∈ e.target) :
    (inducedMetric φ hφ hinj).lap φ (e.symm u) =
      -((finrank ℝ E : ℝ) • meanVec (flat V) (φ ∘ e.symm) u) := by
  rw [← (inducedMetric φ hφ hinj).lap_chart hφ he hu]
  exact beltrami (isoImm_flat hφ hinj he) hu

/-- `x = x₀ + x₁`, `Δ x₀ = 0`, `Δ x₁ = L x₁` imply `Δ H⃗ = L H⃗`. Here `Δ` is the Laplace operator
of the induced metric. The codimension is arbitrary. -/
theorem meanEquation_of_split (hn : finrank ℝ E ≠ 0) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p))
    (s₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ x₀) (hx : ∀ p, φ p = x₀ p + x₁ p)
    (h₀ : ∀ p, (inducedMetric φ hφ hinj).lap x₀ p = 0)
    (h₁ : ∀ p, (inducedMetric φ hφ hinj).lap x₁ p = L • x₁ p) :
    MeanEquation (E := E) (flatMetric V) φ L := by
  have s₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ x₁ := by
    have : x₁ = fun p => φ p - x₀ p := funext fun p => by rw [hx p]; abel
    rw [this]
    exact hφ.sub s₀
  intro e he e' he' u hu
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  refine meanEq_of_split (isoImm_flat hφ hinj he) hn (smooth_chart s₀ he) (smooth_chart s₁ he)
    (fun v _ => hx _) (fun v hv => ?_) (fun v hv => ?_) u hu.1
  · exact ((inducedMetric φ hφ hinj).lap_chart s₀ he hv).trans (h₀ _)
  · exact ((inducedMetric φ hφ hinj).lap_chart s₁ he hv).trans (h₁ _)

/-- **Null 2-type, general form.** Let `φ : M → V` be a connected immersed hypersurface of a
Euclidean space with position vector `φ = x₀ + x₁`, `Δ x₀ = 0` and `Δ x₁ = L x₁`. Then `H²` is
constant, and `M` is minimal or `|A|² = L`. It is not assumed that `L ≠ 0` or that `x₀`, `x₁` are
not constant. -/
theorem constant_of_split [PreconnectedSpace M] (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E)
    (hdim : finrank ℝ V = finrank ℝ E + 1) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p))
    (s₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ x₀) (hx : ∀ p, φ p = x₀ p + x₁ p)
    (h₀ : ∀ p, (inducedMetric φ hφ hinj).lap x₀ p = 0)
    (h₁ : ∀ p, (inducedMetric φ hφ hinj).lap x₁ p = L • x₁ p) :
    ConstantMeanCurvature (E := E) (flatMetric V) φ ∧
      (IsMinimal (E := E) (flatMetric V) φ ∨
        ForNormals (E := E) (flatMetric V) φ fun _ g f ξ u =>
          tr ((shape g f ξ u).comp (shape g f ξ u)) = L) :=
  (ImmersedHypersurface.of_immersion flatMetric_riemannian hdim hφ hinj).theorem_1_2 hNo hn
    flatMetric_curvature flatMetric_riemannian
    (meanEquation_of_split (by omega) hφ hinj s₀ hx h₀ h₁)

/-- An immersion `φ` into a Euclidean space is of null 2-type with eigenvalue `L ≠ 0`, if
`φ = x₀ + x₁` with nonconstant smooth `x₀`, `x₁`, `Δ x₀ = 0` and `Δ x₁ = L x₁`, where `Δ` is the
Laplace operator of the induced metric. This is the definition of the introduction. -/
def IsNullTwoType (φ : M → V) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p)) (L : ℝ) : Prop :=
  L ≠ 0 ∧ ∃ x₀ x₁ : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ x₀ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ x₁ ∧
    (¬ ∃ a, ∀ p, x₀ p = a) ∧ (¬ ∃ a, ∀ p, x₁ p = a) ∧ (∀ p, φ p = x₀ p + x₁ p) ∧
    (∀ p, (inducedMetric φ hφ hinj).lap x₀ p = 0) ∧
    ∀ p, (inducedMetric φ hφ hinj).lap x₁ p = L • x₁ p

/-- A null 2-type immersion is not minimal, because `-n H⃗ = L x₁` is not zero. -/
theorem IsNullTwoType.not_minimal {hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ}
    {hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p)}
    (h : IsNullTwoType φ hφ hinj L) : ¬ IsMinimal (E := E) (flatMetric V) φ := by
  obtain ⟨hL, x₀, x₁, s₀, s₁, -, hne, hx, h₀, h₁⟩ := h
  intro hmin
  refine hne ⟨0, fun p => (smul_eq_zero.1 ?_).resolve_left hL⟩
  have he : chartAt E p ∈ atlas E M := chart_mem_atlas E p
  have hu := mem_chart_target E p
  have e1 := lap_position hφ hinj he hu
  have e2 : meanVec (flat V) (φ ∘ (chartAt E p).symm) (chartAt E p p) = 0 :=
    hmin _ he _ (chart_mem_atlas V (φ p)) _ ⟨hu, by simp⟩
  have e3 : φ = fun q => x₀ q + x₁ q := funext hx
  have e4 := (inducedMetric φ hφ hinj).lap_add s₀ s₁ p
  rw [← e3, h₀, h₁, zero_add] at e4
  rw [e2, smul_zero, neg_zero, (chartAt E p).left_inv (mem_chart_source E p), e4] at e1
  exact e1

/-- **Null 2-type hypersurfaces.** A connected null 2-type hypersurface of dimension `n ≥ 2` of
Euclidean space has constant mean curvature. The eigenvalue is positive and `|A|² = L`. -/
theorem IsNullTwoType.constant_mean_curvature [PreconnectedSpace M] (hNo : NoMatrixPath)
    (hn : 2 ≤ finrank ℝ E) (hdim : finrank ℝ V = finrank ℝ E + 1)
    {hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ}
    {hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p)}
    (h : IsNullTwoType φ hφ hinj L) :
    ConstantMeanCurvature (E := E) (flatMetric V) φ ∧ 0 < L ∧
      ForNormals (E := E) (flatMetric V) φ fun _ g f ξ u =>
        tr ((shape g f ξ u).comp (shape g f ξ u)) = L := by
  have hm := h.not_minimal
  obtain ⟨-, x₀, x₁, s₀, -, -, -, hx, h₀, h₁⟩ := h
  obtain ⟨c1, c2⟩ := constant_of_split hNo hn hdim hφ hinj s₀ hx h₀ h₁
  refine ⟨c1, ?_, c2.resolve_left hm⟩
  by_contra hL
  exact hm ((ImmersedHypersurface.of_immersion flatMetric_riemannian hdim hφ hinj).minimal_of_nonpos
    hNo hn flatMetric_curvature flatMetric_riemannian
    (meanEquation_of_split (by omega) hφ hinj s₀ hx h₀ h₁) (not_lt.1 hL))

end Manifold
end Biharmonic
