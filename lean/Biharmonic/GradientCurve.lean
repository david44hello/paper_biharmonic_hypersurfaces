-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Biconservative
@[expose] public section
noncomputable section
open Set Filter Metric Module Manifold
open scoped Topology ContDiff

namespace Biharmonic
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c : ℝ}

/-- The tangential equation of Lemma 2.1. -/
def Biconservative (gN : PseudoMetric F N) (φ : M → N) : Prop :=
  ForNormals (E := E) gN φ fun ε g f ξ u =>
    (2 : ℝ) • shape g f ξ u (grad (induced g f) (meanCurv ε g f ξ) u) =
      -(finrank ℝ E * ε * meanCurv ε g f ξ u) • grad (induced g f) (meanCurv ε g f ξ) u

/-- A local unit-speed gradient curve, parametrized in one of the immersion charts.
Its distinguished curvature is `κ = -n H / 2`. -/
def SingularGradientCurve (c : ℝ) (O : Set E) (h : E → Bil E) (κ : E → ℝ) (G : E → E) : Prop :=
  ∃ (γ : ℝ → E) (X : ℝ → E) (r : ℝ → ℝ),
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ O ∧ HasDerivAt γ (X t) t ∧
      h (γ t) (X t) (X t) = 1 ∧ r t ≠ 0 ∧ G (γ t) = r t • X t) ∧
    deriv (fun t => (κ (γ t) : ℂ)) 0 ≠ 0 ∧
    FiniteSingularity (finrank ℝ E - 1) c (fun t => (κ (γ t) : ℂ))

theorem Intrinsic.singular_curve {O : Set E} {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {A : E → E →L[ℝ] E} {κ : E → ℝ} {G : E → E} (I : Intrinsic c 1 none O h Γ A κ G)
    (hp : ∀ u ∈ O, ∀ X, X ≠ 0 → 0 < h u X X)
    (hn : 2 ≤ finrank ℝ E) {u : E} (hu : u ∈ O) (hne : G u ≠ 0) :
    SingularGradientCurve c O h κ G := by
  obtain ⟨ε₀, V, e, r, huv, hv, D⟩ := I.exists_frame hu (hp _ hu _ hne).ne'
  have he : ε₀ = 1 := by
    have h0 := hp _ hu _ (D.ene huv)
    rw [D.unit u huv] at h0
    nlinarith [D.eps0]
  subst ε₀
  obtain ⟨v, hv₁, hs⟩ := D.exists_simple ⟨u, huv⟩
  let W := V ∩ (fun x => cf 1 (A x - κ x • 1)) ⁻¹' {0}ᶜ
  have hc : ContinuousOn (fun x => cf 1 (A x - κ x • (1 : E →L[ℝ] E))) V :=
    (cf_contDiff (E := E) 1).continuous.comp_continuousOn
      (D.sA.continuousOn.sub (D.sκ.continuousOn.smul continuousOn_const))
  have hw : IsOpen W := hc.isOpen_inter_preimage D.isOpen isOpen_compl_singleton
  have D' := D.mono hw inter_subset_left
  obtain ⟨γ, B, S, -, hγ, hd, hsym, ht, -⟩ := D'.matrixCurve
    (fun x hx => D.geodesic hx.1 hx.2) (u₁ := v) ⟨hv₁, hs⟩
    (m := finrank ℝ E - 1) (by omega)
  refine ⟨γ, e ∘ γ, r ∘ γ, ?_, hd, ?_⟩
  · filter_upwards [hγ] with t h
    exact ⟨hv h.1.1, h.2, D'.unit _ h.1, D'.rne _ h.1, D'.Ge _ h.1⟩
  · simp only [Complex.ofReal_one] at ht
    exact ht.finite_singularity (hsym (fun x hx => hp x (hv hx.1))) hd

/-- A connected Riemannian hypersurface with nonconstant H² has a local normal
and a point at which the derivative of the local mean curvature is nonzero. -/
theorem ImmersedHypersurface.some_gradient [PreconnectedSpace M]
    (H : ImmersedHypersurface (E := E) gN φ) (hN : gN.ConstantCurvature c)
    (hnc : ¬ ConstantMeanCurvature (E := E) gN φ) :
    ∃ e ∈ atlas E M, ∃ e' ∈ atlas F N, ∃ ε ξ O,
      UnitNormal ε (gN.coord e') (loc φ e e') O ξ ∧ O ⊆ dom φ e e' ∧
      ∃ u ∈ O, grad (induced (gN.coord e') (loc φ e e'))
        (meanCurv ε (gN.coord e') (loc φ e e') ξ) u ≠ 0 := by
  by_contra! hzero
  have hs : ∀ p q, sqMeanM (E := E) gN φ p = sqMeanM (E := E) gN φ q := by
    apply H.sqMean_const_of_derivative
    intro e he e' he' u hu
    have J := H.toLocal hN he he'
    obtain ⟨ε, ξ, O, huO, hsub, hν⟩ := J.exists_normal hu
    have h1 := J.fderiv_meanCurv_zero hν hsub (hzero e he e' he' ε ξ O hν hsub u huO) huO
    have h2 := (smooth_diff hν.isOpen (J.smooth_meanCurv hν hsub) huO).hasFDerivAt
    rw [h1] at h2
    have h3 := (h2.pow 2).const_mul ε
    have h4 : sqMean (gN.coord e') (loc φ e e') =ᶠ[𝓝 u]
        fun v => ε * meanCurv ε (gN.coord e') (loc φ e e') ξ v ^ 2 := by
      filter_upwards [hν.isOpen.mem_nhds huO] with v hv using J.sqMean_eq hν hsub hv
    exact HasFDerivAt.congr_of_eventuallyEq (by simpa using h3) h4
  apply hnc
  cases isEmpty_or_nonempty M with
  | inl hM => exact ⟨0, fun e _ _ _ _ _ _ _ _ u _ => (hM.false (e.symm u)).elim⟩
  | inr hM =>
    obtain ⟨p⟩ := hM
    refine ⟨|sqMeanM (E := E) gN φ p|, fun e he e' he' ε ξ O hν hsub u hu => ?_⟩
    have h1 := (H.toLocal hN he he').sqMean_eq hν hsub hu
    rw [H.sqMean_chart he he' (hsub hu), hs _ p] at h1
    rw [h1, abs_mul, abs_of_nonneg (sq_nonneg (meanCurv ε _ _ ξ u))]
    have : |ε| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hν.epsq, one_pow]
    rw [this, one_mul]

/-- Remark 5.2. A connected biconservative hypersurface with nonconstant mean
curvature in a Riemannian space form has a gradient curve with a first-order
solution, real in real time, and a singularity at a finite complex time. -/
theorem biconservative_singularity [PreconnectedSpace M]
    (H : ImmersedHypersurface (E := E) gN φ) (hn : 2 ≤ finrank ℝ E)
    (hN : gN.ConstantCurvature c) (hR : gN.Riemannian)
    (hb : Biconservative (E := E) gN φ) (hnc : ¬ ConstantMeanCurvature (E := E) gN φ) :
    ∃ e ∈ atlas E M, ∃ e' ∈ atlas F N, ∃ ξ O,
      let g := gN.coord e'
      let f := loc φ e e'
      UnitNormal 1 g f O ξ ∧ O ⊆ dom φ e e' ∧
      SingularGradientCurve c O (induced g f)
        (fun v => -(finrank ℝ E * (1 : ℝ) / 2) * meanCurv 1 g f ξ v)
        (fun v => -(finrank ℝ E * (1 : ℝ) / 2) • grad (induced g f) (meanCurv 1 g f ξ) v) := by
  obtain ⟨e, he, e', he', ε, ξ, O, hν, hs, u, hu, hne⟩ := H.some_gradient hN hnc
  have J := H.toLocal hN he he'
  have hε : ε = 1 := by
    have hξ : ξ u ≠ 0 := by
      intro hz
      have h0 := hν.unit u hu
      simp [hz] at h0
      have := hν.epsq
      nlinarith
    have h0 := hR e' he' _ (J.maps (hs hu)) _ hξ
    rw [hν.unit u hu] at h0
    nlinarith [hν.epsq]
  subst ε
  have I := J.intrinsic_of_split hν hs (Λ := none) (by omega)
    (hb e he e' he' 1 ξ O hν hs) (fun _ h => by cases h)
  refine ⟨e, he, e', he', ξ, O, hν, hs, I.singular_curve ?_ hn hu ?_⟩
  · intro v hv X hX
    rw [induced_apply]
    apply hR e' he' _ (J.maps (hs hv))
    intro hz
    apply hX
    apply J.nondeg v (hs hv)
    intro Y
    simp [induced_apply, hz]
  · have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (show finrank ℝ E ≠ 0 by omega)
    exact smul_ne_zero (by simp [hn0]) hne

end Biharmonic
