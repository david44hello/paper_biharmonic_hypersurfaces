-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Cylinders.Chart
public import Biharmonic.SphereWitness

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Cylinders: the manifold `S^k × ℝ^d` and its cylinder immersions

The domain is the product of the unit sphere of Mathlib and `ℝ^d` with the product atlas. For
linear isometries `A : ℝ^(k+1) → V` and `B : ℝ^d → V` with orthogonal ranges and `k,d > 0`, `ρ ≠ 0`, the map
`(x, y) ↦ ρ A x + B y` is of null 2-type with eigenvalue `k / ρ²`. The space `V` is any Euclidean
space here. The coordinate versions are in `Biharmonic/Cylinders.lean`. -/

namespace Biharmonic.Cylinders

/-- Model space of `S^k × ℝ^d`. -/
abbrev CylE (k d : ℕ) := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)

/-- The product manifold `S^k × ℝ^d`, where `S^k` is the unit sphere of `ℝ^(k+1)`. -/
abbrev CylM (k d : ℕ) := Sph k × EuclideanSpace ℝ (Fin d)

variable {k d : ℕ}

/-- The product atlas of Mathlib. -/
instance cylChartedSpace : ChartedSpace (CylE k d) (CylM k d) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin k)) (Sph k) (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))

instance cylIsManifold : IsManifold 𝓘(ℝ, CylE k d) ∞ (CylM k d) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓡 k) (I' := 𝓡 d) (Sph k) (EuclideanSpace ℝ (Fin d))

theorem finrank_cylE : finrank ℝ (CylE k d) = k + d := by simp

theorem cyl_connected (hk : k ≠ 0) : ConnectedSpace (CylM k d) :=
  haveI := sph_connected hk
  inferInstance

theorem cyl_nonempty : Nonempty (CylM k d) :=
  haveI := sph_nonempty k
  inferInstance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The component `x₀(x, y) = B y`. -/
def cylFlat (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] V) (p : CylM k d) : V := B p.2

/-- The component `x₁(x, y) = ρ A x`. -/
def cylRound (ρ : ℝ) (A : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] V) (p : CylM k d) : V :=
  ρ • A (p.1 : EuclideanSpace ℝ (Fin (k + 1)))

/-- The cylinder `(x, y) ↦ ρ A x + B y`. -/
def cylMap (ρ : ℝ) (A : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] V)
    (B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] V) (p : CylM k d) : V :=
  ρ • A (p.1 : EuclideanSpace ℝ (Fin (k + 1))) + B p.2

variable {ρ : ℝ} {A : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] V}
  {B : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] V}

theorem cylFlat_smooth :
    ContMDiff 𝓘(ℝ, CylE k d) 𝓘(ℝ, V) ∞ (cylFlat (k := k) B) := by
  rw [modelWithCornersSelf_prod]
  exact B.toContinuousLinearMap.contMDiff.comp
    (contMDiff_snd (I := 𝓡 k) (J := 𝓡 d) (M := Sph k) (N := EuclideanSpace ℝ (Fin d)))

theorem cylRound_smooth :
    ContMDiff 𝓘(ℝ, CylE k d) 𝓘(ℝ, V) ∞ (cylRound (d := d) ρ A) := by
  rw [modelWithCornersSelf_prod]
  exact (scaled ρ A).contMDiff.comp ((sph_smooth k).comp
    (contMDiff_fst (I := 𝓡 k) (J := 𝓡 d) (M := Sph k) (N := EuclideanSpace ℝ (Fin d))))

theorem cylMap_smooth : ContMDiff 𝓘(ℝ, CylE k d) 𝓘(ℝ, V) ∞ (cylMap ρ A B) :=
  cylRound_smooth.add cylFlat_smooth

/-- Derivative of the inclusion of the unit sphere. -/
def sphD (x : Sph k) : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) x

theorem sphD_injective (x : Sph k) : Function.Injective (sphD x) := by
  convert! injective_mvfderiv_subtypeVal_sphere x

theorem cylMap_hasMFDerivAt (p : CylM k d) :
    HasMFDerivAt 𝓘(ℝ, CylE k d) 𝓘(ℝ, V) (cylMap ρ A B) p
      ((scaled ρ A).comp ((sphD p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin d)))) +
        B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin d)))) := by
  rw [modelWithCornersSelf_prod]
  have h0 : HasMFDerivAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) p.1 (sphD p.1) :=
    ((sph_smooth k p.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (scaled ρ A).hasMFDerivAt.comp p (h0.comp p
    (hasMFDerivAt_fst (I := 𝓡 k) (I' := 𝓡 d) p))
  have h2 := B.toContinuousLinearMap.hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := 𝓡 k) (I' := 𝓡 d) p)
  exact h1.add h2

theorem cylMap_immersion (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    (p : CylM k d) :
    Function.Injective (mfderiv 𝓘(ℝ, CylE k d) 𝓘(ℝ, V) (cylMap ρ A B) p) := by
  rw [(cylMap_hasMFDerivAt p).mfderiv]
  refine (injective_iff_map_eq_zero ((scaled ρ A).comp ((sphD p.1).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)))) +
      B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin d))))).2 fun X hX => ?_
  obtain ⟨h1, h2⟩ := cyl_linear_zero hAB hρ (w := sphD p.1 X.1) (y := X.2) hX
  exact Prod.ext (sphD_injective p.1 (h1.trans (map_zero _).symm)) h2

/-- The cylinder is a closed embedding. It has codimension one when `dim V = k + d + 1`. -/
theorem cylMap_isClosedEmbedding (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0) :
    IsClosedEmbedding (cylMap (k := k) (d := d) ρ A B) := by
  have h2 : IsClosedEmbedding ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  exact (linear_isClosedEmbedding hAB hρ).comp (h2.prodMap IsClosedEmbedding.id)

/-- The image is the cylinder over the sphere of radius `ρ`. -/
theorem range_cylMap (hρ : 0 < ρ) : range (cylMap ρ A B) =
    {v | ∃ (w : EuclideanSpace ℝ (Fin (k + 1))) (y : EuclideanSpace ℝ (Fin d)),
      ‖w‖ = ρ ∧ v = A w + B y} := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨ρ • (p.1 : EuclideanSpace ℝ (Fin (k + 1))), p.2, ?_, ?_⟩
    · rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
    · rw [map_smul]; rfl
  · rintro ⟨w, y, hw, rfl⟩
    refine ⟨(⟨ρ⁻¹ • w, ?_⟩, y), ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, hw, norm_inv, Real.norm_eq_abs, abs_of_pos hρ,
        inv_mul_cancel₀ hρ.ne']
    · change ρ • A (ρ⁻¹ • w) + B y = A w + B y
      rw [map_smul, smul_inv_smul₀ hρ.ne']

/-- The inverse chart of the unit sphere at `x`, as a map into `ℝ^(k+1)`. -/
def sphPsi (x : Sph k) : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
  ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) ∘ (chartAt (EuclideanSpace ℝ (Fin k)) x).symm

theorem sphPsi_patch (x : Sph k) :
    SpherePatch (sphPsi x) (chartAt (EuclideanSpace ℝ (Fin k)) x).target :=
  sph_patch (chart_mem_atlas (EuclideanSpace ℝ (Fin k)) x)

theorem sphPsi_self (x : Sph k) : sphPsi x (chartAt (EuclideanSpace ℝ (Fin k)) x x) = x := by
  rw [sphPsi, Function.comp_apply,
    (chartAt (EuclideanSpace ℝ (Fin k)) x).left_inv (mem_chart_source _ x)]

/-- Coordinates of the point `p` in the preferred chart. -/
def cylPt (p : CylM k d) : CylE k d := (chartAt (EuclideanSpace ℝ (Fin k)) p.1 p.1, p.2)

theorem cylPt_mem (p : CylM k d) :
    cylPt p ∈ (chartAt (EuclideanSpace ℝ (Fin k)) p.1).target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨mem_chart_target (EuclideanSpace ℝ (Fin k)) p.1, mem_univ _⟩

theorem chartAt_self_coord (p : CylM k d) : chartAt (CylE k d) p p = cylPt p := rfl

theorem cylMap_chart (p : CylM k d) : cylMap ρ A B ∘ (chartAt (CylE k d) p).symm =
    chartMap ρ A B (sphPsi p.1) := rfl

theorem cylFlat_chart (p : CylM k d) :
    cylFlat B ∘ (chartAt (CylE k d) p).symm = flatPart B := rfl

theorem cylRound_chart (p : CylM k d) : cylRound ρ A ∘ (chartAt (CylE k d) p).symm =
    roundPart ρ A (sphPsi p.1) := rfl

section Laplace
variable (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)

theorem lap_cyl (W : CylM k d → V) (p : CylM k d) :
    (inducedMetric (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ)).lap W p =
      lapVec (induced (flat V) (cylMap ρ A B ∘ (chartAt (CylE k d) p).symm))
        (W ∘ (chartAt (CylE k d) p).symm) (chartAt (CylE k d) p p) := rfl

/-- `Δ x₀ = 0` for the Laplace operator of the induced metric. -/
theorem lap_cylFlat (p : CylM k d) :
    (inducedMetric (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ)).lap
      (cylFlat B) p = 0 := by
  rw [lap_cyl hAB hρ, cylMap_chart, cylFlat_chart, chartAt_self_coord]
  exact lap_flatPart (sphPsi_patch p.1) hAB hρ (cylPt_mem p)

/-- `Δ x₁ = (k / ρ²) x₁` for the Laplace operator of the induced metric. -/
theorem lap_cylRound (p : CylM k d) :
    (inducedMetric (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ)).lap
      (cylRound ρ A) p = (k / ρ ^ 2 : ℝ) • cylRound ρ A p := by
  rw [lap_cyl hAB hρ, cylMap_chart, cylRound_chart, chartAt_self_coord,
    lap_roundPart (sphPsi_patch p.1) hAB hρ (cylPt_mem p), finrank_euclideanSpace_fin, roundPart,
    cylPt, sphPsi_self, cylRound]

/-- **The cylinders are of null 2-type** with eigenvalue `k / ρ²`. -/
theorem cylMap_isNullTwoType (hk : k ≠ 0) (hd : d ≠ 0) :
    IsNullTwoType (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ) (k / ρ ^ 2) := by
  refine ⟨div_ne_zero (Nat.cast_ne_zero.2 hk) (pow_ne_zero 2 hρ), cylFlat B, cylRound ρ A,
    cylFlat_smooth, cylRound_smooth, ?_, ?_, fun p => add_comm _ _, lap_cylFlat hAB hρ,
    lap_cylRound hAB hρ⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x⟩ := sph_nonempty k
    have h1 : B 0 = B (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1) :=
      (ha (x, 0)).trans (ha (x, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1)).symm
    have h2 := congrArg norm (B.injective h1)
    simp at h2
  · rintro ⟨a, ha⟩
    obtain ⟨x⟩ := sph_nonempty k
    have h1 : ρ • A (x : EuclideanSpace ℝ (Fin (k + 1))) = ρ • A (-x : Sph k) :=
      (ha (x, 0)).trans (ha (-x, 0)).symm
    have h2 := A.injective (smul_right_injective V hρ h1)
    rw [coe_neg_sphere] at h2
    have h4 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h2
    have h3 := norm_eq_of_mem_sphere x
    rw [(smul_eq_zero.1 h4).resolve_left two_ne_zero, norm_zero] at h3
    exact zero_ne_one h3

include hAB hρ in
/-- The cylinder is an immersed hypersurface if `dim V = k + d + 1`. -/
theorem cylMap_hypersurface (hV : finrank ℝ V = k + d + 1) :
    ImmersedHypersurface (E := CylE k d) (flatMetric V) (cylMap ρ A B) :=
  ImmersedHypersurface.of_immersion flatMetric_riemannian (by rw [hV, finrank_cylE])
    cylMap_smooth (cylMap_immersion hAB hρ)

include hAB hρ in
/-- `Δ H⃗ = (k / ρ²) H⃗` on the cylinder. -/
theorem cylMap_meanEquation (hkd : k + d ≠ 0) :
    MeanEquation (E := CylE k d) (flatMetric V) (cylMap ρ A B) (k / ρ ^ 2) :=
  meanEquation_of_split (by rw [finrank_cylE]; exact hkd) cylMap_smooth
    (cylMap_immersion hAB hρ) cylFlat_smooth (fun _ => add_comm _ _) (lap_cylFlat hAB hρ)
    (lap_cylRound hAB hρ)

include hAB hρ in
/-- For `k,d > 0` and nonzero scale the cylinder is nonminimal. -/
theorem cylMap_not_minimal (hk : k ≠ 0) (hd : d ≠ 0) :
    ¬ IsMinimal (E := CylE k d) (flatMetric V) (cylMap ρ A B) :=
  (cylMap_isNullTwoType hAB hρ hk hd).not_minimal

include hAB hρ in
/-- The mean curvature vector of the cylinder is `H⃗ = -(k / (n ρ²)) x₁` with `n = k + d`. -/
theorem cylMap_meanVec (hkd : k + d ≠ 0) (p : CylM k d) :
    meanVec (flat V) (cylMap ρ A B ∘ (chartAt (CylE k d) p).symm) (chartAt (CylE k d) p p) =
      (-(k / ((k + d) * ρ ^ 2)) : ℝ) • cylRound ρ A p := by
  have hn : ((k : ℝ) + d) ≠ 0 := by exact_mod_cast hkd
  have hu := mem_chart_target (CylE k d) p
  have e1 := lap_position (cylMap_smooth (ρ := ρ) (A := A) (B := B)) (cylMap_immersion hAB hρ)
    (chart_mem_atlas (CylE k d) p) hu
  have e2 : (inducedMetric (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ)).lap
      (cylMap ρ A B) p = (k / ρ ^ 2 : ℝ) • cylRound ρ A p := by
    have e3 := (inducedMetric (cylMap ρ A B) cylMap_smooth (cylMap_immersion hAB hρ)).lap_add
      (cylRound_smooth (d := d) (ρ := ρ) (A := A)) (cylFlat_smooth (k := k) (B := B)) p
    rw [lap_cylFlat hAB hρ, lap_cylRound hAB hρ, add_zero] at e3
    exact e3
  rw [(chartAt (CylE k d) p).left_inv (mem_chart_source (CylE k d) p), e2, finrank_cylE,
    ← neg_smul, Nat.cast_add] at e1
  have e4 := congrArg (fun v => (-((k : ℝ) + d))⁻¹ • v) e1
  simp only [inv_smul_smul₀ (neg_ne_zero.2 hn), smul_smul] at e4
  rw [← e4]
  congr 1
  field_simp

include hAB hρ in
/-- `⟨H⃗, H⃗⟩ = (k / (n ρ))²` with `n = k + d`. -/
theorem cylMap_sqMean (hkd : k + d ≠ 0) (p : CylM k d) :
    sqMeanM (E := CylE k d) (flatMetric V) (cylMap ρ A B) p = (k / ((k + d) * ρ)) ^ 2 := by
  have hn : ((k : ℝ) + d) ≠ 0 := by exact_mod_cast hkd
  have h1 : sqMeanM (E := CylE k d) (flatMetric V) (cylMap ρ A B) p =
      inner ℝ (meanVec (flat V) (cylMap ρ A B ∘ (chartAt (CylE k d) p).symm)
        (chartAt (CylE k d) p p)) (meanVec (flat V) (cylMap ρ A B ∘ (chartAt (CylE k d) p).symm)
        (chartAt (CylE k d) p p)) := rfl
  have h2 : ‖cylRound (d := d) ρ A p‖ ^ 2 = ρ ^ 2 := by
    rw [cylRound, norm_smul, A.norm_map, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs,
      sq_abs]
  rw [h1, cylMap_meanVec hAB hρ hkd, real_inner_self_eq_norm_sq, norm_smul, mul_pow, h2,
    Real.norm_eq_abs, sq_abs]
  field_simp

end Laplace
end Biharmonic.Cylinders
