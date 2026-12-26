-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Consequences.NullTwoType
public import Biharmonic.SphereWitness.Umbilic

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Cylinders: a circular cylinder in one product chart

`ψ` parametrizes an open set of the unit sphere of `W`, `A : W → V` and `B : E₂ → V` are linear
isometries with orthogonal ranges. The cylinder is `(u, y) ↦ ρ A ψ(u) + B y`. With
`x₀ = B y` and `x₁ = ρ A ψ(u)` we prove `Δ x₀ = 0` and `Δ x₁ = (k / ρ²) x₁`, where `k` is the
dimension of the sphere and `Δ` is the Laplace operator of the induced metric. -/

namespace Biharmonic.Cylinders
variable {E₁ E₂ W V : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The linear map `ρ A`. -/
def scaled (ρ : ℝ) (A : W →ₗᵢ[ℝ] V) : W →L[ℝ] V := ρ • A.toContinuousLinearMap

theorem scaled_apply (ρ : ℝ) (A : W →ₗᵢ[ℝ] V) (w : W) : scaled ρ A w = ρ • A w := rfl

/-- The component `x₀(u, y) = B y`. -/
def flatPart (B : E₂ →ₗᵢ[ℝ] V) (p : E₁ × E₂) : V := B p.2

/-- The component `x₁(u, y) = ρ A ψ(u)`. -/
def roundPart (ρ : ℝ) (A : W →ₗᵢ[ℝ] V) (ψ : E₁ → W) (p : E₁ × E₂) : V := ρ • A (ψ p.1)

/-- The cylinder over the patch `ψ` of the unit sphere. -/
def chartMap (ρ : ℝ) (A : W →ₗᵢ[ℝ] V) (B : E₂ →ₗᵢ[ℝ] V) (ψ : E₁ → W) (p : E₁ × E₂) : V :=
  ρ • A (ψ p.1) + B p.2

variable {ρ : ℝ} {A : W →ₗᵢ[ℝ] V} {B : E₂ →ₗᵢ[ℝ] V} {ψ : E₁ → W} {O : Set E₁} {p : E₁ × E₂}

theorem inner_scaled (w w' : W) :
    inner ℝ (scaled ρ A w) (scaled ρ A w') = ρ ^ 2 * inner ℝ w w' := by
  rw [scaled_apply, scaled_apply, inner_smul_left, inner_smul_right, A.inner_map_map]
  simp only [conj_trivial]
  ring

theorem norm_sq_cyl (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (w : W) (y : E₂) :
    ‖ρ • A w + B y‖ ^ 2 = ρ ^ 2 * ‖w‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, hAB, norm_smul, A.norm_map, B.norm_map, mul_pow,
    Real.norm_eq_abs, sq_abs]
  simp

/-- The linear map `(w, y) ↦ ρ A w + B y` is injective. -/
theorem cyl_linear_zero (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    {w : W} {y : E₂} (h : ρ • A w + B y = 0) : w = 0 ∧ y = 0 := by
  have h1 := norm_sq_cyl (ρ := ρ) hAB w y
  rw [h, norm_zero] at h1
  have h2 : 0 ≤ ρ ^ 2 * ‖w‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have h4 : ρ ^ 2 * ‖w‖ ^ 2 = 0 := by linarith
  have h5 : ‖y‖ ^ 2 = 0 := by linarith
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 hρ))),
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)⟩

theorem linear_isClosedEmbedding (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0) :
    IsClosedEmbedding fun q : W × E₂ => ρ • A q.1 + B q.2 := by
  let C : W × E₂ →ₗ[ℝ] V := ((scaled ρ A).coprod B.toContinuousLinearMap).toLinearMap
  have hC : Function.Injective C := (injective_iff_map_eq_zero C).2 fun X hX => by
    obtain ⟨h1, h2⟩ := cyl_linear_zero hAB hρ (w := X.1) (y := X.2) hX
    exact Prod.ext h1 h2
  exact LinearMap.isClosedEmbedding_of_injective (f := C) (LinearMap.ker_eq_bot.2 hC)

theorem hasFDerivAt_flatPart (p : E₁ × E₂) : HasFDerivAt (flatPart (E₁ := E₁) B)
    (B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p :=
  (B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂)).hasFDerivAt

theorem smooth_flatPart : ContDiff ℝ ∞ (flatPart (E₁ := E₁) B) :=
  (B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂)).contDiff

section Patch
variable (P : SpherePatch ψ O)
include P

theorem isOpen_dom : IsOpen (O ×ˢ (univ : Set E₂)) := P.openΩ.prod isOpen_univ

theorem hasFDerivAt_roundPart (hp : p ∈ O ×ˢ (univ : Set E₂)) :
    HasFDerivAt (roundPart (E₂ := E₂) ρ A ψ)
      ((scaled ρ A).comp ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂))) p :=
  (scaled ρ A).hasFDerivAt.comp p
    ((smooth_diff P.openΩ P.smooth hp.1).hasFDerivAt.comp p hasFDerivAt_fst)

theorem smooth_roundPart :
    ContDiffOn ℝ ∞ (roundPart (E₂ := E₂) ρ A ψ) (O ×ˢ (univ : Set E₂)) :=
  (scaled ρ A).contDiff.comp_contDiffOn
    (P.smooth.comp contDiff_fst.contDiffOn fun _ hq => hq.1)

theorem hasFDerivAt_chartMap (hp : p ∈ O ×ˢ (univ : Set E₂)) :
    HasFDerivAt (chartMap ρ A B ψ)
      ((scaled ρ A).comp ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
        B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p :=
  (hasFDerivAt_roundPart P hp).add (hasFDerivAt_flatPart p)

theorem smooth_chartMap : ContDiffOn ℝ ∞ (chartMap ρ A B ψ) (O ×ˢ (univ : Set E₂)) :=
  (smooth_roundPart P).add smooth_flatPart.contDiffOn

theorem fderiv_chartMap (hp : p ∈ O ×ˢ (univ : Set E₂)) (X : E₁ × E₂) :
    fderiv ℝ (chartMap ρ A B ψ) p X = scaled ρ A (fderiv ℝ ψ p.1 X.1) + B X.2 := by
  rw [(hasFDerivAt_chartMap P hp).fderiv]; rfl

/-- The derivative of `q ↦ ρ A dψ(q)(Y)`. -/
theorem hasFDerivAt_second (hp : p ∈ O ×ˢ (univ : Set E₂)) (Y : E₁) :
    HasFDerivAt (fun q : E₁ × E₂ => scaled ρ A (fderiv ℝ ψ q.1 Y))
      ((scaled ρ A).comp (((fderiv ℝ (fderiv ℝ ψ) p.1).flip Y).comp
        (ContinuousLinearMap.fst ℝ E₁ E₂))) p := by
  have h1 : HasFDerivAt (fun u => fderiv ℝ ψ u Y) ((fderiv ℝ (fderiv ℝ ψ) p.1).flip Y) p.1 := by
    refine ((smooth_diff P.openΩ P.toIsoImm.sθ hp.1).hasFDerivAt.clm_apply
      (hasFDerivAt_const Y p.1)).congr_fderiv ?_
    ext X; simp
  exact (scaled ρ A).hasFDerivAt.comp p (h1.comp p hasFDerivAt_fst)

theorem second_roundPart (hp : p ∈ O ×ˢ (univ : Set E₂)) (X Y : E₁ × E₂) :
    fderiv ℝ (fderiv ℝ (roundPart (E₂ := E₂) ρ A ψ)) p X Y =
      scaled ρ A (fderiv ℝ (fderiv ℝ ψ) p.1 X.1 Y.1) := by
  have h1 := (smooth_diff (isOpen_dom (E₂ := E₂) P) (smooth_fderiv (isOpen_dom P)
    (smooth_roundPart (ρ := ρ) (A := A) P)) hp).hasFDerivAt.clm_apply (hasFDerivAt_const Y p)
  have e0 : (fun q => fderiv ℝ (roundPart (E₂ := E₂) ρ A ψ) q Y) =ᶠ[𝓝 p]
      fun q => scaled ρ A (fderiv ℝ ψ q.1 Y.1) := by
    filter_upwards [(isOpen_dom P).mem_nhds hp] with q hq
    rw [(hasFDerivAt_roundPart P hq).fderiv]; rfl
  have h2 := congrArg (fun S : E₁ × E₂ →L[ℝ] V => S X)
    (h1.unique ((hasFDerivAt_second P hp Y.1).congr_of_eventuallyEq e0))
  simpa using h2

theorem second_chartMap (hp : p ∈ O ×ˢ (univ : Set E₂)) (X Y : E₁ × E₂) :
    fderiv ℝ (fun q => fderiv ℝ (chartMap ρ A B ψ) q Y) p X =
      scaled ρ A (fderiv ℝ (fderiv ℝ ψ) p.1 X.1 Y.1) := by
  have e0 : (fun q => fderiv ℝ (chartMap ρ A B ψ) q Y) =ᶠ[𝓝 p]
      fun q => scaled ρ A (fderiv ℝ ψ q.1 Y.1) + B Y.2 := by
    filter_upwards [(isOpen_dom P).mem_nhds hp] with q hq using fderiv_chartMap P hq Y
  rw [e0.fderiv_eq, ((hasFDerivAt_second P hp Y.1).add_const (B Y.2)).fderiv]; rfl

/-- `⟨ρ A w, ρ A dψ(Z₁) + B Z₂⟩ = ρ² ⟨w, dψ(Z₁)⟩`. -/
theorem inner_scaled_tangent (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ))
    (hp : p ∈ O ×ˢ (univ : Set E₂)) (w : W) (Z : E₁ × E₂) :
    inner ℝ (scaled ρ A w) (fderiv ℝ (chartMap ρ A B ψ) p Z) =
      ρ ^ 2 * inner ℝ w (fderiv ℝ ψ p.1 Z.1) := by
  rw [fderiv_chartMap P hp, inner_add_right, inner_scaled, scaled_apply, inner_smul_left, hAB,
    mul_zero, add_zero]

/-- The induced metric is `ρ²` times the round metric plus the flat metric. -/
theorem induced_chartMap (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ))
    (hp : p ∈ O ×ˢ (univ : Set E₂)) (X Y : E₁ × E₂) :
    induced (flat V) (chartMap ρ A B ψ) p X Y =
      ρ ^ 2 * induced (flat W) ψ p.1 X.1 Y.1 + inner ℝ X.2 Y.2 := by
  have h1 : inner ℝ (B X.2) (fderiv ℝ (chartMap ρ A B ψ) p Y) = inner ℝ X.2 Y.2 := by
    rw [fderiv_chartMap P hp, inner_add_right, B.inner_map_map, scaled_apply, inner_smul_right,
      real_inner_comm, hAB, mul_zero, zero_add]
  rw [induced_apply, flat_apply, fderiv_chartMap P hp X, inner_add_left, h1,
    inner_scaled_tangent P hAB hp, induced_apply, flat_apply]

theorem isoImm_chartMap (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0) :
    IsoImm (flat V) univ (chartMap ρ A B ψ) (O ×ˢ (univ : Set E₂)) where
  openU := isOpen_univ
  openΩ := isOpen_dom P
  metric := flat_metricOn
  maps := mapsTo_univ _ _
  smooth := smooth_chartMap P
  nondeg p hp X hX := by
    have h1 := hX X
    rw [induced_chartMap P hAB hp, induced_apply, flat_apply] at h1
    have h2 : 0 ≤ ρ ^ 2 * inner ℝ (fderiv ℝ ψ p.1 X.1) (fderiv ℝ ψ p.1 X.1) :=
      mul_nonneg (sq_nonneg ρ) real_inner_self_nonneg
    have h3 : (0 : ℝ) ≤ inner ℝ X.2 X.2 := real_inner_self_nonneg
    have h4 : fderiv ℝ ψ p.1 X.1 = 0 := by
      have : ρ ^ 2 * inner ℝ (fderiv ℝ ψ p.1 X.1) (fderiv ℝ ψ p.1 X.1) = 0 := by linarith
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hρ))
    have h5 : inner ℝ X.2 X.2 = (0 : ℝ) := by linarith
    refine Prod.ext (P.nondeg p.1 hp.1 X.1 fun Y => ?_) (inner_self_eq_zero.1 h5)
    rw [induced_apply, h4]; simp

/-- The connection of the product: `Γ(X, Y) = (Γ₁(X₁, Y₁), 0)`. -/
theorem christoffel_chartMap (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    (hp : p ∈ O ×ˢ (univ : Set E₂)) (X Y : E₁ × E₂) :
    christoffel (induced (flat V) (chartMap ρ A B ψ)) p X Y =
      (christoffel (induced (flat W) ψ) p.1 X.1 Y.1, 0) := by
  have H := isoImm_chartMap P hAB hρ
  refine (H.nondeg p hp).ext fun Z => ?_
  have hn := P.normal.normal p.1 hp.1 Z.1
  rw [flat_apply] at hn
  rw [← H.tangential hp X Y Z, flat_cov, second_chartMap P hp, flat_apply,
    inner_scaled_tangent P hAB hp, P.second hp.1, inner_sub_left, inner_smul_left, hn,
    induced_chartMap P hAB hp, induced_apply (flat W) ψ p.1 (christoffel _ _ _ _), flat_apply]
  simp

theorem hess_flatPart (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    (hp : p ∈ O ×ˢ (univ : Set E₂)) :
    hess (induced (flat V) (chartMap ρ A B ψ)) (flatPart B) p = fun _ _ => 0 := by
  funext X Y
  have h1 : fderiv ℝ (flatPart (E₁ := E₁) B) =
      fun _ => B.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E₁ E₂) :=
    funext fun q => (hasFDerivAt_flatPart q).fderiv
  rw [hess, christoffel_chartMap P hAB hρ hp, h1, fderiv_fun_const]
  simp

/-- `Δ x₀ = 0`. -/
theorem lap_flatPart (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    (hp : p ∈ O ×ˢ (univ : Set E₂)) :
    lapVec (induced (flat V) (chartMap ρ A B ψ)) (flatPart B) p = 0 := by
  rw [lapVec, hess_flatPart P hAB hρ hp]; simp [metricTrace]

/-- `∇dx₁(X, Y) = -⟨dψ(X₁), dψ(Y₁)⟩ x₁`. -/
theorem hess_roundPart (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ)) (hρ : ρ ≠ 0)
    (hp : p ∈ O ×ˢ (univ : Set E₂)) (X Y : E₁ × E₂) :
    hess (induced (flat V) (chartMap ρ A B ψ)) (roundPart ρ A ψ) p X Y =
      -(induced (flat W) ψ p.1 X.1 Y.1 • roundPart ρ A ψ p) := by
  rw [hess, christoffel_chartMap P hAB hρ hp, second_roundPart P hp, P.second hp.1,
    (hasFDerivAt_roundPart P hp).fderiv, map_sub, map_smul]
  simp [roundPart, scaled_apply]

end Patch

/-- The projection of `E₁ × E₂` onto the first factor. -/
def proj₁ (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] : E₁ × E₂ →L[ℝ] E₁ × E₂ :=
  (ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₂)

theorem proj₁_apply (X : E₁ × E₂) : proj₁ E₁ E₂ X = (X.1, 0) := rfl

theorem tr_proj₁ : tr (proj₁ E₁ E₂) = finrank ℝ E₁ := by
  have h1 : ((proj₁ E₁ E₂ : E₁ × E₂ →L[ℝ] E₁ × E₂) : E₁ × E₂ →ₗ[ℝ] E₁ × E₂) =
      LinearMap.inl ℝ E₁ E₂ ∘ₗ LinearMap.fst ℝ E₁ E₂ := rfl
  rw [tr, h1, LinearMap.trace_comp_comm', LinearMap.fst_comp_inl, LinearMap.trace_id]

/-- `Δ x₁ = (k / ρ²) x₁`, where `k` is the dimension of the sphere. -/
theorem lap_roundPart (P : SpherePatch ψ O) (hAB : ∀ w y, inner ℝ (A w) (B y) = (0 : ℝ))
    (hρ : ρ ≠ 0) (hp : p ∈ O ×ˢ (univ : Set E₂)) :
    lapVec (induced (flat V) (chartMap ρ A B ψ)) (roundPart ρ A ψ) p =
      (finrank ℝ E₁ / ρ ^ 2 : ℝ) • roundPart ρ A ψ p := by
  have H := isoImm_chartMap P hAB hρ
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hT : ∀ X Y, induced (flat V) (chartMap ρ A B ψ) p (proj₁ E₁ E₂ X) Y =
      ρ ^ 2 * induced (flat W) ψ p.1 X.1 Y.1 := fun X Y => by
    rw [induced_chartMap P hAB hp, proj₁_apply]; simp
  have e : hess (induced (flat V) (chartMap ρ A B ψ)) (roundPart ρ A ψ) p = fun X Y =>
      (induced (flat V) (chartMap ρ A B ψ) p (proj₁ E₁ E₂ X) Y) •
        (-(ρ ^ 2)⁻¹ • roundPart ρ A ψ p) := by
    funext X Y
    rw [hess_roundPart P hAB hρ hp, hT, smul_smul, ← neg_smul]
    congr 1
    field_simp
  rw [lapVec, e, metricTrace_smul_const, metricTrace_tr (H.nondeg p hp) (fun X Y => by
    rw [hT, H.isymm hp, hT, P.toIsoImm.isymm hp.1]), tr_proj₁, smul_smul, ← neg_smul]
  congr 1
  field_simp

end Biharmonic.Cylinders
