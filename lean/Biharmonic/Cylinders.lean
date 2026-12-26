-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Cylinders.Chart
public import Biharmonic.Cylinders.Family

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Cylinders: the circular cylinders `S^k(ρ) × ℝ^d` of the introduction

`cylinder h ρ : S^k × ℝ^d → ℝ^N`, `N = k + 1 + d`, is `(x, y) ↦ (ρ x, y)`. Its image is
`{z | z₀² + ... + z_k² = ρ²}`. For `k, d ≥ 1` and `ρ > 0` it satisfies `Δ H⃗ = (k / ρ²) H⃗` and is
not minimal, and it is of null 2-type. `circular_cylinders` is the sentence of the introduction
with `n = k + d`. `productCylinder` is the same map into the `L²` product `ℝ^(k+1) × ℝ^d`. There
are no hypotheses besides `1 ≤ k`, `1 ≤ d` and `0 < ρ`. -/

namespace Biharmonic.Cylinders
variable {k d N : ℕ}

section Coordinates

/-- `w ↦ (w, 0)`. -/
def headI (h : N = k + 1 + d) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun w := WithLp.toLp 2 fun i => Fin.append (fun j => w j) (fun _ : Fin d => (0 : ℝ))
    (Fin.cast h i)
  map_add' w w' := by
    subst h; ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' r w := by
    subst h; ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  norm_map' w := by
    subst h
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_add]

/-- `y ↦ (0, y)`. -/
def tailI (h : N = k + 1 + d) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := WithLp.toLp 2 fun i => Fin.append (fun _ : Fin (k + 1) => (0 : ℝ)) (fun j => y j)
    (Fin.cast h i)
  map_add' w w' := by
    subst h; ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' r w := by
    subst h; ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  norm_map' w := by
    subst h
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_add]

/-- The first `k + 1` coordinates of `ℝ^N`. -/
def headIx (h : N = k + 1 + d) (i : Fin (k + 1)) : Fin N := Fin.cast h.symm (Fin.castAdd d i)

/-- The last `d` coordinates of `ℝ^N`. -/
def tailIx (h : N = k + 1 + d) (j : Fin d) : Fin N := Fin.cast h.symm (Fin.natAdd (k + 1) j)

@[simp] theorem headIx_val (h : N = k + 1 + d) (i : Fin (k + 1)) : (headIx h i : ℕ) = i := rfl

@[simp] theorem tailIx_val (h : N = k + 1 + d) (j : Fin d) : (tailIx h j : ℕ) = k + 1 + j := rfl

theorem headI_head (h : N = k + 1 + d) (w : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    headI h w (headIx h i) = w i := by
  subst h; exact Fin.append_left (fun j => w j) (fun _ : Fin d => (0 : ℝ)) i

theorem headI_tail (h : N = k + 1 + d) (w : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin d) :
    headI h w (tailIx h j) = 0 := by
  subst h; exact Fin.append_right (fun j => w j) (fun _ : Fin d => (0 : ℝ)) j

theorem tailI_head (h : N = k + 1 + d) (y : EuclideanSpace ℝ (Fin d)) (i : Fin (k + 1)) :
    tailI h y (headIx h i) = 0 := by
  subst h; exact Fin.append_left (fun _ : Fin (k + 1) => (0 : ℝ)) (fun j => y j) i

theorem tailI_tail (h : N = k + 1 + d) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    tailI h y (tailIx h j) = y j := by
  subst h; exact Fin.append_right (fun _ : Fin (k + 1) => (0 : ℝ)) (fun j => y j) j

theorem sum_split (h : N = k + 1 + d) (f : Fin N → ℝ) :
    ∑ i, f i = ∑ i, f (headIx h i) + ∑ j, f (tailIx h j) := by
  subst h; exact Fin.sum_univ_add f

theorem ext_split (h : N = k + 1 + d) {z z' : EuclideanSpace ℝ (Fin N)}
    (h₁ : ∀ i, z (headIx h i) = z' (headIx h i)) (h₂ : ∀ j, z (tailIx h j) = z' (tailIx h j)) :
    z = z' := by
  subst h; ext i
  exact Fin.addCases h₁ h₂ i

theorem head_perp_tail (h : N = k + 1 + d) (w : EuclideanSpace ℝ (Fin (k + 1)))
    (y : EuclideanSpace ℝ (Fin d)) : inner ℝ (headI h w) (tailI h y) = (0 : ℝ) := by
  rw [PiLp.inner_apply, sum_split h]
  simp [headI_tail, tailI_head]

end Coordinates

/-- The circular cylinder `S^k(ρ) × ℝ^d` in `ℝ^N`, `N = k + 1 + d`, as the map
`(x, y) ↦ (ρ x, y)` on `S^k × ℝ^d`. -/
def cylinder (h : N = k + 1 + d) (ρ : ℝ) : CylM k d → EuclideanSpace ℝ (Fin N) :=
  cylMap ρ (headI h) (tailI h)

section Cylinder
variable (h : N = k + 1 + d) {ρ : ℝ}

theorem cylinder_head (p : CylM k d) (i : Fin (k + 1)) :
    cylinder h ρ p (headIx h i) = ρ * (p.1 : EuclideanSpace ℝ (Fin (k + 1))) i := by
  simp [cylinder, cylMap, headI_head, tailI_head]

theorem cylinder_tail (p : CylM k d) (j : Fin d) : cylinder h ρ p (tailIx h j) = p.2 j := by
  simp [cylinder, cylMap, headI_tail, tailI_tail]

/-- The image of the cylinder is given by the equation `z₀² + ... + z_k² = ρ²`. -/
theorem range_cylinder (hρ : 0 < ρ) :
    range (cylinder h ρ) = {z | ∑ i, z (headIx h i) ^ 2 = ρ ^ 2} := by
  rw [cylinder, range_cylMap hρ]
  ext z
  constructor
  · rintro ⟨w, y, hw, rfl⟩
    change ∑ i, (headI h w + tailI h y) (headIx h i) ^ 2 = ρ ^ 2
    rw [← hw, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.add_apply, headI_head, tailI_head, add_zero]
  · intro hz
    refine ⟨WithLp.toLp 2 fun i => z (headIx h i), WithLp.toLp 2 fun j => z (tailIx h j), ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, EuclideanSpace.real_norm_sq_eq]
      exact hz
    · refine ext_split h (fun i => ?_) fun j => ?_
      · rw [PiLp.add_apply, headI_head, tailI_head, add_zero]
      · rw [PiLp.add_apply, headI_tail, tailI_tail, zero_add]

theorem cylinder_smooth :
    ContMDiff 𝓘(ℝ, CylE k d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (cylinder h ρ) := cylMap_smooth

theorem cylinder_immersion (hρ : ρ ≠ 0) (p : CylM k d) : Function.Injective
    (mfderiv 𝓘(ℝ, CylE k d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (cylinder h ρ) p) :=
  cylMap_immersion (head_perp_tail h) hρ p

theorem cylinder_isClosedEmbedding (hρ : ρ ≠ 0) : IsClosedEmbedding (cylinder h ρ) :=
  cylMap_isClosedEmbedding (head_perp_tail h) hρ

theorem cylinder_hypersurface (hρ : ρ ≠ 0) : ImmersedHypersurface (E := CylE k d)
    (flatMetric (EuclideanSpace ℝ (Fin N))) (cylinder h ρ) :=
  cylMap_hypersurface (head_perp_tail h) hρ (by rw [finrank_euclideanSpace_fin, h]; omega)

/-- The cylinder is of null 2-type with eigenvalue `k / ρ²`. -/
theorem cylinder_isNullTwoType (hk : 1 ≤ k) (hd : 1 ≤ d) (hρ : ρ ≠ 0) :
    IsNullTwoType (cylinder h ρ) (cylinder_smooth h) (cylinder_immersion h hρ) (k / ρ ^ 2) :=
  cylMap_isNullTwoType (head_perp_tail h) hρ (by omega) (by omega)

/-- `Δ H⃗ = (k / ρ²) H⃗`. -/
theorem cylinder_meanEquation (hk : 1 ≤ k) (hρ : ρ ≠ 0) : MeanEquation (E := CylE k d)
    (flatMetric (EuclideanSpace ℝ (Fin N))) (cylinder h ρ) (k / ρ ^ 2) :=
  cylMap_meanEquation (head_perp_tail h) hρ (by omega)

/-- `⟨H⃗, H⃗⟩ = (k / (n ρ))²`, `n = k + d`. -/
theorem cylinder_sqMean (hk : 1 ≤ k) (hρ : ρ ≠ 0) (p : CylM k d) : sqMeanM (E := CylE k d)
    (flatMetric (EuclideanSpace ℝ (Fin N))) (cylinder h ρ) p = (k / ((k + d) * ρ)) ^ 2 :=
  cylMap_sqMean (head_perp_tail h) hρ (by omega) p

theorem cylinder_not_minimal (hk : 1 ≤ k) (hd : 1 ≤ d) (hρ : ρ ≠ 0) :
    ¬ IsMinimal (E := CylE k d) (flatMetric (EuclideanSpace ℝ (Fin N))) (cylinder h ρ) :=
  (cylinder_isNullTwoType h hk hd hρ).not_minimal

end Cylinder

/-- **The cylinders of the introduction.** For `k, d ≥ 1` and `ρ > 0` the hypersurface
`S^k(ρ) × ℝ^d` of `ℝ^(k+d+1)` is connected and properly embedded, satisfies
`Δ H⃗ = (k / ρ²) H⃗`, and is not minimal. It is of null 2-type. -/
theorem cylinder_family (hk : 1 ≤ k) (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    let φ : CylM k d → EuclideanSpace ℝ (Fin (k + d + 1)) := cylinder (by omega) ρ
    ConnectedSpace (CylM k d) ∧ IsClosedEmbedding φ ∧
    range φ = {z | ∑ i : Fin (k + 1), z (Fin.castLE (by omega) i) ^ 2 = ρ ^ 2} ∧
    ImmersedHypersurface (E := CylE k d) (flatMetric (EuclideanSpace ℝ (Fin (k + d + 1)))) φ ∧
    MeanEquation (E := CylE k d) (flatMetric (EuclideanSpace ℝ (Fin (k + d + 1)))) φ
      (k / ρ ^ 2) ∧
    ¬ IsMinimal (E := CylE k d) (flatMetric (EuclideanSpace ℝ (Fin (k + d + 1)))) φ ∧
    ∃ (hφ : ContMDiff 𝓘(ℝ, CylE k d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + d + 1))) ∞ φ)
      (hinj : ∀ p, Function.Injective
        (mfderiv 𝓘(ℝ, CylE k d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + d + 1))) φ p)),
      IsNullTwoType φ hφ hinj (k / ρ ^ 2) :=
  ⟨cyl_connected (by omega), cylinder_isClosedEmbedding _ hρ.ne', range_cylinder _ hρ,
    cylinder_hypersurface _ hρ.ne', cylinder_meanEquation _ hk hρ.ne',
    cylinder_not_minimal _ hk hd hρ.ne', cylinder_smooth _, cylinder_immersion _ hρ.ne',
    cylinder_isNullTwoType _ hk hd hρ.ne'⟩

/-- **The sentence of the introduction**, in the notation of the paper: the circular cylinders
`S^k(ρ) × ℝ^(n-k)` in `ℝ^(n+1)`, `1 ≤ k ≤ n - 1`, `ρ > 0`, satisfy `Δ H⃗ = L H⃗` with
`L = k / ρ²` and are not minimal. -/
theorem circular_cylinders {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) {ρ : ℝ} (hρ : 0 < ρ) :
    let φ : CylM k (n - k) → EuclideanSpace ℝ (Fin (n + 1)) := cylinder (by omega) ρ
    range φ = {z | ∑ i : Fin (k + 1), z (Fin.castLE (by omega) i) ^ 2 = ρ ^ 2} ∧
    ImmersedHypersurface (E := CylE k (n - k)) (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ ∧
    MeanEquation (E := CylE k (n - k)) (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ
      (k / ρ ^ 2) ∧
    ¬ IsMinimal (E := CylE k (n - k)) (flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) φ :=
  ⟨range_cylinder _ hρ, cylinder_hypersurface _ hρ.ne', cylinder_meanEquation _ hk hρ.ne',
    cylinder_not_minimal _ hk (by omega) hρ.ne'⟩

section Product

/-- The Euclidean space `ℝ^(k+1) × ℝ^d` with the `L²` norm. -/
abbrev ProdSpace (k d : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin d))

/-- `w ↦ (w, 0)`. -/
def inlI (k d : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] ProdSpace k d where
  toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  norm_map' w := by simp

/-- `y ↦ (0, y)`. -/
def inrI (k d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] ProdSpace k d where
  toLinearMap := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  norm_map' w := by simp

theorem inl_perp_inr (w : EuclideanSpace ℝ (Fin (k + 1))) (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (inlI k d w) (inrI k d y) = (0 : ℝ) := by
  rw [WithLp.prod_inner_apply]
  simp [inlI, inrI]

/-- The cylinder `(x, y) ↦ (ρ x, y)` in the `L²` product. -/
def productCylinder (k d : ℕ) (ρ : ℝ) (p : CylM k d) : ProdSpace k d :=
  WithLp.toLp 2 (ρ • (p.1 : EuclideanSpace ℝ (Fin (k + 1))), p.2)

theorem productCylinder_eq (ρ : ℝ) :
    productCylinder k d ρ = cylMap ρ (inlI k d) (inrI k d) := by
  funext p
  refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_) <;>
    simp [productCylinder, cylMap, inlI, inrI]

/-- The same family in the `L²` product `ℝ^(k+1) × ℝ^d`. -/
theorem productCylinder_family (hk : 1 ≤ k) (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    finrank ℝ (ProdSpace k d) = k + d + 1 ∧
    ImmersedHypersurface (E := CylE k d) (flatMetric (ProdSpace k d)) (productCylinder k d ρ) ∧
    MeanEquation (E := CylE k d) (flatMetric (ProdSpace k d)) (productCylinder k d ρ)
      (k / ρ ^ 2) ∧
    ¬ IsMinimal (E := CylE k d) (flatMetric (ProdSpace k d)) (productCylinder k d ρ) := by
  have hf : finrank ℝ (ProdSpace k d) = k + d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  rw [productCylinder_eq]
  exact ⟨hf, cylMap_hypersurface inl_perp_inr hρ.ne' hf,
    cylMap_meanEquation inl_perp_inr hρ.ne' (by omega),
    cylMap_not_minimal inl_perp_inr hρ.ne' (by omega) (by omega)⟩

end Product
end Biharmonic.Cylinders
