-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section

open Matrix

namespace Biharmonic.Orbit

variable {m : ℕ}

/-! ### The polynomial `P`

`θ` stands for `1/3`, so that the formulas make sense in every commutative ring, for example in a
polynomial ring. `P` is the version for fields. -/

section Polynomial

variable {R : Type*} [CommRing R]

/-- `κ = -(1/3) ∑ λ_i`. -/
def kap (θ : R) (l : Fin m → R) : R := -θ * ∑ i, l i

/-- `κ'` along the vector field `λ' = (λ - κ) a`, `a' = a² + κ λ + c`. -/
def kap1 (θ : R) (a l : Fin m → R) : R := -θ * ∑ i, (l i - kap θ l) * a i

/-- `κ''` along the same vector field. -/
def kap2 (θ c : R) (a l : Fin m → R) : R :=
  -θ * ∑ i, (((l i - kap θ l) * a i - kap1 θ a l) * a i
    + (l i - kap θ l) * (a i ^ 2 + kap θ l * l i + c))

/-- `κ'' - κ' ∑ a_i - κ (κ² + ∑ λ_i² - Λ)` as a polynomial in `a, λ`. -/
def defect (θ c L : R) (a l : Fin m → R) : R :=
  kap2 θ c a l - kap1 θ a l * (∑ i, a i)
    - kap θ l * (kap θ l ^ 2 + (∑ i, l i ^ 2) - L)

theorem map_defect {S : Type*} [CommRing S] (φ : R →+* S) (θ c L : R) (a l : Fin m → R) :
    φ (defect θ c L a l) = defect (φ θ) (φ c) (φ L) (fun i => φ (a i)) (fun i => φ (l i)) := by
  simp [defect, kap2, kap1, kap]

end Polynomial

section Field

variable {F : Type*} [Field F]

/-- For characteristic different from three this evaluates the polynomial `P` of Section 4.1 at `(a, λ)`. -/
def P (c L : F) (a l : Fin m → F) : F := defect (3⁻¹ : F) c L a l

theorem map_P {K : Type*} [Field K] (φ : F →+* K) (c L : F) (a l : Fin m → F) :
    φ (P c L a l) = P (φ c) (φ L) (fun i => φ (a i)) (fun i => φ (l i)) := by
  rw [P, map_defect, map_inv₀, map_ofNat, P]

/-- `a = -τ / y` for `v = (y, τ, ν)`. -/
def ratioA (v : Fin 3 → F) : F := -v 1 / v 0

/-- `λ = -ν / y` for `v = (y, τ, ν)`. -/
def ratioL (v : Fin 3 → F) : F := -v 2 / v 0

end Field

/-- `P` as a polynomial. The variable `inl i` is `a_i` and `inr i` is `λ_i`. -/
def PPoly (m : ℕ) (c L : ℂ) : MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  defect (MvPolynomial.C (3⁻¹ : ℂ)) (MvPolynomial.C c) (MvPolynomial.C L)
    (fun i => MvPolynomial.X (Sum.inl i)) (fun i => MvPolynomial.X (Sum.inr i))

theorem aeval_PPoly {K : Type*} [Field K] [Algebra ℂ K] (c L : ℂ) (a l : Fin m → K) :
    MvPolynomial.aeval (Sum.elim a l) (PPoly m c L)
      = P (algebraMap ℂ K c) (algebraMap ℂ K L) a l := by
  have h := map_defect (MvPolynomial.aeval (R := ℂ) (Sum.elim a l)).toRingHom
    (MvPolynomial.C (3⁻¹ : ℂ)) (MvPolynomial.C c) (MvPolynomial.C L)
    (fun i : Fin m => MvPolynomial.X (Sum.inl i)) (fun i : Fin m => MvPolynomial.X (Sum.inr i))
  have h3 : algebraMap ℂ K 3⁻¹ = 3⁻¹ := by rw [map_inv₀, map_ofNat]
  simpa [PPoly, P, h3, -map_inv₀] using h

/-! ### The group -/

section Group

variable {R : Type*} [CommRing R]

/-- Gram matrix of the form `c y² + τ² + ν²`. -/
def gram (c : R) : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![c, 1, 1]

/-- The group `𝒢` of Section 4.1. For `c ≠ 0` it is `SO` of the form. For `c = 0` the condition
on the first column leaves the maps `(y, w) ↦ (y + ℓ w, ϱ w)` with `ϱ ∈ SO(2)`. -/
structure InGroup (c : R) (G : Matrix (Fin 3) (Fin 3) R) : Prop where
  gram_eq : Gᵀ * gram c * G = gram c
  det_eq : G.det = 1
  col_zero : c = 0 → ∀ i, G i 0 = (1 : Matrix (Fin 3) (Fin 3) R) i 0

/-- The quadratic form `c y² + τ² + ν²`. -/
def quad (c : R) (v : Fin 3 → R) : R := c * v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

theorem quad_eq (c : R) (v : Fin 3 → R) : quad c v = v ⬝ᵥ (gram c *ᵥ v) := by
  simp [quad, gram, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  ring

theorem InGroup.quad_mulVec {c : R} {G : Matrix (Fin 3) (Fin 3) R} (h : InGroup c G)
    (v : Fin 3 → R) : quad c (G *ᵥ v) = quad c v := by
  have key : v ⬝ᵥ ((Gᵀ * gram c * G) *ᵥ v) = (G *ᵥ v) ⬝ᵥ (gram c *ᵥ (G *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.vecMul_transpose]
  rw [quad_eq, quad_eq, ← key, h.gram_eq]

theorem InGroup.mulVec_e₀ {G : Matrix (Fin 3) (Fin 3) R} (h : InGroup 0 G) :
    G *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h.col_zero rfl]

theorem InGroup.one (c : R) : InGroup c (1 : Matrix (Fin 3) (Fin 3) R) :=
  ⟨by simp, by simp, fun _ _ => rfl⟩

theorem InGroup.mul {c : R} {G H : Matrix (Fin 3) (Fin 3) R} (hG : InGroup c G)
    (hH : InGroup c H) : InGroup c (G * H) := by
  refine ⟨?_, by rw [Matrix.det_mul, hG.det_eq, hH.det_eq, one_mul], fun hc i => ?_⟩
  · calc (G * H)ᵀ * gram c * (G * H) = Hᵀ * (Gᵀ * gram c * G) * H := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = gram c := by rw [hG.gram_eq, hH.gram_eq]
  · rw [Matrix.mul_apply, Fin.sum_univ_three, hH.col_zero hc, hH.col_zero hc, hH.col_zero hc]
    simp [hG.col_zero hc]

end Group

end Biharmonic.Orbit
