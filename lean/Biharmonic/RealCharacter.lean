-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.MatrixDefs

/-! Characters of a complex matrix algebra take real values at real operators which are
self-adjoint for a positive definite form. Used for the real solutions in Remark 5.2. -/

@[expose] public section
noncomputable section
open Matrix

namespace Biharmonic

/-- A character value at a matrix in the algebra is an eigenvalue of this matrix. -/
theorem character_eigenvector {m : ℕ} (S : Subalgebra ℂ (Block m)) (χ : S →ₐ[ℂ] ℂ) (a : S) :
    ∃ v : Fin m → ℂ, v ≠ 0 ∧ (a : Block m) *ᵥ v = χ a • v := by
  have hzero : Polynomial.aeval a (a : Block m).charpoly = 0 := by
    apply Subtype.val_injective
    have hval := Polynomial.aeval_algHom_apply S.val a (a : Block m).charpoly
    rw [Subalgebra.coe_val, Matrix.aeval_self_charpoly] at hval
    exact hval.symm
  have hroot : (a : Block m).charpoly.eval (χ a) = 0 := by
    have happ := Polynomial.aeval_algHom_apply χ a (a : Block m).charpoly
    rw [hzero, map_zero, Polynomial.coe_aeval_eq_eval] at happ
    exact happ
  rw [Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hker
  rw [← hker, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- The real and imaginary parts of the action of a real matrix on a complex vector. -/
theorem real_mulVec_parts {m : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (v : Fin m → ℂ)
    (i : Fin m) :
    (((Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T) *ᵥ v) i).re
        = T (fun j => (v j).re) i ∧
      (((Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T) *ᵥ v) i).im
        = T (fun j => (v j).im) i := by
  constructor
  · rw [← LinearMap.toMatrix'_mulVec T (fun j => (v j).re)]
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  · rw [← LinearMap.toMatrix'_mulVec T (fun j => (v j).im)]
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]

/-- A complex eigenvalue of a real operator, self-adjoint for a positive definite form,
is real. The eigenvector is x + i y and the eigenvalue is p + i q. -/
theorem eigenvalue_real {m : ℕ} (T : (Fin m → ℝ) → (Fin m → ℝ))
    (b : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (hadd : ∀ x y z, b (x + y) z = b x z + b y z)
    (hsmul : ∀ (c : ℝ) x y, b (c • x) y = c * b x y)
    (hsym : ∀ x y, b x y = b y x) (hpos : ∀ x, x ≠ 0 → 0 < b x x)
    (hself : ∀ x y, b (T x) y = b x (T y))
    (x y : Fin m → ℝ) (p q : ℝ) (hne : x ≠ 0 ∨ y ≠ 0)
    (hx : T x = p • x + (-q) • y) (hy : T y = q • x + p • y) : q = 0 := by
  have hnonneg : ∀ w, 0 ≤ b w w := by
    intro w
    by_cases hw : w = 0
    · have hz := hsmul 0 w w
      rw [zero_smul, zero_mul] at hz
      rw [hw] at hz ⊢
      exact hz.ge
    · exact (hpos w hw).le
  have hsum : 0 < b x x + b y y := by
    rcases hne with hw | hw
    · exact add_pos_of_pos_of_nonneg (hpos x hw) (hnonneg y)
    · exact add_pos_of_nonneg_of_pos (hnonneg x) (hpos y hw)
  have hxy := hself x y
  rw [hsym x (T y), hx, hy, hadd, hadd, hsmul, hsmul, hsmul, hsmul, hsym y x] at hxy
  have hprod : q * (b x x + b y y) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_right hsum.ne'

/-- The real-solution assertion of Remark 5.2: a character of the algebra is real at a
real operator which is self-adjoint for a positive definite form. -/
theorem character_real {m : ℕ} (S : Subalgebra ℂ (Block m)) (χ : S →ₐ[ℂ] ℂ)
    (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hT : (Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T) ∈ S)
    (b : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (hadd : ∀ x y z, b (x+y) z = b x z + b y z)
    (hsmul : ∀ (c : ℝ) x y, b (c • x) y = c * b x y)
    (hsym : ∀ x y, b x y = b y x) (hpos : ∀ x, x ≠ 0 → 0 < b x x)
    (hself : ∀ x y, b (T x) y = b x (T y)) :
    (χ ⟨(Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T), hT⟩).im = 0 := by
  obtain ⟨v, hv, heig⟩ := character_eigenvector S χ
    ⟨(Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T), hT⟩
  set value := χ ⟨(Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' T), hT⟩ with hvalue
  refine eigenvalue_real T b hadd hsmul hsym hpos hself
    (fun j => (v j).re) (fun j => (v j).im) value.re value.im ?_ ?_ ?_
  · by_contra hboth
    push Not at hboth
    apply hv
    funext j
    exact Complex.ext (congrFun hboth.1 j) (congrFun hboth.2 j)
  · funext i
    have hi := (real_mulVec_parts T v i).1
    have heigi := congrFun heig i
    simp only at heigi
    rw [heigi] at hi
    rw [← hi]
    simp [Complex.mul_re, sub_eq_add_neg]
  · funext i
    have hi := (real_mulVec_parts T v i).2
    have heigi := congrFun heig i
    simp only at heigi
    rw [heigi] at hi
    rw [← hi]
    simp [Complex.mul_im, add_comm]

end Biharmonic
