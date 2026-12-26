-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Orbit.Defs

@[expose] public section
noncomputable section

open Matrix

namespace Biharmonic.Orbit

/-! ### The Cayley chart of the group

The chart is `K ↦ (1 - K)⁻¹ (1 + K)` for `K` skew with respect to the form `c y² + τ² + ν²`. The same
formulas are valid for `c = 0`. Denominators are cleared: `cayN c k` is the matrix `cayD c k • G`. -/

section Ring

variable {R : Type*} [CommRing R]

/-- The skew matrix with parameters `k`. -/
def cayK (c : R) (k : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, k 0, k 1; -(c * k 0), 0, k 2; -(c * k 1), -k 2, 0]

/-- The determinant of `1 - K`. -/
def cayD (c : R) (k : Fin 3 → R) : R := 1 + k 2 ^ 2 + c * (k 0 ^ 2 + k 1 ^ 2)

/-- The numerator of the Cayley transform. -/
def cayN (c : R) (k : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![1 + k 2 ^ 2 - c * k 0 ^ 2 - c * k 1 ^ 2, 2 * (k 0 - k 1 * k 2), 2 * (k 0 * k 2 + k 1);
     -(2 * c * (k 0 + k 1 * k 2)), 1 + c * k 1 ^ 2 - k 2 ^ 2 - c * k 0 ^ 2,
       2 * (k 2 - c * k 0 * k 1);
     2 * c * (k 0 * k 2 - k 1), -(2 * (k 2 + c * k 0 * k 1)),
       1 + c * k 0 ^ 2 - k 2 ^ 2 - c * k 1 ^ 2]

theorem det_one_sub_cayK (c : R) (k : Fin 3 → R) : (1 - cayK c k).det = cayD c k := by
  simp [cayK, cayD, Matrix.det_fin_three]
  ring

theorem adjugate_mul_cayK (c : R) (k : Fin 3 → R) :
    (1 - cayK c k).adjugate * (1 + cayK c k) = cayN c k := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayK, cayN, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem map_cayD {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (k : Fin 3 → R) :
    φ (cayD c k) = cayD (φ c) (fun i => φ (k i)) := by
  simp [cayD]

theorem map_cayN {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (k : Fin 3 → R) :
    (cayN c k).map φ = cayN (φ c) (fun i => φ (k i)) := by
  have two : φ 2 = 2 := map_ofNat φ 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayN, two]

theorem map_cayN_mulVec {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (k v : Fin 3 → R)
    (i : Fin 3) :
    φ ((cayN c k *ᵥ v) i) = (cayN (φ c) (fun j => φ (k j)) *ᵥ fun j => φ (v j)) i := by
  rw [RingHom.map_mulVec, map_cayN]
  rfl

theorem cayN_gram (c : R) (k : Fin 3 → R) :
    (cayN c k)ᵀ * gram c * cayN c k = cayD c k ^ 2 • gram c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayN, cayD, gram, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal] <;> ring

theorem cayN_det (c : R) (k : Fin 3 → R) : (cayN c k).det = cayD c k ^ 3 := by
  simp [cayN, cayD, Matrix.det_fin_three]
  ring

end Ring

section Field

variable {F : Type*} [Field F]

/-- The Cayley transform is in the group. -/
theorem cay_mem {c : F} {k : Fin 3 → F} (hk : cayD c k ≠ 0) :
    InGroup c ((cayD c k)⁻¹ • cayN c k) where
  gram_eq := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, cayN_gram,
      smul_smul, smul_smul]
    rw [show (cayD c k)⁻¹ * (cayD c k)⁻¹ * cayD c k ^ 2 = 1 by field_simp, one_smul]
  det_eq := by
    rw [Matrix.det_smul, cayN_det, Fintype.card_fin]
    field_simp
  col_zero := by
    rintro rfl i
    have h : cayD 0 k = 1 + k 2 ^ 2 := by simp [cayD]
    rw [h] at hk ⊢
    fin_cases i
    · simp [cayN, hk, Matrix.one_apply]
    · simp [cayN]
    · simp [cayN]

/-- In the group the diagonal entries of the adjugate are those of the matrix. -/
theorem InGroup.adjugate_diag {c : F} {G : Matrix (Fin 3) (Fin 3) F} (h : InGroup c G) :
    G.adjugate 0 0 = G 0 0 ∧ G.adjugate 1 1 = G 1 1 ∧ G.adjugate 2 2 = G 2 2 := by
  have key : Gᵀ * gram c = gram c * G.adjugate := by
    calc Gᵀ * gram c = Gᵀ * gram c * (G * G.adjugate) := by
          rw [Matrix.mul_adjugate, h.det_eq, one_smul, Matrix.mul_one]
      _ = (Gᵀ * gram c * G) * G.adjugate := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.gram_eq]
  have e (i : Fin 3) := congrFun (congrFun key i) i
  simp only [gram, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at e
  refine ⟨?_, by simpa using (e 1).symm, by simpa using (e 2).symm⟩
  by_cases hc : c = 0
  · have h0 := h.col_zero hc
    have hd := h.det_eq
    rw [Matrix.det_fin_three] at hd
    rw [Matrix.adjugate_fin_three]
    simp only [h0] at hd ⊢
    simp at hd ⊢
    linear_combination hd
  · have h0 := e 0
    simp only [Matrix.cons_val_zero] at h0
    exact mul_left_cancel₀ hc (by linear_combination -h0)

theorem InGroup.det_add_one {c : F} {G : Matrix (Fin 3) (Fin 3) F} (h : InGroup c G) :
    (G + 1).det = 2 * (1 + G.trace) := by
  obtain ⟨h0, h1, h2⟩ := h.adjugate_diag
  have hd := h.det_eq
  rw [Matrix.adjugate_fin_three] at h0 h1 h2
  rw [Matrix.det_fin_three] at hd ⊢
  simp [Matrix.trace_fin_three] at h0 h1 h2 ⊢
  linear_combination hd + h0 + h1 + h2

/-- Every group element without the eigenvalue `-1` is in the Cayley chart. -/
theorem InGroup.exists_cay [CharZero F] {c : F} {G : Matrix (Fin 3) (Fin 3) F} (h : InGroup c G)
    (hG : (G + 1).det ≠ 0) : ∃ k, cayD c k ≠ 0 ∧ cayD c k • G = cayN c k := by
  have hu : IsUnit (G + 1).det := isUnit_iff_ne_zero.2 hG
  have hu' : IsUnit (G + 1) := (Matrix.isUnit_iff_isUnit_det _).2 hu
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 3) (Fin 3) F, K * (G + 1) = G - 1 :=
    ⟨(G - 1) * (G + 1)⁻¹, Matrix.nonsing_inv_mul_cancel_right _ _ hu⟩
  have hKt : (G + 1)ᵀ * Kᵀ = (G - 1)ᵀ := by rw [← Matrix.transpose_mul, hK]
  have hskew : Kᵀ * gram c + gram c * K = 0 := by
    have h1 : (G + 1)ᵀ * (Kᵀ * gram c + gram c * K) * (G + 1) = 0 := by
      calc (G + 1)ᵀ * (Kᵀ * gram c + gram c * K) * (G + 1)
          = ((G + 1)ᵀ * Kᵀ) * gram c * (G + 1) + (G + 1)ᵀ * gram c * (K * (G + 1)) := by
            noncomm_ring
        _ = (G - 1)ᵀ * gram c * (G + 1) + (G + 1)ᵀ * gram c * (G - 1) := by rw [hK, hKt]
        _ = 2 • (Gᵀ * gram c * G) - 2 • gram c := by
            rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
            noncomm_ring
        _ = 0 := by rw [h.gram_eq, sub_self]
    have hut : IsUnit (G + 1)ᵀ := (Matrix.isUnit_transpose _).2 hu'
    exact hut.mul_right_eq_zero.1 (hu'.mul_left_eq_zero.1 h1)
  have e (i j : Fin 3) := congrFun (congrFun hskew i) j
  simp only [gram, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.zero_apply] at e
  have two : (2 : F) ≠ 0 := two_ne_zero
  have k11 : K 1 1 = 0 := by
    have := e 1 1
    simp at this
    exact this
  have k22 : K 2 2 = 0 := by
    have := e 2 2
    simp at this
    exact this
  have k21 : K 2 1 = -K 1 2 := by
    have := e 1 2
    simp at this
    linear_combination this
  have k10 : K 1 0 = -(c * K 0 1) := by
    have := e 0 1
    simp at this
    linear_combination this
  have k20 : K 2 0 = -(c * K 0 2) := by
    have := e 0 2
    simp at this
    linear_combination this
  have k00 : K 0 0 = 0 := by
    by_cases hc : c = 0
    · have h0 := h.col_zero hc
      have h1 := congrFun (congrFun hK 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h1
      simp only [Matrix.add_apply, Matrix.sub_apply, h0] at h1
      simpa using h1
    · have h0 := e 0 0
      simp only [Matrix.cons_val_zero] at h0
      have : 2 * c * K 0 0 = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two hc)
  have hKk : K = cayK c ![K 0 1, K 0 2, K 1 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cayK, k00, k11, k22, k21, k10, k20]
  have h1 : (1 - K) * G = 1 + K := by
    have : (1 - K) * G = G - (K * (G + 1)) + K := by noncomm_ring
    rw [this, hK]
    abel
  have h2 : (1 - K) * (G + 1) = (2 : F) • 1 := by
    rw [mul_add, h1, mul_one, two_smul]
    abel
  refine ⟨![K 0 1, K 0 2, K 1 2], ?_, ?_⟩
  · rw [← det_one_sub_cayK, ← hKk]
    intro h0
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ two this.symm
  · rw [← adjugate_mul_cayK, ← det_one_sub_cayK, ← hKk, ← h1, ← Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

end Field

end Biharmonic.Orbit
