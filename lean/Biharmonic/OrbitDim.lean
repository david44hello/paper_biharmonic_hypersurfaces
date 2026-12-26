-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Orbit
public import Biharmonic.Dimension
public import Biharmonic.QuotientField
public import Biharmonic.OrbitDim.Cayley
public import Biharmonic.OrbitDim.Numerator

@[expose] public section
noncomputable section

open Matrix

namespace Biharmonic.Orbit

/-! ### Moving two group elements into the Cayley chart -/

section Choice

variable {F : Type*} [Field F]

/-- The polynomial `cayD * (1 + tr (H M))` in the parameters of `M`. -/
def chiPoly (c : F) (H : Matrix (Fin 3) (Fin 3) F) : MvPolynomial (Fin 3) F :=
  cayD (MvPolynomial.C c) MvPolynomial.X
    + ∑ i, ∑ j, MvPolynomial.C (H i j) * cayN (MvPolynomial.C c) MvPolynomial.X j i

theorem eval_cayD (c : F) (k : Fin 3 → F) :
    MvPolynomial.eval k (cayD (MvPolynomial.C c) MvPolynomial.X) = cayD c k := by
  rw [map_cayD]
  simp

theorem eval_chiPoly (c : F) (H : Matrix (Fin 3) (Fin 3) F) (k : Fin 3 → F) :
    MvPolynomial.eval k (chiPoly c H) = cayD c k + (H * cayN c k).trace := by
  have h (i j : Fin 3) : MvPolynomial.eval k (cayN (MvPolynomial.C c) MvPolynomial.X i j)
      = cayN c k i j := by
    have := congrFun (congrFun (map_cayN (MvPolynomial.eval k) (MvPolynomial.C c)
      MvPolynomial.X) i) j
    simpa using this
  simp only [chiPoly, map_add, map_sum, map_mul, eval_cayD, h, MvPolynomial.eval_C,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

theorem chiPoly_ne_zero [CharZero F] {c : F} {H : Matrix (Fin 3) (Fin 3) F}
    (hH : c = 0 → H 0 0 = 1) : chiPoly c H ≠ 0 := by
  intro h
  have e (a b d : F) : cayD c ![a, b, d] + (H * cayN c ![a, b, d]).trace = 0 := by
    rw [← eval_chiPoly, h, map_zero]
  simp only [cayD, cayN, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three] at e
  simp at e
  have two : (2 : F) ≠ 0 := two_ne_zero
  have e0 := e 0 0 0
  have d1 := e 0 0 1
  have d2 := e 0 0 (-1)
  have a1 := e 1 0 0
  have a2 := e (-1) 0 0
  have b1 := e 0 1 0
  have b2 := e 0 (-1) 0
  have h00 : H 0 0 = -1 := by
    apply mul_left_cancel₀ two
    linear_combination (d1 + d2) / 2
  by_cases hc : c = 0
  · rw [hH hc] at h00
    exact two (by linear_combination h00)
  · have h1 : 2 * c * (1 - H 0 0) = 0 := by
      linear_combination (a1 + a2) / 2 + (b1 + b2) / 2 - 2 * e0
    rw [h00] at h1
    have h2 : 2 * c * (1 - -1) = 2 * 2 * c := by ring
    rw [h2] at h1
    exact mul_ne_zero (mul_ne_zero two two) hc h1

theorem InGroup.map {K : Type*} [Field K] (φ : F →+* K) {c : F} {G : Matrix (Fin 3) (Fin 3) F}
    (h : InGroup c G) : InGroup (φ c) (G.map φ) where
  gram_eq := by
    have hg : (gram c).map φ = gram (φ c) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gram, Matrix.diagonal]
    rw [← hg, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h.gram_eq]
  det_eq := by
    have := RingHom.map_det φ G
    rw [h.det_eq, map_one] at this
    exact this.symm
  col_zero := by
    intro hc i
    rw [Matrix.map_apply, h.col_zero (φ.injective (by rw [hc, map_zero])) i]
    simp [Matrix.one_apply]

/-- One complex group element moves two given group elements into the Cayley chart. -/
theorem exists_common_chart [Algebra ℂ F] [CharZero F] {c : ℂ} {H₁ H₂ : Matrix (Fin 3) (Fin 3) F}
    (h₁ : InGroup (algebraMap ℂ F c) H₁) (h₂ : InGroup (algebraMap ℂ F c) H₂) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, InGroup c M ∧
      (H₁ * M.map (algebraMap ℂ F) + 1).det ≠ 0 ∧ (H₂ * M.map (algebraMap ℂ F) + 1).det ≠ 0 := by
  have hD : cayD (MvPolynomial.C (algebraMap ℂ F c)) MvPolynomial.X
      ≠ (0 : MvPolynomial (Fin 3) F) := by
    intro h
    have := congrArg (MvPolynomial.eval (0 : Fin 3 → F)) h
    rw [eval_cayD, map_zero] at this
    simp [cayD] at this
  have hq₁ := chiPoly_ne_zero (c := algebraMap ℂ F c) (H := H₁)
    fun hc => by simpa using h₁.col_zero hc 0
  have hq₂ := chiPoly_ne_zero (c := algebraMap ℂ F c) (H := H₂)
    fun hc => by simpa using h₂.col_zero hc 0
  have hne := mul_ne_zero hD (mul_ne_zero hq₁ hq₂)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → ℂ, MvPolynomial.eval (fun i => algebraMap ℂ F (k i))
      (cayD (MvPolynomial.C (algebraMap ℂ F c)) MvPolynomial.X *
        (chiPoly (algebraMap ℂ F c) H₁ * chiPoly (algebraMap ℂ F c) H₂)) ≠ 0 := by
    by_contra! hcon
    apply hne
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℂ F))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℂ F).injective) fun x hx => ?_
    choose k hk using fun i => hx i (Set.mem_univ i)
    rw [map_zero, ← hcon k]
    congr 2
    exact (funext hk).symm
  rw [map_mul, map_mul, eval_cayD, eval_chiPoly, eval_chiPoly] at hk
  have hk0 := left_ne_zero_of_mul hk
  have hk1 := left_ne_zero_of_mul (right_ne_zero_of_mul hk)
  have hk2 := right_ne_zero_of_mul (right_ne_zero_of_mul hk)
  have hkc : cayD c k ≠ 0 := by
    intro h
    apply hk0
    rw [← map_cayD, h, map_zero]
  have hM := cay_mem hkc
  have hmap : ((cayD c k)⁻¹ • cayN c k).map (algebraMap ℂ F)
      = (cayD (algebraMap ℂ F c) fun i => algebraMap ℂ F (k i))⁻¹ •
        cayN (algebraMap ℂ F c) fun i => algebraMap ℂ F (k i) := by
    rw [← map_cayN, ← map_cayD]
    ext i j
    simp
  have key {H : Matrix (Fin 3) (Fin 3) F} (h : InGroup (algebraMap ℂ F c) H)
      (hne : cayD (algebraMap ℂ F c) (fun i => algebraMap ℂ F (k i))
        + (H * cayN (algebraMap ℂ F c) fun i => algebraMap ℂ F (k i)).trace ≠ 0) :
      (H * ((cayD c k)⁻¹ • cayN c k).map (algebraMap ℂ F) + 1).det ≠ 0 := by
    rw [(h.mul (hM.map (algebraMap ℂ F))).det_add_one, hmap, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    refine mul_ne_zero two_ne_zero fun h0 => hne ?_
    field_simp at h0
    exact h0.trans (mul_zero _)
  exact ⟨_, hM, key h₁ hk1, key h₂ hk2⟩

end Choice

/-- The dimension argument of Section 4.1: a point `Ψ(G)` of the orbit that satisfies `P = 0`
generates a field of transcendence degree at most two. -/
theorem orbit_trdeg {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {m : ℕ} (c L : ℂ)
    (X : Fin m → Fin 3 → ℂ) (hy : ∀ i, X i 0 ≠ 0)
    (hx : ∃ i, X i 1 ≠ 0 ∨ X i 2 ≠ 0) (G : Matrix (Fin 3) (Fin 3) F)
    (hG : InGroup (algebraMap ℂ F c) G)
    (hden : ∀ i, (G *ᵥ (fun j => algebraMap ℂ F (X i j))) 0 ≠ 0)
    (hp : P (algebraMap ℂ F c) (algebraMap ℂ F L)
      (fun i => ratioA (G *ᵥ (fun j => algebraMap ℂ F (X i j))))
      (fun i => ratioL (G *ᵥ (fun j => algebraMap ℂ F (X i j)))) = 0) :
    Algebra.trdeg ℂ (ratioField
      (fun i => ratioA (G *ᵥ (fun j => algebraMap ℂ F (X i j))))
      (fun i => ratioL (G *ᵥ (fun j => algebraMap ℂ F (X i j))))) ≤ 2 := by
  obtain ⟨G₀, hG₀, hd₀, hP₀⟩ := exists_P_ne_zero c L X hy hx
  obtain ⟨M, hM, hM1, hM2⟩ := exists_common_chart hG (hG₀.map (algebraMap ℂ F))
  have hM2' : (G₀ * M + 1).det ≠ 0 := by
    intro h
    apply hM2
    have := RingHom.map_det (algebraMap ℂ F) (G₀ * M + 1)
    rw [h, map_zero] at this
    rw [this, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_mul]
    congr 2
    ext i j
    simp [Matrix.one_apply, apply_ite (algebraMap ℂ F)]
  obtain ⟨k, hk, hkG⟩ := (hG.mul (hM.map (algebraMap ℂ F))).exists_cay hM1
  obtain ⟨k₀, hk₀, hkG₀⟩ := (hG₀.mul hM).exists_cay hM2'
  have hMu : IsUnit M.det := by rw [hM.det_eq]; exact isUnit_one
  -- the vectors moved back by `M`
  let Y : Fin m → Fin 3 → ℂ := fun i => M⁻¹ *ᵥ X i
  have hY₀ (i : Fin m) : cayN c k₀ *ᵥ Y i = cayD c k₀ • (G₀ *ᵥ X i) := by
    rw [← hkG₀, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]
  have hY (i : Fin m) : cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (Y i j))
      = cayD (algebraMap ℂ F c) k • (G *ᵥ fun j => algebraMap ℂ F (X i j)) := by
    have h1 : (fun j => algebraMap ℂ F (Y i j))
        = M⁻¹.map (algebraMap ℂ F) *ᵥ fun j => algebraMap ℂ F (X i j) := by
      ext j
      exact RingHom.map_mulVec _ _ _ _
    have h2 : M.map (algebraMap ℂ F) * M⁻¹.map (algebraMap ℂ F) = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hMu]
      simp
    rw [h1, ← hkG, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  have hA (i : Fin m) : ratioA (cayN (algebraMap ℂ F c) k *ᵥ fun j => algebraMap ℂ F (Y i j))
      = ratioA (G *ᵥ fun j => algebraMap ℂ F (X i j)) := by rw [hY, ratioA_smul hk]
  have hL (i : Fin m) : ratioL (cayN (algebraMap ℂ F c) k *ᵥ fun j => algebraMap ℂ F (Y i j))
      = ratioL (G *ᵥ fun j => algebraMap ℂ F (X i j)) := by rw [hY, ratioL_smul hk]
  have hmain := trdeg_of_chart c L Y k₀
    (fun i => by rw [hY₀]; exact mul_ne_zero hk₀ (hd₀ i))
    (by simpa only [hY₀, ratioA_smul hk₀, ratioL_smul hk₀] using hP₀) k
    (fun i => by rw [hY]; exact mul_ne_zero hk (hden i))
    (by simpa only [hA, hL] using hp)
  rw [funext hA, funext hL] at hmain
  exact hmain

end Biharmonic.Orbit
