-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Dimension
public import Biharmonic.QuotientField
public import Biharmonic.Orbit.Leading
public import Biharmonic.OrbitDim.Cayley

@[expose] public section
noncomputable section

open Matrix

namespace Biharmonic.Orbit

variable {m : ℕ}

/-! ### The numerator of `P ∘ Ψ` in the Cayley chart -/

section Ring

variable {R : Type*} [CommRing R]

/-- The product of all first components in the chart. -/
def denProd (c : R) (k : Fin 3 → R) (X : Fin m → Fin 3 → R) : R := ∏ i, (cayN c k *ᵥ X i) 0

/-- The numerator of `P ∘ Ψ` in the chart. -/
def num (θ c L : R) (k : Fin 3 → R) (X : Fin m → Fin 3 → R) : R :=
  defect θ (denProd c k X ^ 2 * c) (denProd c k X ^ 2 * L)
    (fun i => -(cayN c k *ᵥ X i) 1 * ∏ j ∈ Finset.univ.erase i, (cayN c k *ᵥ X j) 0)
    (fun i => -(cayN c k *ᵥ X i) 2 * ∏ j ∈ Finset.univ.erase i, (cayN c k *ᵥ X j) 0)

theorem map_num {S : Type*} [CommRing S] (φ : R →+* S) (θ c L : R) (k : Fin 3 → R)
    (X : Fin m → Fin 3 → R) :
    φ (num θ c L k X)
      = num (φ θ) (φ c) (φ L) (fun j => φ (k j)) (fun i j => φ (X i j)) := by
  simp only [num, denProd, map_defect, map_mul, map_neg, map_pow, map_prod, map_cayN_mulVec]

end Ring

section Field

variable {F : Type*} [Field F]

theorem num_eq (c L : F) (k : Fin 3 → F) (X : Fin m → Fin 3 → F)
    (hd : ∀ i, (cayN c k *ᵥ X i) 0 ≠ 0) :
    num (3⁻¹ : F) c L k X = denProd c k X ^ 3 *
      P c L (fun i => ratioA (cayN c k *ᵥ X i)) (fun i => ratioL (cayN c k *ᵥ X i)) := by
  have hY (i : Fin m) : denProd c k X
      = (cayN c k *ᵥ X i) 0 * ∏ j ∈ Finset.univ.erase i, (cayN c k *ᵥ X j) 0 :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [P, ← defect_scale, num]
  congr 1
  · ext i
    have := hd i
    rw [ratioA, hY i]
    field_simp
  · ext i
    have := hd i
    rw [ratioL, hY i]
    field_simp

theorem denProd_ne_zero (c : F) (k : Fin 3 → F) (X : Fin m → Fin 3 → F)
    (hd : ∀ i, (cayN c k *ᵥ X i) 0 ≠ 0) : denProd c k X ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hd i

theorem ratioA_smul {t : F} (ht : t ≠ 0) (v : Fin 3 → F) : ratioA (t • v) = ratioA v := by
  simp only [ratioA, Pi.smul_apply, smul_eq_mul]
  rw [← mul_neg, mul_div_mul_left _ _ ht]

theorem ratioL_smul {t : F} (ht : t ≠ 0) (v : Fin 3 → F) : ratioL (t • v) = ratioL v := by
  simp only [ratioL, Pi.smul_apply, smul_eq_mul]
  rw [← mul_neg, mul_div_mul_left _ _ ht]

end Field

/-- The numerator as a polynomial in the three parameters. -/
def numPoly (c L : ℂ) (X : Fin m → Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  num (MvPolynomial.C (3⁻¹ : ℂ)) (MvPolynomial.C c) (MvPolynomial.C L) MvPolynomial.X
    (fun i j => MvPolynomial.C (X i j))

theorem aeval_numPoly {K : Type*} [Field K] [Algebra ℂ K] (c L : ℂ) (X : Fin m → Fin 3 → ℂ)
    (k : Fin 3 → K) :
    MvPolynomial.aeval k (numPoly c L X)
      = num (3⁻¹ : K) (algebraMap ℂ K c) (algebraMap ℂ K L) k
        (fun i j => algebraMap ℂ K (X i j)) := by
  have h := map_num (MvPolynomial.aeval (R := ℂ) k).toRingHom
    (MvPolynomial.C (3⁻¹ : ℂ)) (MvPolynomial.C c) (MvPolynomial.C L) MvPolynomial.X
    (fun i j => MvPolynomial.C (X i j))
  have h3 : algebraMap ℂ K 3⁻¹ = 3⁻¹ := by rw [map_inv₀, map_ofNat]
  simpa [numPoly, h3, -map_inv₀] using h

open Cardinal Algebra in
/-- The dimension bound in the chart: `P ∘ Ψ` vanishes at `k` but not at a point `k₀`. -/
theorem trdeg_of_chart {F : Type} [Field F] [Algebra ℂ F] (c L : ℂ) (X : Fin m → Fin 3 → ℂ)
    (k₀ : Fin 3 → ℂ) (h₀ : ∀ i, (cayN c k₀ *ᵥ X i) 0 ≠ 0)
    (hP₀ : P c L (fun i => ratioA (cayN c k₀ *ᵥ X i)) (fun i => ratioL (cayN c k₀ *ᵥ X i)) ≠ 0)
    (k : Fin 3 → F)
    (hden : ∀ i, (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))) 0 ≠ 0)
    (hp : P (algebraMap ℂ F c) (algebraMap ℂ F L)
      (fun i => ratioA (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))))
      (fun i => ratioL (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j)))) = 0) :
    Algebra.trdeg ℂ (ratioField
      (fun i => ratioA (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))))
      (fun i => ratioL (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))))) ≤ 2 := by
  have hne : numPoly c L X ≠ 0 := by
    intro h
    have h1 := aeval_numPoly c L X k₀
    rw [h, map_zero] at h1
    have h2 := num_eq c L k₀ X h₀
    exact mul_ne_zero (pow_ne_zero 3 (denProd_ne_zero c k₀ X h₀)) hP₀ (h2.symm.trans h1.symm)
  have hz : MvPolynomial.aeval k (numPoly c L X) = 0 := by
    rw [aeval_numPoly, num_eq _ _ _ _ hden, hp, mul_zero]
  have hthree : trdeg ℂ (MvPolynomial (Fin 3) ℂ) = 3 := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  have hlt : trdeg ℂ (IntermediateField.adjoin ℂ (Set.range k)) < 3 := by
    rw [degree_range, ← hthree]
    refine trdeg_strict (MvPolynomial.aeval k : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] F).rangeRestrict
      (AlgHom.rangeRestrict_surjective _) hne (Subtype.ext hz) ?_
    rw [hthree]
    exact_mod_cast natCast_lt_aleph0 (n := 3)
  have hmem (i : Fin m) (j : Fin 3) :
      (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))) j
        ∈ IntermediateField.adjoin ℂ (Set.range k) := by
    apply IntermediateField.algebra_adjoin_le_adjoin ℂ (Set.range k)
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine ⟨(cayN (MvPolynomial.C c) MvPolynomial.X *ᵥ fun j => MvPolynomial.C (X i j)) j, ?_⟩
    have h := map_cayN_mulVec (MvPolynomial.aeval (R := ℂ) k).toRingHom (MvPolynomial.C c)
      MvPolynomial.X (fun j => MvPolynomial.C (X i j)) j
    simpa using h
  have hle : ratioField
      (fun i => ratioA (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))))
      (fun i => ratioL (cayN (algebraMap ℂ F c) k *ᵥ (fun j => algebraMap ℂ F (X i j))))
        ≤ IntermediateField.adjoin ℂ (Set.range k) := by
    rw [ratioField, IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact div_mem (neg_mem (hmem i 1)) (hmem i 0)
    · exact div_mem (neg_mem (hmem i 2)) (hmem i 0)
  have hlt' := (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)).trans_lt hlt
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1
    (hlt'.trans (by exact_mod_cast natCast_lt_aleph0 (n := 3)))
  rw [hn] at hlt' ⊢
  have : n < 3 := by exact_mod_cast hlt'
  exact_mod_cast (by omega : n ≤ 2)

end Biharmonic.Orbit
