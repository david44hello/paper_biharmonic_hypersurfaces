-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Module

namespace Biharmonic

section
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Diagonal entries of a common triangular form, for a module over a commutative algebra. -/
theorem exists_characters_module {C V : Type*} [CommRing C] [Algebra ℂ C] [AddCommGroup V]
    [Module ℂ V] [Module C V] [IsScalarTower ℂ C V] [FiniteDimensional ℂ V] :
    ∃ χ : Fin (finrank ℂ V) → (C →ₐ[ℂ] ℂ), ∀ x : C,
      LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V x) = ∑ i, χ i x := by
  let _ : LieRingModule C V := LieRingModule.ofAssociativeModule
  have : LieModule ℂ C V := LieModule.ofAssociativeModule
  have : IsLieAbelian C := ⟨fun x y => by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]⟩
  have hmul : ∀ χ : LieModule.Weight ℂ C V, ∃ v : V, v ≠ 0 ∧ ∀ x : C, x • v = χ x • v :=
    fun χ => LieModule.exists_forall_lie_eq_smul ℂ C V χ
  have hone : ∀ χ : LieModule.Weight ℂ C V, χ (1 : C) = 1 := by
    intro χ
    obtain ⟨v, hv, h⟩ := hmul χ
    have h1 := h 1
    rw [one_smul] at h1
    exact (smul_left_injective ℂ hv (by simpa using h1)).symm
  have hmm : ∀ (χ : LieModule.Weight ℂ C V) (x y : C), χ (x * y) = χ x * χ y := by
    intro χ x y
    obtain ⟨v, hv, h⟩ := hmul χ
    refine smul_left_injective ℂ hv ?_
    change χ (x * y) • v = (χ x * χ y) • v
    rw [← h, mul_smul, h y, smul_comm x, h x, smul_smul, mul_comm]
  let φ : LieModule.Weight ℂ C V → (C →ₐ[ℂ] ℂ) := fun χ =>
    AlgHom.ofLinearMap (LieModule.Weight.toLinear ℂ C V χ) (hone χ) (hmm χ)
  have hφ : ∀ χ x, φ χ x = χ x := fun _ _ => rfl
  have htr : ∀ x : C, LinearMap.trace ℂ V (Algebra.lsmul ℂ ℂ V x) =
      ∑ χ : LieModule.Weight ℂ C V, finrank ℂ (LieModule.genWeightSpace V χ) • φ χ x := by
    intro x
    have h1 := LieModule.traceForm_eq_sum_finrank_nsmul_mul ℂ C V x 1
    simp only [hone, mul_one] at h1
    rw [LieModule.traceForm_apply_apply] at h1
    refine Eq.trans ?_ h1
    congr 1
    ext v
    change x • v = x • ((1 : C) • v)
    rw [one_smul]
  have hcard : Fintype.card (Σ χ : LieModule.Weight ℂ C V,
      Fin (finrank ℂ (LieModule.genWeightSpace V χ))) = finrank ℂ V := by
    have h1 := htr 1
    simp only [map_one, LinearMap.trace_one, nsmul_eq_mul, mul_one] at h1
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact_mod_cast h1.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => φ (e.symm i).1, fun x => ?_⟩
  rw [htr x, e.symm.sum_comp (fun p => φ p.1 x), Fintype.sum_sigma]
  simp

end

/-- The same statement for a representation of a commutative algebra. -/
theorem exists_characters_algHom {C V : Type*} [CommRing C] [Algebra ℂ C] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : C →ₐ[ℂ] Module.End ℂ V) :
    ∃ χ : Fin (finrank ℂ V) → (C →ₐ[ℂ] ℂ), ∀ x : C,
      LinearMap.trace ℂ V (ρ x) = ∑ i, χ i x := by
  let _ : Module C V := Module.compHom _ ρ.toRingHom
  have : IsScalarTower ℂ C V := ⟨fun a x v => by
    change ρ (a • x) v = a • ρ x v
    rw [map_smul]; rfl⟩
  obtain ⟨χ, hχ⟩ := exists_characters_module (C := C) (V := V)
  refine ⟨χ, fun x => ?_⟩
  rw [← hχ x]
  rfl

/-- Commuting complex matrices have a common triangular form: on a commutative algebra of
`m × m` matrices the diagonal entries are `m` algebra homomorphisms whose sum is the trace. -/
theorem exists_characters {m : ℕ} (C : Subalgebra ℂ (Matrix (Fin m) (Fin m) ℂ))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) :
    ∃ χ : Fin m → (C →ₐ[ℂ] ℂ), ∀ x : C,
      (x : Matrix (Fin m) (Fin m) ℂ).trace = ∑ i, χ i x := by
  let _ : CommRing C := { C.toRing with
    mul_comm := fun x y => Subtype.ext (hC x x.2 y y.2) }
  let ρ : C →ₐ[ℂ] Module.End ℂ (Fin m → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).toAlgHom.comp C.val
  obtain ⟨χ, hχ⟩ := exists_characters_algHom ρ
  have hm : finrank ℂ (Fin m → ℂ) = m := by simp
  refine ⟨fun i => χ (finCongr hm.symm i), fun x => ?_⟩
  rw [(finCongr hm.symm).sum_comp (fun i => χ i x), ← hχ x]
  exact (Matrix.trace_mulVecLin_eq (x : Matrix (Fin m) (Fin m) ℂ)).symm

end Biharmonic
