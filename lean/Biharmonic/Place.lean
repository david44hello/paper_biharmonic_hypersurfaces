-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Place.Expansion

@[expose] public section
noncomputable section
open scoped Polynomial PowerSeries

namespace Biharmonic

/-- Constants are mapped to constant Laurent series. -/
lemma laurent_algebraMap (a : ℂ) : algebraMap ℂ (LaurentSeries ℂ) a = HahnSeries.C a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

/-- Power series with zero constant term have positive order as Laurent series. -/
lemma order_ofPowerSeries_pos {k : Type*} [Field k] (f : k⟦X⟧) (h0 : f ≠ 0)
    (hc : PowerSeries.constantCoeff f = 0) :
    0 < (HahnSeries.ofPowerSeries ℤ k f).order := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.2 hc
  have hg : g ≠ 0 := right_ne_zero_of_mul h0
  have hg' : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  have hle : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
    rw [HahnSeries.le_order_iff_forall hg']
    intro j hj
    rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨n, hn⟩
    have h : (n : ℤ) = j := hn
    omega
  rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.order_mul (by simp) hg',
    HahnSeries.order_single one_ne_zero]
  omega

/-- Expansion of a localization that is a discrete valuation ring, if the residue classes of the
prime ideal are represented by constants. -/
theorem exists_localization_expansion {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    (P : Ideal B) [P.IsPrime] (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra B R] [IsLocalization.AtPrime R P] [Algebra k R] [IsScalarTower k B R]
    (hB : ∀ b : B, ∃ a : k, b - algebraMap k B a ∈ P) :
    ∃ f : R →ₐ[k] k⟦X⟧, Function.Injective f ∧
      ∀ b ∈ P, PowerSeries.constantCoeff (f (algebraMap B R b)) = 0 := by
  have hmem : ∀ b : B, algebraMap B R b ∈ IsLocalRing.maximalIdeal R ↔ b ∈ P := fun b =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff R P b
  have hR : ∀ r : R, ∃ a : k, r - algebraMap k R a ∈ IsLocalRing.maximalIdeal R := by
    intro r
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl r
    obtain ⟨a, ha⟩ := hB b
    obtain ⟨d, hd⟩ := hB s
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact s.2 (by simpa using hd)
    refine ⟨a / d, ?_⟩
    rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units R s), mul_sub,
      IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
      IsScalarTower.algebraMap_apply k B R, ← map_mul, ← map_sub, hmem]
    have h : (b : B) - s * algebraMap k B (a / d) =
        (b - algebraMap k B a) - algebraMap k B (a / d) * (s - algebraMap k B d) := by
      have h1 : algebraMap k B (a / d) * algebraMap k B d = algebraMap k B a := by
        rw [← map_mul, div_mul_cancel₀ _ hd0]
      linear_combination -h1
    rw [h]
    exact P.sub_mem ha (P.mul_mem_left _ hd)
  obtain ⟨f, hf, hfm⟩ := exists_dvr_expansion hR
  exact ⟨f, hf, fun b hb => hfm _ ((hmem b).2 hb)⟩

/-- The function field as an algebraic extension of the polynomial ring in `X`. -/
theorem exists_laurent_place_polynomial (F : Type*) [Field F] [Algebra ℂ F] [Algebra ℂ[X] F]
    [IsScalarTower ℂ ℂ[X] F] [FaithfulSMul ℂ[X] F] [Algebra.EssFiniteType ℂ F]
    [Algebra.IsAlgebraic ℂ[X] F] :
    ∃ e : F →ₐ[ℂ] LaurentSeries ℂ, 0 < (e (algebraMap ℂ[X] F Polynomial.X)).order := by
  let := FractionRing.liftAlgebra ℂ[X] F
  let K := FractionRing ℂ[X]
  let B := integralClosure ℂ[X] F
  have : IsScalarTower ℂ K F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] K, ← IsScalarTower.algebraMap_apply ℂ[X] K F,
      ← IsScalarTower.algebraMap_apply ℂ ℂ[X] F]
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp ℂ K F
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective ℂ[X] K)
  have : FiniteDimensional K F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsDedekindDomain B := integralClosure.isDedekindDomain ℂ[X] K F
  have : IsFractionRing B F := integralClosure.isFractionRing_of_finite_extension K F
  have : Module.Finite ℂ[X] B := IsIntegralClosure.finite ℂ[X] K F B
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := ℂ[X]) inferInstance inferInstance
  have : (Ideal.span {(Polynomial.X : ℂ[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  have hinj : Function.Injective (algebraMap ℂ[X] B) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, hPX⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B)
    (Ideal.span {(Polynomial.X : ℂ[X])})
  let x : B := algebraMap ℂ[X] B Polynomial.X
  have hx0 : x ≠ 0 := by
    intro h
    exact Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm))
  have hxP : x ∈ P := (Ideal.mem_of_liesOver P _ _).1 (Ideal.mem_span_singleton_self _)
  have hPb : P ≠ ⊥ := by
    rintro rfl
    exact hx0 (by simpa using hxP)
  let R := Localization.AtPrime P
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hPb R
  have hB : ∀ b : B, ∃ a : ℂ, b - algebraMap ℂ B a ∈ P := by
    intro b
    let := Ideal.Quotient.field P
    have : Module.Finite ℂ (B ⧸ P) := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ P)
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ P)).2
      (Ideal.Quotient.mk P b)
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ha, sub_eq_zero]
    rfl
  obtain ⟨f, hf, hfm⟩ := exists_localization_expansion P R hB
  let j : B →ₐ[ℂ] LaurentSeries ℂ :=
    { toRingHom := (HahnSeries.ofPowerSeries ℤ ℂ).comp
        ((f : R →+* ℂ⟦X⟧).comp (algebraMap B R))
      commutes' := fun a => by
        change HahnSeries.ofPowerSeries ℤ ℂ (f (algebraMap B R (algebraMap ℂ B a))) = _
        rw [← IsScalarTower.algebraMap_apply ℂ B R, f.commutes, HahnSeries.algebraMap_apply'] }
  have hBR : Function.Injective (algebraMap B R) :=
    IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
  have hjv : ∀ b, j b = HahnSeries.ofPowerSeries ℤ ℂ (f (algebraMap B R b)) := fun b => rfl
  have hj : Function.Injective j := fun a b h =>
    hBR (hf (HahnSeries.ofPowerSeries_injective (by simpa only [hjv] using h)))
  refine ⟨IsFractionRing.liftAlgHom hj, ?_⟩
  have hxF : algebraMap ℂ[X] F Polynomial.X = algebraMap B F x := rfl
  rw [hxF, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  change 0 < (HahnSeries.ofPowerSeries ℤ ℂ (f (algebraMap B R x))).order
  apply order_ofPowerSeries_pos
  · rw [Ne, map_eq_zero_iff f hf, map_eq_zero_iff _ hBR]
    exact hx0
  · exact hfm x hxP

/-- For a nonconstant function `g` in a complex function field of one variable there is a Laurent expansion at a place over `g = 0`. -/
theorem exists_laurent_place {F : Type*} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    (g : F) (hg : Transcendental ℂ g) (ha : ∀ x : F, IsAlgebraic (Algebra.adjoin ℂ {g}) x) :
    ∃ e : F →ₐ[ℂ] LaurentSeries ℂ, 0 < (e g).order := by
  let : Algebra ℂ[X] F := (Polynomial.aeval (R := ℂ) g).toRingHom.toAlgebra
  have hmap : ∀ p : ℂ[X], algebraMap ℂ[X] F p = Polynomial.aeval g p := fun p => rfl
  have : IsScalarTower ℂ ℂ[X] F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hmap, Polynomial.algebraMap_eq, Polynomial.aeval_C]
  have : FaithfulSMul ℂ[X] F := (faithfulSMul_iff_algebraMap_injective _ _).2
    (transcendental_iff_injective.1 hg)
  have : Algebra.IsAlgebraic ℂ[X] F := by
    refine ⟨fun y => ?_⟩
    let q : ℂ[X] →+* Algebra.adjoin ℂ {g} :=
      ((Polynomial.aeval (R := ℂ) g).codRestrict (Algebra.adjoin ℂ {g})
        (fun p => Polynomial.aeval_mem_adjoin_singleton ℂ g)).toRingHom
    have hq : Function.Surjective q := by
      rintro ⟨z, hz⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
      obtain ⟨p, hp⟩ := hz
      exact ⟨p, Subtype.ext hp⟩
    exact IsAlgebraic.of_ringHom_of_comp_eq (g := RingHom.id F) q (ha y) hq
      Function.injective_id (by ext <;> rfl)
  obtain ⟨e, he⟩ := exists_laurent_place_polynomial F
  exact ⟨e, by rwa [hmap, Polynomial.aeval_X] at he⟩

end Biharmonic
