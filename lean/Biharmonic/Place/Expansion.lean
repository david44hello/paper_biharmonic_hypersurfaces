-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section
open scoped PowerSeries

namespace Biharmonic

section Digits

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

/-- Power series of the residues of the iterated shifts of `r`. -/
def digitSeries (c : R →ₐ[k] k) (T : R → R) (r : R) : k⟦X⟧ :=
  PowerSeries.mk fun n => c (T^[n] r)

omit [IsDomain R] in
lemma digitSeries_eq (c : R →ₐ[k] k) (T : R → R) (r : R) :
    digitSeries c T r = PowerSeries.C (c r) + PowerSeries.X * digitSeries c T (T r) := by
  ext n
  cases n with
  | zero => simp [digitSeries]
  | succ n => simp [digitSeries, PowerSeries.coeff_succ_X_mul]

omit [IsDomain R] in
lemma digitSeries_add (c : R →ₐ[k] k) (T : R → R) (hT : ∀ r s, T (r + s) = T r + T s) (r s : R) :
    digitSeries c T (r + s) = digitSeries c T r + digitSeries c T s := by
  have h : ∀ (n : ℕ) (r s : R), T^[n] (r + s) = T^[n] r + T^[n] s := by
    intro n
    induction n with
    | zero => intro r s; rfl
    | succ n ih => intro r s; simp [Function.iterate_succ_apply, hT, ih]
  ext n
  simp [digitSeries, h]

omit [IsDomain R] in
lemma digitSeries_mul (c : R →ₐ[k] k) (T : R → R) (ha : ∀ r s, T (r + s) = T r + T s)
    (hm : ∀ r s, T (r * s) = algebraMap k R (c r) * T s + T r * s)
    (hs : ∀ a s, T (algebraMap k R a * s) = algebraMap k R a * T s) (r s : R) :
    digitSeries c T (r * s) = digitSeries c T r * digitSeries c T s := by
  have hsm : ∀ (a : k) (s : R),
      digitSeries c T (algebraMap k R a * s) = PowerSeries.C a * digitSeries c T s := by
    intro a s
    have h : ∀ (n : ℕ) (s : R), T^[n] (algebraMap k R a * s) = algebraMap k R a * T^[n] s := by
      intro n
      induction n with
      | zero => intro s; rfl
      | succ n ih => intro s; simp [Function.iterate_succ_apply, hs, ih]
    ext n
    simp [digitSeries, h]
  have key : ∀ (n : ℕ) (r s : R), PowerSeries.coeff n (digitSeries c T (r * s)) =
      PowerSeries.coeff n (digitSeries c T r * digitSeries c T s) := by
    intro n
    induction n with
    | zero => intro r s; simp [digitSeries]
    | succ n ih =>
      intro r s
      have h1 : digitSeries c T r * digitSeries c T s =
          PowerSeries.C (c r) * digitSeries c T s +
            PowerSeries.X * (digitSeries c T (T r) * digitSeries c T s) := by
        rw [digitSeries_eq c T r]; ring
      have h2 : PowerSeries.coeff (n + 1) (digitSeries c T s) =
          PowerSeries.coeff n (digitSeries c T (T s)) := by
        simp [digitSeries]
      have h3 : PowerSeries.coeff (n + 1) (digitSeries c T (r * s)) =
          PowerSeries.coeff n (digitSeries c T (T (r * s))) := by
        simp [digitSeries]
      rw [h3, hm, digitSeries_add c T ha, hsm, h1, map_add, map_add, ih,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, h2, PowerSeries.coeff_succ_X_mul]
  ext n
  exact key n r s

/-- Expansion in powers of a nonzero generator `p` of the kernel of a `k`-point of a domain. -/
theorem exists_expansion (c : R →ₐ[k] k) (p : R) (hp : p ≠ 0) (hcp : c p = 0)
    (hd : ∀ r, c r = 0 → p ∣ r) :
    ∃ f : R →ₐ[k] k⟦X⟧, f p = PowerSeries.X ∧ ∀ r, PowerSeries.constantCoeff (f r) = c r := by
  have hc : ∀ a : k, c (algebraMap k R a) = a := fun a => by simp
  have hex : ∀ r, ∃ t, r = algebraMap k R (c r) + p * t := by
    intro r
    obtain ⟨t, ht⟩ := hd (r - algebraMap k R (c r)) (by simp)
    exact ⟨t, by rw [← ht]; ring⟩
  choose T hT using hex
  have ha : ∀ r s, T (r + s) = T r + T s := by
    intro r s
    apply mul_left_cancel₀ hp
    have h := hT (r + s)
    rw [map_add, map_add] at h
    linear_combination hT r + hT s - h
  have hm : ∀ r s, T (r * s) = algebraMap k R (c r) * T s + T r * s := by
    intro r s
    apply mul_left_cancel₀ hp
    have h := hT (r * s)
    rw [map_mul, map_mul] at h
    linear_combination s * hT r + algebraMap k R (c r) * hT s - h
  have h0 : ∀ a, T (algebraMap k R a) = 0 := by
    intro a
    apply mul_left_cancel₀ hp
    have h := hT (algebraMap k R a)
    rw [hc] at h
    linear_combination -h
  have hs : ∀ a s, T (algebraMap k R a * s) = algebraMap k R a * T s := by
    intro a s
    rw [hm, hc, h0]; ring
  have hTp : T p = 1 := by
    apply mul_left_cancel₀ hp
    have h := hT p
    rw [hcp, map_zero] at h
    linear_combination -h
  have hC : ∀ a, digitSeries c T (algebraMap k R a) = PowerSeries.C a := by
    intro a
    have hz : digitSeries c T (0 : R) = 0 := by
      have h := digitSeries_add c T ha 0 0
      simpa using h
    rw [digitSeries_eq, h0, hz, hc]; simp
  refine ⟨{ toFun := digitSeries c T
            map_one' := by simpa using hC 1
            map_mul' := digitSeries_mul c T ha hm hs
            map_zero' := by simpa using hC 0
            map_add' := digitSeries_add c T ha
            commutes' := fun a => by rw [hC]; rfl }, ?_, ?_⟩
  · change digitSeries c T p = _
    have h1 : digitSeries c T (1 : R) = 1 := by simpa using hC 1
    rw [digitSeries_eq, hTp, h1, hcp]; simp
  · intro r
    change PowerSeries.constantCoeff (digitSeries c T r) = c r
    rw [digitSeries_eq]; simp

end Digits

section DVR

open IsLocalRing

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra k R]

/-- A discrete valuation ring with coefficient field `k` embeds in the power series ring over `k`,
and elements of its maximal ideal map to series with zero constant term. -/
theorem exists_dvr_expansion
    (hr : ∀ r : R, ∃ a : k, r - algebraMap k R a ∈ maximalIdeal R) :
    ∃ f : R →ₐ[k] k⟦X⟧, Function.Injective f ∧
      ∀ r ∈ maximalIdeal R, PowerSeries.constantCoeff (f r) = 0 := by
  have hbij : Function.Bijective (Algebra.ofId k (ResidueField R)) := by
    refine ⟨(algebraMap k (ResidueField R)).injective, fun x => ?_⟩
    obtain ⟨r, rfl⟩ := residue_surjective x
    obtain ⟨a, ha⟩ := hr r
    refine ⟨a, ?_⟩
    have h := (residue_eq_zero_iff _).2 ha
    rw [map_sub, sub_eq_zero] at h
    rw [h]; rfl
  let E : k ≃ₐ[k] ResidueField R := AlgEquiv.ofBijective _ hbij
  let c : R →ₐ[k] k := (E.symm : ResidueField R →ₐ[k] k).comp
    (IsScalarTower.toAlgHom k R (ResidueField R))
  have hc : ∀ r, c r = 0 ↔ r ∈ maximalIdeal R := by
    intro r
    rw [← residue_eq_zero_iff]
    change E.symm (residue R r) = 0 ↔ _
    simp
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax := hp.maximalIdeal_eq
  obtain ⟨f, hfp, hfc⟩ := exists_expansion c p hp.ne_zero
    ((hc p).2 (by rw [hmax]; exact Ideal.mem_span_singleton_self p))
    (fun r h => by
      have h' := (hc r).1 h
      rw [hmax] at h'
      exact Ideal.mem_span_singleton.1 h')
  refine ⟨f, ?_, fun r h => by rw [hfc, (hc r).2 h]⟩
  rw [injective_iff_map_eq_zero]
  intro r h
  by_contra hne
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hp
  rw [map_mul, map_pow, hfp] at h
  rcases mul_eq_zero.1 h with h | h
  · exact (u.isUnit.map f).ne_zero h
  · exact pow_ne_zero n PowerSeries.X_ne_zero h

end DVR

end Biharmonic
