-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
open Cardinal Algebra Set MvPolynomial
open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

namespace Biharmonic

/-- The image of a dominant specialization with nontrivial kernel has smaller
transcendence degree when the original degree is finite. -/
theorem trdeg_strict {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (hs : Function.Surjective φ)
    {u : A} (hu : u ≠ 0) (hz : φ u = 0) (hfin : trdeg ℂ A < ℵ₀) :
    trdeg ℂ B < trdeg ℂ A := by
  classical
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ B
  choose x hx using fun i => hs (y i)
  have hxy : φ ∘ x = y := funext hx
  have hind : AlgebraicIndependent ℂ (φ ∘ x) := hxy.symm ▸ hy.1
  have hi := hind.of_comp φ
  by_contra! hdeg
  have htb := hi.isTranscendenceBasis_of_trdeg_le hfin (hdeg.trans_eq hy.cardinalMk_eq_trdeg.symm)
  have ha : IsAlgebraic (Algebra.adjoin ℂ (range x)) u := htb.isAlgebraic.isAlgebraic u
  obtain ⟨r, hr, v, hv⟩ := ha.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hu)
  have hrz : φ r = 0 := by
    change φ (algebraMap (Algebra.adjoin ℂ (range x)) A r) = 0
    rw [hv, map_mul, hz, zero_mul]
  have hm : (r : A) ∈ (MvPolynomial.aeval x : MvPolynomial ι ℂ →ₐ[ℂ] A).range :=
    (Algebra.adjoin_range_eq_range_aeval ℂ x) ▸ r.property
  obtain ⟨p, hp⟩ := hm
  change aeval x p = (r : A) at hp
  have hcomp : MvPolynomial.aeval (φ ∘ x) = φ.comp (MvPolynomial.aeval x) := by
    ext; simp
  have h0 : p = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hind
    rw [hcomp, AlgHom.comp_apply, hp, hrz, map_zero]
  apply hr
  apply Subtype.ext
  rw [← hp, h0, map_zero]
  rfl

variable {ι : Type} {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]

theorem degree_adjoin (s : Set F) :
    trdeg ℂ (IntermediateField.adjoin ℂ s) = trdeg ℂ (Algebra.adjoin ℂ s) := by
  have hfaith : FaithfulSMul ℂ (Algebra.adjoin ℂ s) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ (Algebra.adjoin ℂ s)).injective
  have hz : trdeg (Algebra.adjoin ℂ s) (IntermediateField.adjoin ℂ s) = 0 :=
    trdeg_eq_zero_iff.mpr (by infer_instance)
  rw [← trdeg_add_eq ℂ (Algebra.adjoin ℂ s), hz, add_zero]

theorem degree_range (x : ι → F) :
    trdeg ℂ (IntermediateField.adjoin ℂ (range x)) =
      trdeg ℂ (MvPolynomial.aeval x : MvPolynomial ι ℂ →ₐ[ℂ] F).range :=
  (degree_adjoin _).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval ℂ x)).trdeg_eq

/-- Polynomial relations preserved under a specialization, together with a relation
acquired only in the limit, strictly decrease the dimension. -/
theorem degree_drop (x : ι → F) (y : ι → E)
    (hrel : ∀ p : MvPolynomial ι ℂ, aeval x p = 0 → aeval y p = 0)
    (hnew : ∃ p : MvPolynomial ι ℂ, aeval x p ≠ 0 ∧ aeval y p = 0)
    (hfin : trdeg ℂ (IntermediateField.adjoin ℂ (range x)) < ℵ₀) :
    trdeg ℂ (IntermediateField.adjoin ℂ (range y)) <
    trdeg ℂ (IntermediateField.adjoin ℂ (range x)) := by
  rw [degree_range] at hfin
  rw [degree_range, degree_range]
  let f : MvPolynomial ι ℂ →ₐ[ℂ] F := aeval x
  let g : MvPolynomial ι ℂ →ₐ[ℂ] E := aeval y
  have hk : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker g.rangeRestrict.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    exact Subtype.ext (hrel p (congrArg Subtype.val hp))
  obtain ⟨p, hne, he⟩ := hnew
  let H := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective g.rangeRestrict hk
  have hs : Function.Surjective H :=
    AlgHom.liftOfSurjective_surjective _ _ _ _ g.rangeRestrict_surjective
  apply trdeg_strict H hs (u := f.rangeRestrict p) _ _ hfin
  · exact fun h => hne (congrArg Subtype.val h)
  · unfold H
    rw [AlgHom.liftOfSurjective_apply]
    exact Subtype.ext he

end Biharmonic
