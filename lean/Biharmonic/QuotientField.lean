-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.ResidueArgument
@[expose] public section
noncomputable section

namespace Biharmonic
open Inputs IntermediateField
variable {F : Type} [Field F] [Algebra ℂ F] {m : ℕ}
  {D : Derivation ℂ F F} {b l : Fin m → F} {h : F}

def ratioField (b l : Fin m → F) :=
  IntermediateField.adjoin ℂ (Set.range b ∪ Set.range l)

namespace Projective

theorem restrict_deriv (E : IntermediateField ℂ F) (D : Derivation ℂ F F)
    (he : ∀ x ∈ E, D x ∈ E) :
    ∃ d : Derivation ℂ E E, ∀ x : E, (d x : F) = D (x : F) := by
  let L : E →ₗ[ℂ] E := {
    toFun := fun x => ⟨D x, he x x.property⟩
    map_add' := fun x y => Subtype.ext (D.map_add x y)
    map_smul' := fun r x => Subtype.ext (D.map_smul r x) }
  refine ⟨⟨L, ?_, ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext D.map_one_eq_zero
  · intro x y
    exact Subtype.ext (D.leibniz x y)

theorem deriv_stable (s : Projective D b l h) (hh : h ∈ ratioField b l)
    (x : F) (hx : x ∈ ratioField b l) : D x ∈ ratioField b l := by
  let E := ratioField b l
  have hb (i) : b i ∈ E := subset_adjoin ℂ _ (Or.inl ⟨i, rfl⟩)
  have hl (i) : l i ∈ E := subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)
  change D x ∈ E
  unfold ratioField at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [s.db]
      exact E.sub_mem (E.add_mem (_root_.pow_mem (hb i) 2) (hl _)) (E.mul_mem hh (hb _))
    · rw [s.dl]
      exact E.sub_mem (E.mul_mem (E.sub_mem (hl _) E.one_mem) (hb _)) (E.mul_mem hh (hl _))
  | algebraMap x => rw [D.map_algebraMap]; exact E.zero_mem
  | add x y _ _ ih jh => rw [map_add]; exact E.add_mem ih jh
  | inv x hx ih =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact E.mul_mem (E.neg_mem (_root_.pow_mem (E.inv_mem hx) 2)) ih
  | mul x y hx hy ih jh =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact E.add_mem (E.mul_mem hx jh) (E.mul_mem hy ih)

theorem h_mem [CharZero F] (s : Projective D b l h) : h ∈ ratioField b l := by
  let E := ratioField b l
  have hb (i) : b i ∈ E := subset_adjoin ℂ _ (Or.inl ⟨i, rfl⟩)
  have hl (i) : l i ∈ E := subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)
  have he := congrArg D s.trace
  rw [map_sum, map_neg, show (3 : F) = 1+1+1 by norm_num, map_add, map_add,
    D.map_one_eq_zero] at he
  simp only [s.dl, Finset.sum_sub_distrib, ← Finset.mul_sum, s.trace] at he
  have eq : h = -(∑ i, (l i - 1) * b i) / 3 := by
    apply (eq_div_iff (by norm_num : (3 : F) ≠ 0)).mpr
    linear_combination he
  rw [eq]
  apply E.div_mem _ (by
    rw [show (3 : F) = 1+1+1 by norm_num]
    exact E.add_mem (E.add_mem E.one_mem E.one_mem) E.one_mem)
  exact E.neg_mem (E.sum_mem fun i _ => E.mul_mem (E.sub_mem (hl i) E.one_mem) (hb i))

theorem contradiction_of_ratios [CharZero F] (s : Projective D b l h)
    (hdeg : Algebra.trdeg ℂ (ratioField b l) ≤ 1) :
    False := by
  let E := ratioField b l
  have : Finite (Set.range b ∪ Set.range l : Set F) :=
    (Set.finite_range b |>.union (Set.finite_range l)).to_subtype
  have : Algebra.EssFiniteType ℂ E := by unfold E ratioField; infer_instance
  have hb (i) : b i ∈ E := subset_adjoin ℂ _ (Or.inl ⟨i, rfl⟩)
  have hl (i) : l i ∈ E := subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨d, hd⟩ := restrict_deriv E D (s.deriv_stable s.h_mem)
  let B : Fin m → E := fun i => ⟨_, hb i⟩
  let L : Fin m → E := fun i => ⟨_, hl i⟩
  let H : E := ⟨_, s.h_mem⟩
  have hs : Projective d B L H := by
    constructor
    · intro i
      apply E.val.injective
      rw [map_sub, map_add, map_pow, map_mul]
      exact (hd _).trans (s.db i)
    · intro i
      apply E.val.injective
      rw [map_sub, map_mul, map_mul, map_sub, map_one]
      exact (hd _).trans (s.dl i)
    · apply E.val.injective
      rw [map_sum, map_neg, map_ofNat]
      exact s.trace
    · apply E.val.injective
      simp only [map_add, map_mul, map_sum, map_pow, map_one, map_ofNat]
      change 2 * h ^ 2 + (d H : F) = h * (∑ i, b i) + 1 + ∑ i, l i ^ 2
      rw [hd]
      exact s.dh
  exact hs.contradiction hdeg

end Projective
/-- The zero-parameter system arising in the blow-up, over a differential field. -/
structure Homogeneous (D : Derivation ℂ F F) (a l : Fin m → F) (k : F) : Prop where
  da : ∀ i, D (a i) = a i ^ 2 + k * l i
  dl : ∀ i, D (l i) = (l i - k) * a i
  trace : ∑ i, l i = -3 * k
  dd : D (D k) = D k * (∑ i, a i) + k * (k ^ 2 + ∑ i, l i ^ 2)

theorem Homogeneous.projectivize {a l : Fin m → F} {k : F}
    (s : Homogeneous D a l k) (hk : k ≠ 0) :
    Projective (k⁻¹ • D) (fun i => a i / k) (fun i => l i / k) (D k / k ^ 2) := by
  have hs (f : F) : (k⁻¹ • D) f = k⁻¹ * D f := rfl
  constructor
  · intro i
    rw [hs, D.leibniz_div, s.da]
    simp only [smul_eq_mul]
    field_simp
  · intro i
    rw [hs, D.leibniz_div, s.dl]
    simp only [smul_eq_mul]
    field_simp
  · rw [← Finset.sum_div, s.trace, mul_div_cancel_right₀ _ hk]
  · rw [hs, D.leibniz_div, s.dd, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, div_pow,
      ← Finset.sum_div]
    field_simp
    ring

theorem Homogeneous.impossible [CharZero F] {a l : Fin m → F} {k : F}
    (s : Homogeneous D a l k) (hk : k ≠ 0)
    (hd : Algebra.trdeg ℂ (ratioField (fun i => a i / k) (fun i => l i / k)) ≤ 1) :
    False :=
  (s.projectivize hk).contradiction_of_ratios hd

end Biharmonic
