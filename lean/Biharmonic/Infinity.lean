-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Dimension
public import Biharmonic.QuotientField
@[expose] public section
noncomputable section
open Cardinal Algebra Set MvPolynomial
namespace Biharmonic
variable {m : ℕ} {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]

abbrev Direction (m : ℕ) := Option (Fin m ⊕ Fin m)

/-- Coordinates on the chart in which the linear functional k is normalized to 1.
The first entry vanishes at infinity. -/
def chartPoint (u k : F) (a l : Fin m → F) : Direction m → F
  | none => u / k
  | some (.inl i) => a i / k
  | some (.inr i) => l i / k

theorem field_mono (A B : IntermediateField ℂ F) (h : A ≤ B) :
    trdeg ℂ A ≤ trdeg ℂ B :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

theorem infinity_field (k : F) (a l : Fin m → F) :
    IntermediateField.adjoin ℂ (range (chartPoint 0 k a l)) =
    ratioField (fun i => a i/k) (fun i => l i/k) := by
  unfold ratioField
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_ | (i | i), rfl⟩
    · rw [chartPoint, zero_div]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨some (.inl i), rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (.inr i), rfl⟩

theorem chart_subfield (k : F) (a l : Fin m → F) (hk : k ∈ ratioField a l) :
    IntermediateField.adjoin ℂ (range (chartPoint 1 k a l)) ≤ ratioField a l := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨_ | (i | i), rfl⟩
  · exact div_mem (one_mem _) hk
  · exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) hk
  · exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)) hk

/-- Equation (4.2) from specialization of polynomial relations. The new equation
is the vanishing of the first coordinate. -/
theorem degree_at_infinity (k : F) (a l : Fin m → F) (K : E) (A L : Fin m → E)
    (hk : k ≠ 0) (hmem : k ∈ ratioField a l)
    (hd : trdeg ℂ (ratioField a l) ≤ 2)
    (hs : ∀ P : MvPolynomial (Direction m) ℂ,
      aeval (chartPoint 1 k a l) P = 0 → aeval (chartPoint 0 K A L) P = 0) :
    trdeg ℂ (ratioField (fun i => A i/K) (fun i => L i/K)) ≤ 1 := by
  have he := (field_mono _ _ (chart_subfield k a l hmem)).trans hd
  have hlt := degree_drop _ _ hs ⟨X none, by simp [chartPoint, hk], by simp [chartPoint]⟩
    (he.trans_lt (by simp))
  rw [infinity_field] at hlt
  have hd' := hlt.trans_le he
  have h2 : (1 : Cardinal) + 1 = 2 := by norm_num
  rw [← h2] at hd'
  simpa only [Nat.cast_one] using (Cardinal.lt_natCast_add_one_iff (n := 1)).mp (by simpa only [Nat.cast_one] using hd')

end Biharmonic
