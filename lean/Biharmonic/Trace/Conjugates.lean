-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Trace.Balance

@[expose] public section
noncomputable section
open IntermediateField
namespace Biharmonic.Rational
open Laurent

/-- One local expansion over zero for each choice of transcendental coordinate. -/
def Places : Prop :=
  ∀ {F : Type} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F]
    (g : F), Transcendental ℂ g → (∀ x : F, IsAlgebraic (Algebra.adjoin ℂ {g}) x) →
    ∃ e : F →ₐ[ℂ] LS, 0 < (e g).order

variable {F : Type} [Field F] [Algebra ℂ F] {g f : F}

theorem basis_of_transcendental (hd : Algebra.trdeg ℂ F ≤ 1) (hg : Transcendental ℂ g) :
    IsTranscendenceBasis ℂ (fun _ : Unit => g) :=
  (algebraicIndependent_unique_type_iff.mpr hg).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simpa using hd)

theorem finite_extension [Algebra.EssFiniteType ℂ F] (hd : Algebra.trdeg ℂ F ≤ 1)
    (hg : Transcendental ℂ g) : FiniteDimensional ℂ⟮g⟯ F := by
  have h := (basis_of_transcendental hd hg).isAlgebraic_field
  rw [Set.range_const] at h
  have : Algebra.EssFiniteType ℂ⟮g⟯ F := .of_comp ℂ _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem zero_place [Algebra.EssFiniteType ℂ F] (P : Places) (hd : Algebra.trdeg ℂ F ≤ 1)
    (hg : Transcendental ℂ g) : ∃ e : F →ₐ[ℂ] LS, 0 < (e g).order := by
  have h := (basis_of_transcendental hd hg).isAlgebraic
  rw [Set.range_const] at h
  exact P g hg h.isAlgebraic

theorem inf_place [Algebra.EssFiniteType ℂ F] (P : Places) (hd : Algebra.trdeg ℂ F ≤ 1)
    (hg : Transcendental ℂ g) : ∃ e : F →ₐ[ℂ] LS, (e g).order < 0 := by
  have hv : Transcendental ℂ g⁻¹ := fun h => hg (by simpa using h.inv)
  obtain ⟨e, he⟩ := zero_place P hd hv
  have hn : e g ≠ 0 := (map_ne_zero e).mpr (fun h => hg (by rw [h]; exact isAlgebraic_zero))
  have ho := HahnSeries.order_mul hn (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn, HahnSeries.order_one] at ho
  rw [map_inv₀] at he
  exact ⟨e, by omega⟩

theorem finite_place [Algebra.EssFiniteType ℂ F] (P : Places) (hd : Algebra.trdeg ℂ F ≤ 1)
    (hg : Transcendental ℂ g) (a : ℂ) :
    ∃ e : F →ₐ[ℂ] LS, 0 < (e g - algebraMap ℂ LS a).order := by
  have hv : Transcendental ℂ (g - algebraMap ℂ F a) :=
    fun h => hg (by simpa using h.add (isAlgebraic_algebraMap (R := ℂ) (A := F) a))
  obtain ⟨e, he⟩ := zero_place P hd hv
  rw [map_sub, e.commutes] at he
  exact ⟨e, he⟩

/-- It suffices to rule out nonnegative residues everywhere with positive residues
at all poles of one transcendental coordinate. -/
def PositiveAtPoles (g f : F) : Prop :=
  ∀ e : F →ₐ[ℂ] LS, 0 ≤ (res e g f).re ∧ ((e g).order < 0 → 0 < (res e g f).re)

theorem rational_impossible [Algebra.EssFiniteType ℂ F] (P : Places)
    (hd : Algebra.trdeg ℂ F ≤ 1) (hg : Transcendental ℂ g)
    (hf : f ∈ ℂ⟮g⟯) (h : PositiveAtPoles g f) : False := by
  choose e he using finite_place P hd hg
  obtain ⟨inf, hi⟩ := inf_place P hd hg
  exact impossible e inf hg he hi hf (fun a => (h _).1) ((h inf).2 hi)

section Extension
variable {N : Type} [Field N] [Algebra ℂ N] (i : F →ₐ[ℂ] N)

theorem rational_map {x : F} (hx : x ∈ ℂ⟮g⟯) : i x ∈ ℂ⟮i g⟯ := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff ℂ x).mp hx
  apply (mem_adjoin_simple_iff ℂ _).mpr
  exact ⟨p, q, by rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, map_div₀]⟩

theorem positive_sum {ι : Type} [Fintype ι] [Nonempty ι] (σ : ι → F →ₐ[ℂ] N)
    (z : N) (hσ : ∀ j, σ j g = z) (h : PositiveAtPoles g f) :
    PositiveAtPoles z (∑ j, σ j f) := by
  intro e
  have he : res e z (∑ j, σ j f) = ∑ j, res (e.comp (σ j)) g f := by
    unfold res
    rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
    simp only [AlgHom.comp_apply, hσ]
  rw [he, Complex.re_sum]
  exact ⟨Finset.sum_nonneg fun j _ => (h _).1, fun hz =>
    Finset.sum_pos (fun j _ => (h (e.comp (σ j))).2 (by simpa only [AlgHom.comp_apply, hσ]))
      Finset.univ_nonempty⟩

variable {E : Type} [Field E] [Algebra ℂ E] [Algebra E F] [IsScalarTower ℂ E F]
  [Algebra E N] [IsScalarTower ℂ E N] [FiniteDimensional E N] [IsGalois E N]

theorem in_galois_extension (j : F →ₐ[E] N) (u : E)
    (hr : ∀ y : E, algebraMap E F y ∈ ℂ⟮algebraMap E F u⟯)
    (h : PositiveAtPoles (algebraMap E F u) f) :
    ∃ x : N, x ∈ ℂ⟮algebraMap E N u⟯ ∧ PositiveAtPoles (algebraMap E N u) x := by
  let σ (t : N ≃ₐ[E] N) := (t.toAlgHom.comp j).restrictScalars ℂ
  have ht (t : N ≃ₐ[E] N) : σ t (algebraMap E F u) = algebraMap E N u :=
    (t.toAlgHom.comp j).commutes u
  refine ⟨∑ t, σ t f, ?_, positive_sum σ _ ht h⟩
  change (∑ t : N ≃ₐ[E] N, t (j f)) ∈ ℂ⟮algebraMap E N u⟯
  rw [← trace_eq_sum_automorphisms]
  have hy := rational_map (j.restrictScalars ℂ) (hr (Algebra.trace E N (j f)))
  change j (algebraMap E F (Algebra.trace E N (j f))) ∈ ℂ⟮j (algebraMap E F u)⟯ at hy
  rwa [j.commutes, j.commutes] at hy

theorem pass_to_normal_closure [FiniteDimensional E F] [Algebra.EssFiniteType ℂ E]
    (P : Places) (hd : Algebra.trdeg ℂ F ≤ 1) (u : E)
    (hu : Transcendental ℂ (algebraMap E F u))
    (hr : ∀ y : E, algebraMap E F y ∈ ℂ⟮algebraMap E F u⟯)
    (h : PositiveAtPoles (algebraMap E F u) f) : False := by
  let L := normalClosure E F (AlgebraicClosure E)
  let j : F →ₐ[E] L := (normalClosure.algHomEquiv E F (AlgebraicClosure E)).symm
    (IsAlgClosed.lift : F →ₐ[E] AlgebraicClosure E)
  have : CharZero E := ⟨fun m n h => by
    have he : (m : ℂ) = n := (algebraMap ℂ E).injective (by simpa using h)
    exact_mod_cast he⟩
  have : IsGalois E L := IsGalois.mk
  have : Algebra.EssFiniteType ℂ L := .comp ℂ E L
  have hd' : Algebra.trdeg ℂ L ≤ 1 := by
    rw [← trdeg_add_eq ℂ E, trdeg_eq_zero (R := E), add_zero] at hd ⊢
    exact hd
  have hu' : Transcendental ℂ (algebraMap E L u) := by
    intro he
    apply hu
    apply (isAlgebraic_algHom_iff (j.restrictScalars ℂ) j.injective).mp
    change IsAlgebraic ℂ (j (algebraMap E F u))
    rwa [j.commutes]
  obtain ⟨x, hx, hp⟩ := in_galois_extension j u hr h
  exact rational_impossible P hd' hu' hx hp

end Extension

/-- Push the differential down to the rational function field. Work in the
normal closure, where every conjugate can be expanded in the same parameter. -/
theorem trace_impossible [Algebra.EssFiniteType ℂ F] (P : Places)
    (hd : Algebra.trdeg ℂ F ≤ 1) (hg : Transcendental ℂ g) (h : PositiveAtPoles g f) : False := by
  have : FiniteDimensional ℂ⟮g⟯ F := finite_extension hd hg
  let u : ℂ⟮g⟯ := ⟨g, mem_adjoin_simple_self ℂ g⟩
  exact pass_to_normal_closure (F := F) (f := f) P hd u hg (fun y => y.property) h

end Biharmonic.Rational
