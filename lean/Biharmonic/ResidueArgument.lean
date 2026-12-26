-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Projective
public import Biharmonic.CurveBridge
@[expose] public section
noncomputable section
open Finset
namespace Biharmonic.Projective

private theorem positive_root (μ : ℕ) (x : ℂ) (h0 : x ≠ 0)
    (he : 2 * x ^ 2 - x = (μ : ℂ) * (x - 1)) : 0 < x.re := by
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at him hre
  have hμ : 0 ≤ (μ : ℝ) := Nat.cast_nonneg μ
  by_cases hi : x.im = 0
  · rw [hi] at hre
    have hn : x.re ≠ 0 := fun hz => h0 (Complex.ext hz hi)
    by_contra! hx
    have hneg := lt_of_le_of_ne hx hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ hx]
  · have hp : (4 * x.re - 1 - (μ : ℝ)) * x.im = 0 := by
      linear_combination him
    linarith [(mul_eq_zero.mp hp).resolve_right hi]

/-- Local coefficient equation in the case of null indices. -/
theorem principal_positive {m : ℕ} (b l : Fin m → ℂ) (h G : ℂ)
    (hg : G ≠ 0) (hb : ∀ i, b i * (b i - (h - G)) = 0)
    (hl : ∀ i, l i ^ 2 = -(b i ^ 2))
    (he : 2 * h ^ 2 - G * h = h * (∑ i, b i) + ∑ i, l i ^ 2)
    (hn : h ≠ 0 ∨ ∃ i, b i ≠ 0 ∨ l i ≠ 0) : 0 < (h/G).re := by
  classical
  let T := univ.filter (fun i => b i ≠ 0)
  have hsum : (∑ i, b i) = (T.card : ℂ) * (h-G) := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : b i = 0
    · simp [hi]
    · rw [ite_eq_left hi]
      exact sub_eq_zero.mp ((mul_eq_zero.mp (hb i)).resolve_left hi)
  have hsum' : h * (∑ i, b i) + (∑ i, l i ^ 2) = G * ∑ i, b i := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hl i]
    linear_combination -(hb i)
  rw [hsum', hsum] at he
  have hnz : h ≠ 0 := by
    intro hz
    have hT : (T.card : ℂ) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hg)
      rw [hz] at he
      linear_combination he
    have hempty : T = ∅ := card_eq_zero.mp (by exact_mod_cast hT)
    have hz' (i : Fin m) : b i = 0 := by
      by_contra hi
      have hi' : i ∈ T := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [hempty] at hi'
    have hz'' (i : Fin m) : l i = 0 := by simpa [hz'] using hl i
    simp [hz, hz', hz''] at hn
  apply positive_root T.card _ (div_ne_zero hnz hg)
  field_simp
  linear_combination he

open Biharmonic.Inputs
variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K] {m : ℕ}
  {D : Derivation ℂ K K} {b l : Fin m → K} {h : K}
  (s : Projective D b l h)

include s in
theorem res_positive (C : CurveData K D) (p : LaurentData K D) {r : ℕ}
    (M : Dominant p b l h r) (hr : 0 < r) : 0 < (p.residue h).re := by
  have hsh := s.shift_eq C hr M
  have hg : p.γ ≠ 0 := p.nonzero (s.no_zero p)
  have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hd (x : K) (hx : p.bound r x) :
      p.coeff (r + r) (D x) = -((r : ℂ) * p.γ) * p.coeff r x := by
    simpa only [hsh, neg_mul] using p.leading hx
  obtain ⟨hb, he⟩ := s.principal_system hr M _ hd
  have ht (i) : p.coeff r (l i) ^ 2 = -(p.coeff r (b i) ^ 2) := by
    rw [pow_two, ← p.product (M.L i) (M.L i), ← pow_two, s.all_null C i,
      map_neg, pow_two, p.product (M.B i) (M.B i), pow_two]
  have hp := principal_positive (fun i => p.coeff r (b i)) (fun i => p.coeff r (l i))
    (p.coeff r h) ((r : ℂ) * p.γ) (mul_ne_zero hn hg) hb ht he (M.nz hr)
  have hbound : p.bound p.shift h := hsh.symm ▸ M.H
  rw [p.res_eq hbound (s.no_zero p), hsh]
  have hmul : p.coeff r h / p.γ = (r : ℂ) * (p.coeff r h / ((r : ℂ) * p.γ)) := by
    field_simp
  rw [hmul, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.natCast_re]
  exact mul_pos (by exact_mod_cast hr) hp

include s in
theorem residue_or_zero (C : CurveData K D) (p : LaurentData K D) :
    (p.residue h = 0 ∧ p.bound 0 h ∧ ∀ i, p.bound 0 (b i) ∧ p.bound 0 (l i)) ∨
    0 < (p.residue h).re := by
  obtain ⟨r, M⟩ := has_dominant p b l h
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    exact Or.inl ⟨p.res_lt M.H (s.no_zero p), M.H, fun i => ⟨M.B i, M.L i⟩⟩
  · exact Or.inr (s.res_positive C p M hr)

include s in
/-- Choose a moving component for the projection to the projective line. -/
theorem moving_coordinate :
    ∃ g : K, D g ≠ 0 ∧ (g = h ∨ ∃ i, g = b i ∨ g = l i) := by
  rcases s.some_derivative with hh | ⟨i, hi | hi⟩
  · exact ⟨_, hh, Or.inl rfl⟩
  · exact ⟨_, hi, Or.inr ⟨i, Or.inl rfl⟩⟩
  · exact ⟨_, hi, Or.inr ⟨i, Or.inr rfl⟩⟩

include s in
/-- Sections 4.2–4.4. In transcendence degree at most one, the projective
equations would give a differential with nonnegative real part of every residue,
strictly positive above infinity for the chosen projection. The field trace and
the residue theorem on the projective line rule this out. -/
theorem contradiction [Algebra.EssFiniteType ℂ K] (hdeg : Algebra.trdeg ℂ K ≤ 1) : False := by
  obtain ⟨g, hg, hcomp⟩ := s.moving_coordinate
  apply Rational.trace_impossible (f := h / D g) laurent_places hdeg
    (Laurent.transcendental_of_ne D hg)
  intro e
  rw [← curve_residue hdeg D hg]
  let C := curveData hdeg D hg
  rcases s.residue_or_zero C (C.localData e) with ⟨he, hh, hi⟩ | hpos
  · refine ⟨by rw [he]; simp, fun hp => False.elim (pole_unbounded hp ?_)⟩
    have hb : (C.localData e).bound 0 g := by
      rcases hcomp with eq | ⟨i, eq | eq⟩
      · exact eq.symm ▸ hh
      · exact eq.symm ▸ (hi i).1
      · exact eq.symm ▸ (hi i).2
    exact hb
  · exact ⟨hpos.le, fun _ => hpos⟩

end Biharmonic.Projective
