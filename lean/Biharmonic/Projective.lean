-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Inputs.Curves
@[expose] public section
noncomputable section
namespace Biharmonic

/-- Differential equations in projective coordinates, Section 4.2. -/
structure Projective {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
    (D : Derivation ℂ K K) (b l : Fin m → K) (h : K) : Prop where
  db : ∀ i, D (b i) = b i ^ 2 + l i - h * b i
  dl : ∀ i, D (l i) = (l i - 1) * b i - h * l i
  trace : ∑ i, l i = -3
  dh : 2 * h ^ 2 + D h = h * (∑ i, b i) + 1 + ∑ i, l i ^ 2

namespace Projective
open Inputs
variable {K : Type} [Field K] [Algebra ℂ K] {m : ℕ}
  {D : Derivation ℂ K K} {b l : Fin m → K} {h : K}
  (s : Projective D b l h)

include s in
theorem skew (i : Fin m) :
    b i * D (l i) - l i * D (b i) = -(b i ^ 2 + l i ^ 2) := by
  rw [s.db, s.dl]
  ring

include s in
theorem slope_at_zero (p : LaurentData K D) (h0 : p.shift = 0)
    (r : ℕ) (i : Fin m) (hb : p.bound r (b i)) (hl : p.bound r (l i)) :
    p.coeff r (l i) ^ 2 = -(p.coeff r (b i) ^ 2) := by
  have bd := p.diff hb
  have ld := p.diff hl
  have be := p.leading hb
  have le := p.leading hl
  rw [h0, add_zero] at bd ld be le
  have he := congrArg (p.coeff (r+r)) (s.skew i)
  rw [map_sub, p.product hb ld, p.product hl bd, le, be, map_neg, map_add,
    pow_two, pow_two, p.product hb hb, p.product hl hl] at he
  linear_combination he

/-- Lemma 4.3 over any field of characteristic zero. -/
theorem stationary_impossible {F : Type} [Field F] [CharZero F] (u v : Fin m → F) (t : F)
    (hu : ∀ i, u i ^ 2 + v i - t * u i = 0)
    (hv : ∀ i, (v i - 1) * u i - t * v i = 0)
    (hs : ∑ i, v i = -3)
    (ht : 2 * t ^ 2 = t * (∑ i, u i) + 1 + ∑ i, v i ^ 2) : False := by
  classical
  have hid (i : Fin m) : v i ^ 2 + t * u i = v i := by
    linear_combination (v i - 1) * hu i - u i * hv i
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hid i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at he
  have ht2 : t ^ 2 = -1 := by linear_combination (ht + he) / 2
  have hc (i : Fin m) : v i = if u i = 0 then 0 else 2 := by
    split
    · next h => simpa [h] using hu i
    · next h =>
        have ht' : u i = 2 * t := by
          apply mul_left_cancel₀ h
          apply mul_left_cancel₀ h
          linear_combination (u i - t) * hu i - hv i - u i * ht2
        have hui := hu i
        rw [ht'] at hui
        linear_combination hui - 2 * ht2
  simp_rw [hc] at hs
  have hc' : (∑ i : Fin m, if u i = 0 then 0 else (2 : F)) =
      ((Finset.univ.filter fun i => u i ≠ 0).card : F) * 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    simp [ite_not]
  rw [hc'] at hs
  have bad : ((Finset.univ.filter fun i => u i ≠ 0).card : F) * 2 + 3 = 0 := by
    linear_combination hs
  have bad' : (Finset.univ.filter fun i => u i ≠ 0).card * 2 + 3 = 0 := by exact_mod_cast bad
  omega

include s in
theorem some_derivative [CharZero K] : D h ≠ 0 ∨ ∃ i, D (b i) ≠ 0 ∨ D (l i) ≠ 0 := by
  by_contra! hf
  apply stationary_impossible b l h
  · exact fun i => (s.db i).symm.trans (hf.2 i).1
  · exact fun i => (s.dl i).symm.trans (hf.2 i).2
  · exact s.trace
  · simpa [hf.1] using s.dh

/-- A common pole bound with a nonzero highest coefficient if any component has a pole. -/
structure Dominant (p : LaurentData K D) (b l : Fin m → K) (h : K) (r : ℕ) : Prop where
  B : ∀ i, p.bound r (b i)
  L : ∀ i, p.bound r (l i)
  H : p.bound r h
  nz : 0 < r → p.coeff r h ≠ 0 ∨ ∃ i, p.coeff r (b i) ≠ 0 ∨ p.coeff r (l i) ≠ 0

theorem has_dominant (p : LaurentData K D) (b l : Fin m → K) (h : K) :
    ∃ r, Dominant p b l h r := by
  classical
  obtain ⟨r, hb, hn⟩ := p.common
    (insert h (Finset.univ.image b ∪ Finset.univ.image l))
  refine ⟨r, fun i => hb _ (by simp), fun i => hb _ (by simp), hb h (by simp), ?_⟩
  intro hr
  obtain ⟨x, hx, hxne⟩ := hn hr
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact Or.inl hxne
  · exact Or.inr ⟨i, Or.inl hxne⟩
  · exact Or.inr ⟨i, Or.inr hxne⟩

include s in
theorem no_regular_zero (p : LaurentData K D) (hp : p.shift = 0)
    (hr : Dominant p b l h 0) : False := by
  have hD {x : K} (hx : p.bound 0 x) : p.coeff 0 (D x) = 0 := by
    simpa [hp] using p.leading hx
  have mul {x y : K} (hx : p.bound 0 x) (hy : p.bound 0 y) :
      p.coeff 0 (x * y) = p.coeff 0 x * p.coeff 0 y := p.product hx hy
  have sq {x : K} (hx : p.bound 0 x) : p.coeff 0 (x ^ 2) = p.coeff 0 x ^ 2 := by
    rw [pow_two, mul hx hx, pow_two]
  apply stationary_impossible (fun i => p.coeff 0 (b i)) (fun i => p.coeff 0 (l i)) (p.coeff 0 h)
  · intro i
    have hb := hD (hr.B i)
    rw [s.db, map_sub, map_add, sq (hr.B i), mul hr.H (hr.B i)] at hb
    exact hb
  · intro i
    have hl := hD (hr.L i)
    rw [s.dl, sub_mul, one_mul, map_sub, map_sub, mul (hr.L i) (hr.B i), mul hr.H (hr.L i)] at hl
    rw [sub_mul, one_mul]
    exact hl
  · have hh := congrArg (p.coeff 0) s.trace
    rw [map_sum, map_neg, show (3 : K) = 1+1+1 by norm_num, map_add, map_add, p.one] at hh
    norm_num at hh
    exact hh
  · have hh := congrArg (p.coeff 0) s.dh
    rw [two_mul, Finset.mul_sum, map_add, map_add, map_add, map_add, map_sum, map_sum,
      hD hr.H, sq hr.H, p.one] at hh
    simp only [fun i => mul hr.H (hr.B i), fun i => sq (hr.L i), add_zero] at hh
    rw [Finset.mul_sum, two_mul]
    exact hh

variable {p : LaurentData K D} {r : ℕ}

include s in
theorem principal_system (hr : 0 < r) (M : Dominant p b l h r)
    (G : ℂ) (hd : ∀ x, p.bound r x → p.coeff (r+r) (D x) = -G * p.coeff r x) :
    (∀ i, p.coeff r (b i) * (p.coeff r (b i) - (p.coeff r h - G)) = 0) ∧
    2 * p.coeff r h ^ 2 - G * p.coeff r h =
      p.coeff r h * (∑ i, p.coeff r (b i)) + ∑ i, p.coeff r (l i) ^ 2 := by
  have sq {x : K} (hx : p.bound r x) : p.coeff (r+r) (x ^ 2) = p.coeff r x ^ 2 := by
    rw [pow_two, p.product hx hx, pow_two]
  constructor
  · intro i
    have he := hd _ (M.B i)
    rw [s.db, map_sub, map_add, sq (M.B i), p.lower (M.L i) (by omega),
      p.product M.H (M.B i)] at he
    linear_combination he
  · have he := congrArg (p.coeff (r+r)) s.dh
    rw [two_mul, Finset.mul_sum, map_add, map_add, map_add, map_add, map_sum, map_sum,
      hd h M.H, sq M.H, p.lower p.unit (by omega)] at he
    simp only [fun i => p.product M.H (M.B i), fun i => sq (M.L i), add_zero] at he
    rw [Finset.mul_sum, two_mul, sub_eq_add_neg, ← neg_mul]
    exact he

include s in
theorem impossible_excess (hr : 0 < r) (M : Dominant p b l h r)
    (hd : p.shift < r) (ht : ∀ i, p.coeff r (l i) ^ 2 = -(p.coeff r (b i) ^ 2)) :
    False := by
  have hd' (x : K) (hx : p.bound r x) : p.coeff (r+r) (D x) = -(0 : ℂ) * p.coeff r x := by
    rw [p.lower (p.diff hx) (by omega), neg_zero, zero_mul]
  obtain ⟨hb, hh⟩ := s.principal_system hr M 0 hd'
  have he (i) : p.coeff r h * p.coeff r (b i) + p.coeff r (l i) ^ 2 = 0 := by
    rw [ht i]
    linear_combination -(hb i)
  have hz : p.coeff r h = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hh
    simp [he] at hh
    simpa using hh
  have ha (i) : p.coeff r (b i) = 0 := by
    simpa [hz] using hb i
  have hv (i) : p.coeff r (l i) = 0 := by
    simpa [ha] using ht i
  simpa [hz, ha, hv] using M.nz hr

include s in
/-- At a zero, the skew identity forces the slope condition on the principal coefficients. -/
theorem no_zero (p : LaurentData K D) : 0 < p.shift := by
  by_contra! hshift
  have hp := Nat.eq_zero_of_le_zero hshift
  obtain ⟨r, M⟩ := has_dominant p b l h
  by_cases hr : r = 0
  · subst r
    exact s.no_regular_zero p hp M
  · exact s.impossible_excess (by omega) M (by omega)
      (fun i => s.slope_at_zero p hp r i (M.B i) (M.L i))

include s in
/-- A nonconstant eigenfunction of the vector field has a pole, which forces a zero
of the field, contradicting the preceding local calculation. -/
theorem no_eigenfunction (C : CurveData K D) (f : K) (a : ℂ)
    (hf : D f ≠ 0) (he : D f = a • f) : False := by
  obtain ⟨x, hx⟩ := C.pole f hf
  let P := C.localData x
  obtain ⟨n, hn, hb, hne⟩ := P.hasOrder f hx
  have hs := s.no_zero P
  have hz := P.lower hb (show n < n + P.shift by omega)
  have hd := P.leading hb
  rw [he, map_smul, hz, smul_zero] at hd
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
    (P.nonzero hs)) hne) hd.symm

include s in
/-- The ratio of the two null coordinates is an eigenfunction whenever both are
nonzero. Consequently every index is null or constant. -/
theorem all_null [CharZero K] (C : CurveData K D) (i : Fin m) :
    l i ^ 2 = -(b i ^ 2) := by
  let j := algebraMap ℂ K Complex.I
  have hj : j ^ 2 = -1 := by
    dsimp [j]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have dj : D j = 0 := D.map_algebraMap Complex.I
  let u := b i - j * l i
  let v := b i + j * l i
  have hp : u * v = b i ^ 2 + l i ^ 2 := by
    dsimp [u, v]
    linear_combination -(l i ^ 2) * hj
  by_contra bad
  have huv : u * v ≠ 0 := by
    rw [hp, add_comm]
    exact fun h0 => bad (eq_neg_of_add_eq_zero_left h0)
  have hu := left_ne_zero_of_mul huv
  have hv := right_ne_zero_of_mul huv
  have hm : D (u / v) = (2 * Complex.I) • (u / v) := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      map_mul, map_ofNat]
    change v⁻¹ ^ 2 * (v * D u - u * D v) = 2 * j * (u / v)
    have he : v * D u - u * D v = 2 * j * (u * v) := by
      rw [hp]
      unfold u v
      rw [map_sub, map_add, D.leibniz, dj, smul_zero, add_zero, smul_eq_mul]
      linear_combination -(2 * j) * s.skew i
    rw [he]
    field_simp
  apply s.no_eigenfunction C (u / v) (2 * Complex.I) _ hm
  rw [hm]
  exact smul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (div_ne_zero hu hv)

include s in
theorem shift_le (hr : 0 < r) (M : Dominant p b l h r) : p.shift ≤ r := by
  by_contra! hx
  have zero {x y : K} (h1 : p.bound r x) (h2 : p.bound r y) :
      p.coeff (r + p.shift) (x*y) = 0 := p.lower (p.mul h1 h2) (by omega)
  have sq {x : K} (h1 : p.bound r x) :
      p.coeff (r + p.shift) (x ^ 2) = 0 := by rw [pow_two, zero h1 h1]
  have dz {x : K} (h1 : p.bound r x) (h2 : p.coeff (r + p.shift) (D x) = 0) :
      p.coeff r x = 0 := by
    rw [p.leading h1] at h2
    exact (mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hr.ne')) (p.nonzero (by omega)))
  have hb (i) : p.coeff r (b i) = 0 := by
    apply dz (M.B i)
    rw [s.db, map_sub, map_add, sq (M.B i), zero M.H (M.B i), p.lower (M.L i) (by omega)]
    simp
  have hl (i) : p.coeff r (l i) = 0 := by
    apply dz (M.L i)
    rw [s.dl, sub_mul, one_mul, map_sub, map_sub, zero (M.L i) (M.B i),
      zero M.H (M.L i), p.lower (M.B i) (by omega)]
    simp
  have hh : p.coeff r h = 0 := by
    apply dz M.H
    have he := congrArg (p.coeff (r + p.shift)) s.dh
    rw [two_mul, Finset.mul_sum, map_add, map_add, map_add, map_add, map_sum, map_sum,
      sq M.H, p.lower p.unit (by omega)] at he
    simpa [fun i => zero M.H (M.B i), fun i => sq (M.L i)] using he
  simpa [hb, hl, hh] using M.nz hr

include s in
theorem shift_eq [CharZero K] (C : CurveData K D) (hr : 0 < r)
    (M : Dominant p b l h r) : p.shift = r := by
  apply le_antisymm (s.shift_le hr M)
  by_contra! hh
  apply s.impossible_excess hr M hh
  intro i
  have he := congrArg (p.coeff (r+r)) (s.all_null C i)
  rw [pow_two, map_neg, pow_two, p.product (M.L i) (M.L i),
    p.product (M.B i) (M.B i)] at he
  simpa only [pow_two] using he

end Projective
end Biharmonic
