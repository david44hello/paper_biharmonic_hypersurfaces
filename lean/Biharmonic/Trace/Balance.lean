-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Trace.Fractions
public import Biharmonic.Trace.Local

@[expose] public section
noncomputable section
namespace Biharmonic.Rational
open Laurent IntermediateField

variable {F : Type} [Field F] [Algebra ℂ F] {g x y : F}

def res (e : F →ₐ[ℂ] LS) (g x : F) : ℂ := (e x * der (e g)).coeff (-1)

theorem res_add (e : F →ₐ[ℂ] LS) (g x y : F) :
    res e g (x+y) = res e g x + res e g y := by
  simp [res, add_mul]

theorem res_scale (e : F →ₐ[ℂ] LS) (g x : F) (c : ℂ) :
    res e g (algebraMap ℂ F c * x) = c * res e g x := by
  unfold res
  rw [map_mul, e.commutes, mul_assoc, coeff_scalar_mul]

theorem res_poly (e : F →ₐ[ℂ] LS) (g : F) (n : ℕ) : res e g (g^n) = 0 := by
  rw [res, map_pow, res_pow]

theorem deriv_shift (z : LS) (b : ℂ) : der (z - algebraMap ℂ LS b) = der z := by
  rw [algebraMap_eq, der, map_sub, show LaurentSeries.derivative ℂ (HahnSeries.C b) = 0 from
    der_const b, sub_zero]

theorem res_neg_power (e : F →ₐ[ℂ] LS) (hg : Transcendental ℂ g) (a : ℂ) (n : ℕ) :
    res e g ((g - algebraMap ℂ F a)⁻¹ ^ (n+1+1)) = 0 := by
  have hn := (map_ne_zero e).mpr (sub_const_ne hg a)
  rw [map_sub, e.commutes] at hn
  rw [res, map_pow, map_inv₀, map_sub, e.commutes, ← deriv_shift (e g) a, res_pole hn]

theorem res_simple (e : F →ₐ[ℂ] LS) (hg : Transcendental ℂ g) (a : ℂ) :
    res e g ((g - algebraMap ℂ F a)⁻¹) = ((e g - algebraMap ℂ LS a).order : ℂ) := by
  have hn := (map_ne_zero e).mpr (sub_const_ne hg a)
  rw [map_sub, e.commutes] at hn
  rw [res, map_inv₀, map_sub, e.commutes, ← deriv_shift (e g) a, res_log hn]

variable (e : ℂ → F →ₐ[ℂ] LS) (inf : F →ₐ[ℂ] LS)

def balance (g x : F) : Prop :=
  ∃ S : Finset ℂ, ∀ T : Finset ℂ, S ⊆ T →
    ∑ a ∈ T, res (e a) g x / ((e a g - algebraMap ℂ LS a).order : ℂ) =
      res inf g x / ((inf g).order : ℂ)

theorem balance_add (hx : balance e inf g x) (hy : balance e inf g y) :
    balance e inf g (x+y) := by
  classical
  obtain ⟨S, hs⟩ := hx
  obtain ⟨U, hu⟩ := hy
  refine ⟨S ∪ U, fun T hT => ?_⟩
  simp only [res_add, add_div, Finset.sum_add_distrib, hs T (Finset.subset_union_left.trans hT),
    hu T (Finset.subset_union_right.trans hT)]

theorem balance_scale (hx : balance e inf g x) (c : ℂ) :
    balance e inf g (algebraMap ℂ F c * x) := by
  obtain ⟨S, hs⟩ := hx
  refine ⟨S, fun T hT => ?_⟩
  simp only [res_scale, mul_div_assoc, ← Finset.mul_sum, hs T hT]

variable (hg : Transcendental ℂ g)
  (hf : ∀ a, 0 < (e a g - algebraMap ℂ LS a).order)
  (hi : (inf g).order < 0)

include hg hf hi in
theorem balance_simple (b : ℂ) : balance e inf g ((g - algebraMap ℂ F b)⁻¹) := by
  classical
  refine ⟨{b}, fun T hT => ?_⟩
  have hb : b ∈ T := hT (Finset.mem_singleton_self b)
  simp only [res_simple _ hg, order_pole_sub _ hi]
  rw [Finset.sum_eq_single_of_mem b hb]
  · rw [div_self (Int.cast_ne_zero.mpr (hf b).ne'), div_self (Int.cast_ne_zero.mpr hi.ne)]
  · intro a _ hab
    rw [order_regular_sub (hf a) hab, Int.cast_zero, zero_div]

include hg hf hi in
/-- The residue theorem on the projective line. The signed order at infinity is
negative, so the equality is the vanishing of the sum with positive local weights. -/
theorem balance_of_rational (hx : x ∈ ℂ⟮g⟯) : balance e inf g x := by
  have hp := fractions hg hx
  clear hx
  induction hp with
  | poly n => exact ⟨∅, fun T _ => by simp [res_poly]⟩
  | pole b n =>
    cases n with
    | zero => simpa only [zero_add, pow_one] using balance_simple e inf hg hf hi b
    | succ n => exact ⟨∅, fun T _ => by simp only [res_neg_power _ hg, zero_div, Finset.sum_const_zero]⟩
  | add _ _ ih jh => exact balance_add e inf ih jh
  | scale c _ ih => exact balance_scale e inf ih _

include hg hf hi in
theorem impossible (hx : x ∈ ℂ⟮g⟯)
    (hf' : ∀ a, 0 ≤ (res (e a) g x).re) (hi' : 0 < (res inf g x).re) : False := by
  obtain ⟨T, ht⟩ := balance_of_rational e inf hg hf hi hx
  have h := congrArg Complex.re (ht T (by rfl))
  rw [Complex.re_sum, ← Complex.ofReal_intCast, Complex.div_ofReal_re] at h
  have hneg := div_neg_of_pos_of_neg hi' (show ((inf g).order : ℝ) < 0 by exact_mod_cast hi)
  apply (not_le.mpr hneg)
  rw [← h]
  apply Finset.sum_nonneg
  intro a _
  rw [← Complex.ofReal_intCast, Complex.div_ofReal_re]
  exact div_nonneg (hf' a) (by exact_mod_cast (hf a).le)

end Biharmonic.Rational
