-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section

/-!
# Section 5.3, part 1: the stable Euler operator with constant forcing

For `μ = |J| ≥ 1`, the function `U = r K` satisfies
`2 (θ - τ₁) (θ - τ₂) U = r (2 r² K'' + (μ + 6) r K' + (μ + 3) K)` with `θ = r d/dr`, where
`τ₁ + τ₂ = -μ/2` and `τ₁ τ₂ = 1/2`. Both roots have negative real part (this is the statement that
both exponents of (5.7) have real part less than `-1`). So a sup bound of the right side on `(0, r]`
gives a sup bound of `r K` on `(0, r]`, as soon as `r K` and `r² K'` are bounded there.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Biharmonic.Bounded

/-- If `f` is bounded on `(0, r₁]`, `σ.re < 0` and `‖x f'(x) - σ f(x)‖ ≤ C` on `(0, r₁]`, then
`‖f‖ ≤ C / (-σ.re)` on `(0, r₁]`. -/
lemma norm_le_of_stable_first_order
    {r₁ M C : ℝ} {f f' : ℝ → ℂ} {σ : ℂ} (hσ : σ.re < 0)
    (hderiv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt f (f' x) x)
    (hbdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖f x‖ ≤ M)
    (hode : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * f' x - σ * f x‖ ≤ C) :
    ∀ r ∈ Ioc (0 : ℝ) r₁, ‖f r‖ ≤ C / (-σ.re) := by
  intro r hr
  let p : ℝ := -σ.re
  have hp : 0 < p := by dsimp [p]; linarith
  let E : ℝ → ℂ := fun x => Complex.exp ((-σ) * (Real.log x : ℂ))
  let h : ℝ → ℂ := fun x => E x * f x
  let h' : ℝ → ℂ := fun x => (E x / (x : ℂ)) * ((x : ℂ) * f' x - σ * f x)
  let B : ℝ → ℝ := fun x => (C / p) * x ^ p
  have hEnorm : ∀ x : ℝ, 0 < x → ‖E x‖ = x ^ p := by
    intro x hx
    dsimp [E, p]
    rw [Complex.norm_exp]
    have hre : ((-σ) * (Real.log x : ℂ)).re = (-σ.re) * Real.log x := by
      simp
    rw [hre, Real.rpow_def_of_pos hx, mul_comm]
  have hh_deriv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt h (h' x) x := by
    intro x hx
    have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
      (Real.hasDerivAt_log hx.1.ne').ofReal_comp
    have hE : HasDerivAt E (E x * ((-σ) * ((x⁻¹ : ℝ) : ℂ))) x := by
      have hmul : HasDerivAt (fun y : ℝ => (-σ) * (Real.log y : ℂ))
          ((-σ) * ((x⁻¹ : ℝ) : ℂ)) x := hlog.const_mul (-σ)
      exact hmul.cexp
    have hh := hE.mul (hderiv x hx)
    convert hh using 1
    dsimp [h']
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    push_cast
    field_simp [hx0]
    ring
  have hh'_bdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖h' x‖ ≤ C * x ^ (p - 1) := by
    intro x hx
    dsimp [h']
    rw [norm_mul, norm_div, hEnorm x hx.1, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
      Real.rpow_sub_one hx.1.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right (hode x hx)
      (div_nonneg (Real.rpow_nonneg hx.1.le p) hx.1.le)
  have hB_deriv : ∀ x : ℝ, 0 < x → HasDerivAt B (C * x ^ (p - 1)) x := by
    intro x hx
    have hrp : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hBm := hrp.const_mul (C / p)
    convert hBm using 1
    field_simp [hp.ne']
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖h r‖ ≤ ‖h a‖ + B r - B a := by
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)] with a ha
    have hsub : Icc a r ⊆ Ioc (0 : ℝ) r₁ := fun x hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, hx.2.trans hr.2⟩
    let Ba : ℝ → ℝ := fun x => ‖h a‖ + B x - B a
    have hBa_cont : ContinuousOn Ba (Icc a r) := by
      refine ContinuousOn.sub (continuousOn_const.add ?_) continuousOn_const
      exact fun x hx => (hB_deriv x (hsub hx).1).continuousAt.continuousWithinAt
    have hBa_deriv : ∀ x ∈ Ico a r, HasDerivWithinAt Ba (C * x ^ (p - 1)) (Ici x) x := by
      intro x hx
      have hd : HasDerivAt Ba (0 + C * x ^ (p - 1) - 0) x := by
        dsimp [Ba]
        exact ((hasDerivAt_const x ‖h a‖).add (hB_deriv x (hsub ⟨hx.1, hx.2.le⟩).1)).sub
          (hasDerivAt_const x (B a))
      rw [zero_add, sub_zero] at hd
      exact hd.hasDerivWithinAt
    have hh_cont : ContinuousOn h (Icc a r) :=
      fun x hx => (hh_deriv x (hsub hx)).continuousAt.continuousWithinAt
    have hh_dright : ∀ x ∈ Ico a r, HasDerivWithinAt h (h' x) (Ici x) x :=
      fun x hx => (hh_deriv x (hsub ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt
    have hha : ‖h a‖ ≤ Ba a := by dsimp [Ba]; linarith
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      hh_cont hh_dright hha hBa_cont hBa_deriv
      (fun x hx => hh'_bdd x (hsub ⟨hx.1, hx.2.le⟩)) ⟨ha.2.le, le_rfl⟩
  have hrpow_lim : Tendsto (fun a : ℝ => a ^ p) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun a : ℝ => a ^ p) 0 :=
      Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hha_lim : Tendsto (fun a : ℝ => ‖h a‖) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' ?_ (by simpa using hrpow_lim.const_mul M)
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)] with a ha
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [h]
    rw [norm_mul, hEnorm a ha.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd a ⟨ha.1, ha.2.le.trans hr.2⟩)
      (Real.rpow_nonneg ha.1.le p)
  have hBa_lim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    dsimp [B]
    simpa using hrpow_lim.const_mul (C / p)
  have hrhs_lim : Tendsto (fun a : ℝ => ‖h a‖ + B r - B a) (𝓝[>] (0 : ℝ)) (𝓝 (B r)) := by
    simpa using (hha_lim.add tendsto_const_nhds).sub hBa_lim
  have hle : ‖h r‖ ≤ B r := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hev
  dsimp [h, B] at hle
  rw [norm_mul, hEnorm r hr.1, mul_comm] at hle
  exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hr.1 p)

/-- A root of `τ² + a τ + 1/2` with real `a > 0` has negative real part. -/
lemma re_neg_of_quadratic {a : ℝ} (ha : 0 < a) {τ : ℂ}
    (h : τ ^ 2 + (a : ℂ) * τ + 1 / 2 = 0) : τ.re < 0 := by
  by_contra hcon
  have hx : 0 ≤ τ.re := not_lt.mp hcon
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [pow_two] at him hre
  have hy : τ.im = 0 := by
    have h1 : τ.im * (2 * τ.re + a) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · linarith
  rw [hy] at hre
  nlinarith [mul_nonneg hx hx, mul_nonneg ha.le hx]

/-- The two exponents of `r K`: both have negative real part when `μ ≥ 1`. -/
lemma exists_stable_roots {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ τ₁ τ₂ : ℂ, τ₁.re < 0 ∧ τ₂.re < 0 ∧
      τ₁ + τ₂ = -((μ : ℂ) / 2) ∧ τ₁ * τ₂ = 1 / 2 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((μ : ℂ) ^ 2 / 4 - 2) (n := 2) two_pos
  have ha : (0 : ℝ) < (μ : ℝ) / 2 := by
    have : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    linarith
  refine ⟨(-((μ : ℂ) / 2) + d) / 2, (-((μ : ℂ) / 2) - d) / 2, ?_, ?_, by ring, ?_⟩
  · apply re_neg_of_quadratic ha
    push_cast
    linear_combination (1 / 4 : ℂ) * hd
  · apply re_neg_of_quadratic ha
    push_cast
    linear_combination (1 / 4 : ℂ) * hd
  · linear_combination (-1 / 4 : ℂ) * hd

/-- Constant forcing bound for the Euler operator of (5.7), in terms of `r K`. The constant depends
only on `μ = |J| ≥ 1`. -/
theorem exists_euler_constant {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (r₁ M M' G : ℝ) (K K' K'' : ℝ → ℂ),
      (∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt K (K' x) x) →
      (∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt K' (K'' x) x) →
      (∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * K x‖ ≤ M) →
      (∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) ^ 2 * K' x‖ ≤ M') →
      (∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * (2 * (x : ℂ) ^ 2 * K'' x +
        ((μ : ℂ) + 6) * (x : ℂ) * K' x + ((μ : ℂ) + 3) * K x)‖ ≤ G) →
      ∀ r ∈ Ioc (0 : ℝ) r₁, ‖(r : ℂ) * K r‖ ≤ A * G := by
  obtain ⟨τ₁, τ₂, h₁, h₂, hsum, hprod⟩ := exists_stable_roots hμ
  refine ⟨(1 / 2) / (-τ₁.re) / (-τ₂.re),
    div_pos (div_pos (by norm_num) (by linarith)) (by linarith), ?_⟩
  intro r₁ M M' G K K' K'' hK hK' hM hM' hG
  let V : ℝ → ℂ := fun x => (x : ℂ) * K x + (x : ℂ) ^ 2 * K' x - τ₂ * ((x : ℂ) * K x)
  let U' : ℝ → ℂ := fun x => K x + (x : ℂ) * K' x
  let V' : ℝ → ℂ := fun x => U' x + (2 * (x : ℂ) * K' x + (x : ℂ) ^ 2 * K'' x) - τ₂ * U' x
  have hid : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := fun x => by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hU : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt (fun y : ℝ => (y : ℂ) * K y) (U' x) x := by
    intro x hx
    have h := (hid x).mul (hK x hx)
    convert h using 1
    dsimp [U']; ring
  have hV : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt V (V' x) x := by
    intro x hx
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2 * K' y)
        (2 * (x : ℂ) * K' x + (x : ℂ) ^ 2 * K'' x) x := by
      have h := ((hid x).pow 2).mul (hK' x hx)
      convert h using 1
      simp
    exact ((hU x hx).add hsq).sub ((hU x hx).const_mul τ₂)
  have hVb : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖V x‖ ≤ M + M' + ‖τ₂‖ * M := by
    intro x hx
    have e1 : ‖V x‖ ≤ ‖(x : ℂ) * K x‖ + ‖(x : ℂ) ^ 2 * K' x‖ + ‖τ₂ * ((x : ℂ) * K x)‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have e2 : ‖τ₂ * ((x : ℂ) * K x)‖ ≤ ‖τ₂‖ * M := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
    linarith [hM x hx, hM' x hx]
  have hVode : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * V' x - τ₁ * V x‖ ≤ 1 / 2 * G := by
    intro x hx
    have hident : (x : ℂ) * V' x - τ₁ * V x = (1 / 2 : ℂ) * ((x : ℂ) * (2 * (x : ℂ) ^ 2 * K'' x +
        ((μ : ℂ) + 6) * (x : ℂ) * K' x + ((μ : ℂ) + 3) * K x)) := by
      dsimp [V, V', U']
      linear_combination (-(x : ℂ) * K x - (x : ℂ) ^ 2 * K' x) * hsum + (x : ℂ) * K x * hprod
    rw [hident, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    linarith [hG x hx]
  have hVest := norm_le_of_stable_first_order h₁ hV hVb hVode
  have hUode : ∀ x ∈ Ioc (0 : ℝ) r₁,
      ‖(x : ℂ) * U' x - τ₂ * ((x : ℂ) * K x)‖ ≤ 1 / 2 * G / (-τ₁.re) := by
    intro x hx
    have hident : (x : ℂ) * U' x - τ₂ * ((x : ℂ) * K x) = V x := by
      dsimp [V, U']; ring
    rw [hident]
    exact hVest x hx
  intro r hr
  have hfin := norm_le_of_stable_first_order h₂ hU hM hUode r hr
  calc ‖(r : ℂ) * K r‖ ≤ 1 / 2 * G / (-τ₁.re) / (-τ₂.re) := hfin
    _ = _ := by ring

/-- For `r > 0` the integral in Lemma 5.1 divided by `r` is at most `2 M`
when `ρ ‖K ρ‖ ≤ M` on `(0, r]`. This inequality holds with the totalized integral
even without measurability. Lemma 5.1 proves integrability in the application. -/
lemma inv_mul_integral_le {K : ℝ → ℂ} {M r : ℝ} (hr : 0 < r)
    (hM : ∀ ρ ∈ Ioc (0 : ℝ) r, ‖(ρ : ℂ) * K ρ‖ ≤ M) :
    r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖) ≤ 2 * M := by
  have hint : IntervalIntegrable (fun ρ : ℝ => M * r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2) : ℝ))
      volume 0 r := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle : ‖∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖‖ ≤
      ∫ ρ in (0 : ℝ)..r, M * r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2) : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hr.le (ae_of_all _ fun ρ hρ => ?_) hint
    have hρ0 : 0 < ρ := hρ.1
    have hK : ρ * ‖K ρ‖ ≤ M := by
      have h := hM ρ hρ
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h
    rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow hr.le hρ0.le]
    have hs : ρ ^ (1 / 2 : ℝ) = ρ ^ (-(1 / 2) : ℝ) * ρ := by
      rw [← Real.rpow_add_one hρ0.ne']; norm_num
    calc r ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) * ‖K ρ‖
        = r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2) : ℝ) * (ρ * ‖K ρ‖) := by rw [hs]; ring
      _ ≤ r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2) : ℝ) * M := by gcongr
      _ = _ := by ring
  have hval : (∫ ρ in (0 : ℝ)..r, M * r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2) : ℝ)) = 2 * M * r := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h1, Real.zero_rpow (by norm_num)]
    have h2 : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by
      rw [← Real.rpow_add hr]; norm_num
    calc M * r ^ (1 / 2 : ℝ) * ((r ^ (1 / 2 : ℝ) - 0) / (1 / 2))
        = 2 * M * (r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * M * r := by rw [h2]
  rw [hval] at hle
  have h3 := (le_abs_self _).trans (hle : |_| ≤ _)
  calc r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖)
      ≤ r⁻¹ * (2 * M * r) := by gcongr
    _ = 2 * M := by field_simp

end Biharmonic.Bounded
