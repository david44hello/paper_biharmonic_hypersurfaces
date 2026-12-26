-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology Interval

namespace Biharmonic.BBExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The averaging operator `h ↦ ∫₀¹ t ^ M • h (t z) dt`. It inverts `z d/dz + (M + 1)`. -/
def average (M : ℕ) (h : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, (t : ℂ) ^ M • h ((t : ℂ) * z)

lemma scaled_mem {r : ℝ} {z : ℂ} (hz : ‖z‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

lemma continuousOn_integrand {r : ℝ} {h : ℂ → E} (hh : ContinuousOn h (ball 0 r)) {z : ℂ}
    (hz : ‖z‖ < r) (M : ℕ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ M • h ((t : ℂ) * z)) (Icc 0 1) := by
  have hpow : Continuous fun t : ℝ => (t : ℂ) ^ M := by fun_prop
  have hmul : Continuous fun t : ℝ => (t : ℂ) * z := by fun_prop
  exact hpow.continuousOn.smul (hh.comp hmul.continuousOn fun t ht => scaled_mem hz ht)

lemma intervalIntegrable_integrand {r : ℝ} {h : ℂ → E} (hh : ContinuousOn h (ball 0 r)) {z : ℂ}
    (hz : ‖z‖ < r) (M : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ M • h ((t : ℂ) * z)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_integrand hh hz M)

lemma norm_average_le {r C : ℝ} {h : ℂ → E} (hC : ∀ z ∈ ball (0 : ℂ) r, ‖h z‖ ≤ C) {z : ℂ}
    (hz : ‖z‖ < r) (M : ℕ) : ‖average M h z‖ ≤ C / (M + 1) := by
  have hbound : ‖average M h z‖ ≤ ∫ t in (0 : ℝ)..1, t ^ M * C := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
    · refine Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.1]
      exact mul_le_mul_of_nonneg_left (hC _ (scaled_mem hz ht')) (pow_nonneg ht'.1 M)
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ M * C).intervalIntegrable 0 1
  have hint : ∫ t in (0 : ℝ)..1, t ^ M * C = C / (M + 1) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp
    ring
  exact hbound.trans_eq hint

lemma average_sub {r : ℝ} {g h : ℂ → E} (hg : ContinuousOn g (ball 0 r))
    (hh : ContinuousOn h (ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) (M : ℕ) :
    average M g z - average M h z = average M (fun w => g w - h w) z := by
  unfold average
  rw [← intervalIntegral.integral_sub (intervalIntegrable_integrand hg hz M)
    (intervalIntegrable_integrand hh hz M)]
  simp only [smul_sub]

/-- Differentiation under the integral sign. -/
lemma hasDerivAt_average [CompleteSpace E] {r : ℝ} {h : ℂ → E}
    (hh : DifferentiableOn ℂ h (ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) (M : ℕ) :
    HasDerivAt (average M h) (average (M + 1) (deriv h) z) z := by
  obtain ⟨ρ, hzρ, hρr⟩ := exists_between hz
  have hd : ContinuousOn (deriv h) (ball 0 r) := (hh.deriv isOpen_ball).continuousOn
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (hd.mono hsub)
  have hIoc : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hmeas : ∀ {g : ℂ → E} (_ : ContinuousOn g (ball 0 r)) {w : ℂ} (_ : ‖w‖ < r) (n : ℕ),
      AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ n • g ((t : ℂ) * w))
        (volume.restrict (Ι (0 : ℝ) 1)) := by
    intro g hg w hw n
    exact ((continuousOn_integrand hg hw n).mono hIoc).aestronglyMeasurable measurableSet_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) => (t : ℂ) ^ M • h ((t : ℂ) * w))
    (F' := fun w (t : ℝ) => (t : ℂ) ^ (M + 1) • deriv h ((t : ℂ) * w))
    (bound := fun _ => C) (s := ball 0 ρ) (isOpen_ball.mem_nhds (by simpa using hzρ))
    ?_ (intervalIntegrable_integrand hh.continuousOn hz M) (hmeas hd hz (M + 1)) ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) r by simpa using hz)] with w hw
    exact hmeas hh.continuousOn (by simpa using hw) M
  · refine Eventually.of_forall fun t ht w hw => ?_
    have ht' := hIoc ht
    have hmem := scaled_mem (z := w) (by simpa using hw) ht'
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht'.1 ht'.2)).trans
      (hC _ (ball_subset_closedBall hmem))
  · refine Eventually.of_forall fun t ht w hw => ?_
    have hmem := hsub (ball_subset_closedBall (scaled_mem (z := w) (by simpa using hw) (hIoc ht)))
    have h1 : HasDerivAt h (deriv h ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) * w) (t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t : ℂ)
    have h3 := (h1.scomp w h2).const_smul ((t : ℂ) ^ M)
    refine h3.congr_deriv ?_
    rw [pow_succ, mul_smul]

/-- The average solves `z v' + (M + 1) v = h`. -/
lemma average_ode [CompleteSpace E] {r : ℝ} {h : ℂ → E}
    (hh : DifferentiableOn ℂ h (ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) (M : ℕ) :
    z • deriv (average M h) z + ((M : ℂ) + 1) • average M h z = h z := by
  have hd : ContinuousOn (deriv h) (ball 0 r) := (hh.deriv isOpen_ball).continuousOn
  rw [(hasDerivAt_average hh hz M).deriv]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (M + 1) • h ((t : ℂ) * z))
        (z • ((t : ℂ) ^ (M + 1) • deriv h ((t : ℂ) * z)) +
          ((M : ℂ) + 1) • ((t : ℂ) ^ M • h ((t : ℂ) * z))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt h (deriv h ((t : ℂ) * z)) ((t : ℂ) * z) :=
      (hh.differentiableAt (isOpen_ball.mem_nhds (scaled_mem hz ht))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => s * z) z (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    have h3 : HasDerivAt (fun s : ℂ => s ^ (M + 1)) (((M : ℂ) + 1) * (t : ℂ) ^ M) (t : ℂ) := by
      simpa using hasDerivAt_pow (M + 1) (t : ℂ)
    have h4 := h3.smul (h1.scomp (t : ℂ) h2)
    have h5 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h6 := h4.scomp t h5
    refine h6.congr_deriv ?_
    simp only [one_smul, Function.comp_apply]
    module
  have hi1 := intervalIntegrable_integrand hd hz (M + 1)
  have hi2 := intervalIntegrable_integrand hh.continuousOn hz M
  have hi1' : IntervalIntegrable
      (fun t : ℝ => z • ((t : ℂ) ^ (M + 1) • deriv h ((t : ℂ) * z))) volume 0 1 := hi1.smul z
  have hi2' : IntervalIntegrable
      (fun t : ℝ => ((M : ℂ) + 1) • ((t : ℂ) ^ M • h ((t : ℂ) * z))) volume 0 1 :=
    hi2.smul ((M : ℂ) + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1'.add hi2')
  rw [intervalIntegral.integral_add hi1' hi2',
    intervalIntegral.integral_smul, intervalIntegral.integral_smul] at hftc
  simpa [average] using hftc

end Biharmonic.BBExistence
