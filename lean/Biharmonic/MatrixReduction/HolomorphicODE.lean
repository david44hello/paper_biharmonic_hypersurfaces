-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology NNReal

namespace Biharmonic

/-- Cauchy's local existence theorem for an autonomous holomorphic system `u' = F(u)`,
by Picard iteration in a small disc. -/
theorem exists_holomorphic_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : E → E} (hF : ContDiff ℂ 1 F) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℂ → E, u 0 = x₀ ∧ ∀ z ∈ ball (0 : ℂ) r, HasDerivAt u (F (u z)) z := by
  obtain ⟨K, t, ht, hL⟩ := (hF.contDiffAt (x := x₀)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hx₀ : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self hρ.le
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ ρ, ‖F x‖ ≤ M := by
    refine ⟨‖F x₀‖ + K * ρ, by positivity, fun x hx => ?_⟩
    have h1 := hL.dist_le_mul x (hρt hx) x₀ (hρt hx₀)
    have h2 : dist x x₀ ≤ ρ := hx
    have h3 : (K : ℝ) * dist x x₀ ≤ K * ρ := by gcongr
    have h4 := norm_le_norm_add_norm_sub' (F x) (F x₀)
    rw [dist_eq_norm] at h1
    linarith
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ M * r ≤ ρ ∧ (K : ℝ) * r ≤ 1 / 2 := by
    refine ⟨min (ρ / (M + 1)) (1 / (2 * (K + 1))), by positivity, ?_, ?_⟩
    · calc M * min (ρ / (M + 1)) (1 / (2 * ((K : ℝ) + 1))) ≤ (M + 1) * (ρ / (M + 1)) := by
            gcongr
            · linarith
            · exact min_le_left _ _
        _ = ρ := by field_simp
    · calc (K : ℝ) * min (ρ / (M + 1)) (1 / (2 * ((K : ℝ) + 1)))
            ≤ ((K : ℝ) + 1) * (1 / (2 * ((K : ℝ) + 1))) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ = 1 / 2 := by field_simp
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have mv : ∀ (v g : ℂ → E) (C : ℝ), (∀ z ∈ ball (0 : ℂ) r, HasDerivAt v (g z) z) →
      (∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ C) → ∀ z ∈ ball (0 : ℂ) r, ‖v z - v 0‖ ≤ C * r := by
    intro v g C hv hC z hz
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
    have h1 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hv x hx).hasDerivWithinAt) hC h0 hz
    have h2 : ‖z - 0‖ ≤ r := (mem_ball_iff_norm.mp hz).le
    exact h1.trans (by gcongr)
  let P : (ℂ → E) → Prop := fun u =>
    DifferentiableOn ℂ u (ball 0 r) ∧ u 0 = x₀ ∧ ∀ z ∈ ball (0 : ℂ) r, u z ∈ closedBall x₀ ρ
  have step : ∀ u, P u → ∃ v, P v ∧ ∀ z ∈ ball (0 : ℂ) r, HasDerivAt v (F (u z)) z := by
    intro u hu
    have hd : DifferentiableOn ℂ (fun z => F (u z)) (ball 0 r) :=
      (hF.differentiable one_ne_zero).comp_differentiableOn hu.1
    obtain ⟨v, hv0, hv⟩ := hd.isExactOn_ball.with_val_at 0 x₀
    refine ⟨v, ⟨fun z hz => (hv z hz).differentiableAt.differentiableWithinAt, hv0, ?_⟩, hv⟩
    intro z hz
    have h1 := mv v _ M hv (fun w hw => hM _ (hu.2.2 w hw)) z hz
    rw [hv0] at h1
    exact mem_closedBall_iff_norm.mpr (h1.trans hr1)
  choose T hTP hT using step
  have contr : ∀ (u w : ℂ → E) (hu : P u) (hw : P w) (d : ℝ),
      (∀ z ∈ ball (0 : ℂ) r, ‖u z - w z‖ ≤ d) →
      ∀ z ∈ ball (0 : ℂ) r, ‖T u hu z - T w hw z‖ ≤ d / 2 := by
    intro u w hu hw d hd z hz
    have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0 h0)
    have h1 := mv (fun z => T u hu z - T w hw z) (fun z => F (u z) - F (w z)) (K * d)
      (fun x hx => (hT u hu x hx).sub (hT w hw x hx)) (fun x hx => by
        have h2 := hL.dist_le_mul (u x) (hρt (hu.2.2 x hx)) (w x) (hρt (hw.2.2 x hx))
        rw [dist_eq_norm, dist_eq_norm] at h2
        exact h2.trans (by gcongr; exact hd x hx)) z hz
    simp only [(hTP u hu).2.1, (hTP w hw).2.1, sub_self, sub_zero] at h1
    nlinarith
  let seq : ℕ → {u // P u} := fun n => Nat.rec
    ⟨fun _ => x₀, differentiableOn_const x₀, rfl, fun _ _ => hx₀⟩
    (fun _ u => ⟨T u.1 u.2, hTP u.1 u.2⟩) n
  have hsucc : ∀ n, (seq (n + 1)).1 = T (seq n).1 (seq n).2 := fun n => rfl
  have hdist : ∀ n, ∀ z ∈ ball (0 : ℂ) r,
      dist ((seq n).1 z) ((seq (n + 1)).1 z) ≤ ρ * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have h1 := (seq 1).2.2.2 z hz
      rw [dist_comm]
      change dist ((seq 1).1 z) x₀ ≤ ρ * (1 / 2) ^ 0
      simpa using h1
    | succ n ih =>
      intro z hz
      rw [hsucc (n + 1), dist_eq_norm]
      have h1 := contr (seq n).1 (seq (n + 1)).1 (seq n).2 (seq (n + 1)).2 (ρ * (1 / 2) ^ n)
        (fun w hw => by rw [← dist_eq_norm]; exact ih w hw) z hz
      rw [← hsucc n] at h1
      calc _ ≤ _ := h1
        _ = _ := by ring
  have hlim : ∀ z, ∃ a, z ∈ ball (0 : ℂ) r →
      Tendsto (fun n => (seq n).1 z) atTop (𝓝 a) := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1 / 2 : ℝ) ρ (by norm_num) (fun n => hdist n z hz))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose U hU using hlim
  have hrate : ∀ n, ∀ z ∈ ball (0 : ℂ) r, dist ((seq n).1 z) (U z) ≤ 2 * ρ * (1 / 2) ^ n := by
    intro n z hz
    have h1 := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) ρ (by norm_num)
      (fun n => hdist n z hz) (hU z hz) n
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hgeom : Tendsto (fun n : ℕ => 2 * ρ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (2 * ρ)
  have hunif : TendstoUniformlyOn (fun n => (seq n).1) U atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [hgeom.eventually_lt_const he] with n hn z hz
    rw [dist_comm]
    exact (hrate n z hz).trans_lt hn
  have hPU : P U := by
    refine ⟨hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (seq n).2.1) isOpen_ball, ?_, ?_⟩
    · refine tendsto_nhds_unique (hU 0 h0) ?_
      simp only [(seq _).2.2.1]
      exact tendsto_const_nhds
    · intro z hz
      exact isClosed_closedBall.mem_of_tendsto (hU z hz)
        (Eventually.of_forall fun n => (seq n).2.2.2 z hz)
  have hfix : ∀ z ∈ ball (0 : ℂ) r, T U hPU z = U z := by
    intro z hz
    have h1 : Tendsto (fun n => (seq (n + 1)).1 z) atTop (𝓝 (T U hPU z)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ => 2 * ρ * (1 / 2 : ℝ) ^ n / 2)
        (fun _ => dist_nonneg) (fun n => ?_) (by simpa only [zero_div] using hgeom.div_const 2)
      rw [hsucc n, dist_eq_norm]
      exact contr _ _ (seq n).2 hPU _
        (fun w hw => by rw [← dist_eq_norm]; exact hrate n w hw) z hz
    exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).mpr (hU z hz))
  refine ⟨r, hr, T U hPU, (hTP U hPU).2.1, fun z hz => ?_⟩
  rw [hfix z hz]
  exact hT U hPU z hz

end Biharmonic
