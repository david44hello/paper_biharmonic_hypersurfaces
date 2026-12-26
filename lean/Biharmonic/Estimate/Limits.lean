-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic.Estimate

variable {𝓕 : Ultrafilter ℕ} {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ}

theorem eventually_ball (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) (r : ℝ) :
    ∀ᶠ n : ℕ in (𝓕 : Filter ℕ), ball (0 : ℂ) r ⊆ ball 0 (n : ℝ) :=
  h𝓕 ((eventually_ge_atTop ⌈r⌉₊).mono fun _ hn => ball_subset_ball (Nat.ceil_le.mp hn))

/-- Cauchy's estimate on concentric discs, as a Lipschitz bound. -/
theorem lipschitz_of_bound {f : ℂ → ℂ} {x : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball x 2))
    (hb : ∀ u ∈ ball x 2, ‖f u‖ ≤ M) {u v : ℂ} (hu : u ∈ ball x 1) (hv : v ∈ ball x 1) :
    ‖f v - f u‖ ≤ M * ‖v - u‖ := by
  have hsub : ∀ w ∈ ball x 1, closedBall w 1 ⊆ ball x 2 := by
    intro w hw p hp
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hp
    linarith [dist_triangle p w x]
  refine (convex_ball x 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (fun w hw => ?_)
    (fun w hw => ?_) hu hv
  · exact hd.differentiableAt (isOpen_ball.mem_nhds (hsub w hw (mem_closedBall_self zero_le_one)))
  · have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := w) one_pos
      ((hd.mono (hsub w hw)).diffContOnCl_ball subset_rfl)
      (fun p hp => hb p (hsub w hw (sphere_subset_closedBall hp)))
    simpa using this

/-- Montel's theorem on the exhausting discs of radius n, along an ultrafilter. -/
theorem montel (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) (B : ℝ → ℝ) (hB : Monotone B)
    (hd : ∀ n : ℕ, DifferentiableOn ℂ (F n) (ball 0 n))
    (hb : ∀ n : ℕ, ∀ s ∈ ball (0 : ℂ) n, ‖F n s‖ ≤ B ‖s‖) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformly F f 𝓕 := by
  have hpt : ∀ s : ℂ, ∃ a : ℂ, Tendsto (fun n => F n s) 𝓕 (𝓝 a) := by
    intro s
    have hm : ∀ᶠ n in (𝓕 : Filter ℕ), F n s ∈ closedBall (0 : ℂ) (B ‖s‖) := by
      filter_upwards [eventually_ball h𝓕 (‖s‖ + 1)] with n hn
      exact mem_closedBall_zero_iff.mpr (hb n s (hn (by simp)))
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) (B ‖s‖)).ultrafilter_le_nhds
      (𝓕.map fun n => F n s) (le_principal_iff.mpr hm)
    exact ⟨a, ha⟩
  choose f hf using hpt
  refine ⟨f, Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_⟩
  set M := max (B (‖x‖ + 2)) 1 with hM
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hsub : ball x 2 ⊆ ball 0 (‖x‖ + 2) := by
    intro p hp
    rw [mem_ball_zero_iff]
    rw [mem_ball_iff_norm] at hp
    linarith [norm_le_norm_add_norm_sub' p x]
  have hlip : ∀ᶠ n in (𝓕 : Filter ℕ), ∀ u ∈ ball x 1, ‖F n u - F n x‖ ≤ M * ‖u - x‖ := by
    filter_upwards [eventually_ball h𝓕 (‖x‖ + 2)] with n hn u hu
    refine lipschitz_of_bound ((hd n).mono (hsub.trans hn)) (fun p hp => ?_)
      (mem_ball_self one_pos) hu
    exact (hb n p (hn (hsub hp))).trans
      ((hB (mem_ball_zero_iff.mp (hsub hp)).le).trans (le_max_left _ _))
  have hlim : ∀ u ∈ ball x 1, ‖f u - f x‖ ≤ M * ‖u - x‖ := fun u hu =>
    le_of_tendsto ((hf u).sub (hf x)).norm (hlip.mono fun n hn => hn u hu)
  have hδ : 0 < min 1 (ε / (3 * M)) := lt_min one_pos (by positivity)
  refine ⟨ball x (min 1 (ε / (3 * M))), ball_mem_nhds x hδ, ?_⟩
  have hx : ∀ᶠ n in (𝓕 : Filter ℕ), ‖F n x - f x‖ < ε / 3 := by
    have := (Metric.tendsto_nhds.mp (hf x)) (ε / 3) (by positivity)
    simpa only [dist_eq_norm] using this
  filter_upwards [hlip, hx] with n h1 h2 u hu
  have hu1 : u ∈ ball x 1 := ball_subset_ball (min_le_left _ _) hu
  have hu2 : M * ‖u - x‖ < ε / 3 := by
    have : ‖u - x‖ < ε / (3 * M) := (mem_ball_iff_norm.mp hu).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have h3 := h1 u hu1
  have h4 := hlim u hu1
  rw [dist_eq_norm]
  calc ‖f u - F n u‖ = ‖(f u - f x) - (F n x - f x) - (F n u - F n x)‖ := by congr 1; ring
    _ ≤ ‖f u - f x‖ + ‖F n x - f x‖ + ‖F n u - F n x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ < ε := by linarith

theorem tendsto_apply (h : TendstoLocallyUniformly F f 𝓕) (s : ℂ) :
    Tendsto (fun n => F n s) 𝓕 (𝓝 (f s)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ s)

theorem differentiable_limit (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) (h : TendstoLocallyUniformly F f 𝓕)
    (hd : ∀ n : ℕ, DifferentiableOn ℂ (F n) (ball 0 n)) : Differentiable ℂ f := by
  intro s
  have hs : s ∈ ball (0 : ℂ) (‖s‖ + 1) := by simp
  have hF : ∀ᶠ n in (𝓕 : Filter ℕ), DifferentiableOn ℂ (F n) (ball (0 : ℂ) (‖s‖ + 1)) :=
    (eventually_ball h𝓕 (‖s‖ + 1)).mono fun n hn => (hd n).mono hn
  exact ((h.tendstoLocallyUniformlyOn (s := ball (0 : ℂ) (‖s‖ + 1))).differentiableOn hF
    isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hs)

/-- A differential equation passes to the limit. -/
theorem hasDerivAt_limit (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) (h : TendstoLocallyUniformly F f 𝓕)
    (hd : ∀ n : ℕ, ∀ s ∈ ball (0 : ℂ) n, HasDerivAt (F n) (G n s) s)
    (s : ℂ) {b : ℂ} (hG : Tendsto (fun n => G n s) 𝓕 (𝓝 b)) : HasDerivAt f b s := by
  have hs : s ∈ ball (0 : ℂ) (‖s‖ + 1) := by simp
  have hu : TendstoLocallyUniformlyOn F f 𝓕 (ball (0 : ℂ) (‖s‖ + 1)) :=
    h.tendstoLocallyUniformlyOn
  have hF : ∀ᶠ n in (𝓕 : Filter ℕ), DifferentiableOn ℂ (F n) (ball (0 : ℂ) (‖s‖ + 1)) := by
    filter_upwards [eventually_ball h𝓕 (‖s‖ + 1)] with n hn u hu
    exact (hd n u (hn hu)).differentiableAt.differentiableWithinAt
  have hf := (hu.differentiableOn hF isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hs)
  have hl := (hu.deriv hF isOpen_ball).tendsto_at hs
  have hG' : Tendsto (fun n => (deriv ∘ F) n s) 𝓕 (𝓝 b) := by
    refine hG.congr' ?_
    filter_upwards [eventually_ball h𝓕 (‖s‖ + 1)] with n hn
    exact (hd n s (hn hs)).deriv.symm
  rw [← tendsto_nhds_unique hl hG']
  exact hf.hasDerivAt

end Biharmonic.Estimate
