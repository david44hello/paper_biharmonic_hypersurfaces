-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic

/-- A uniformly bounded family of holomorphic functions converges along any
ultrafilter locally uniformly on the given open set. -/
theorem fixed_montel {ι : Type} (p : Ultrafilter ι) {U : Set ℂ} (ho : IsOpen U)
    {F : ι → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    {B : ℝ} (hb : ∀ n z, z ∈ U → ‖F n z‖ ≤ B) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f p U := by
  classical
  have hpt : ∀ z : ℂ, ∃ a : ℂ, z ∈ U → Tendsto (fun n => F n z) p (𝓝 a) := by
    intro z
    by_cases hz : z ∈ U
    · have hm : ∀ᶠ n in (p : Filter ι), F n z ∈ closedBall (0 : ℂ) B :=
        Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hb n z hz)
      obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds
        (p.map fun n => F n z) (le_principal_iff.mpr hm)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose f hf using hpt
  refine ⟨f, Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hs (w) (hw : w ∈ ball x ρ) : closedBall w ρ ⊆ U := by
    intro y hy
    apply hsub
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hy
    unfold ρ at hw hy
    linarith [dist_triangle y w x]
  have hv (w) (hw : w ∈ ball x ρ) : w ∈ U := hs w hw (mem_closedBall_self hρ.le)
  let M := max (B/ρ) 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hlip (n) (u) (hu : u ∈ ball x ρ) :
      ‖F n u - F n x‖ ≤ M * ‖u - x‖ := by
    refine (convex_ball x ρ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun y hy => (hd n).differentiableAt (ho.mem_nhds (hv y hy))) (fun w hw => ?_)
      (mem_ball_self hρ) hu
    refine le_trans ?_ (le_max_left _ _)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      (((hd n).mono (hs w hw)).diffContOnCl_ball subset_rfl)
      (fun y hy => hb n y (hs w hw (sphere_subset_closedBall hy)))
  have hlim (u) (hu : u ∈ ball x ρ) : ‖f u - f x‖ ≤ M * ‖u - x‖ :=
    le_of_tendsto ((hf u (hv u hu)).sub (hf x hx)).norm
      (Eventually.of_forall fun n => hlip n u hu)
  have hδ : 0 < min ρ (ε / (3 * M)) := lt_min hρ (by positivity)
  refine ⟨ball x (min ρ (ε / (3 * M))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hf x hx) (ε / 3) (by positivity)] with n h1 u hu
  rw [dist_eq_norm] at h1 ⊢
  have hu' := (ball_subset_ball (min_le_left _ _)) hu
  have h2 : M * ‖u - x‖ < ε / 3 := by
    have h3 : ‖u - x‖ < ε / (3*M) := (mem_ball_iff_norm.mp hu).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    linarith
  calc
    ‖f u - F n u‖ = ‖(f u - f x) - (F n x - f x) - (F n u - F n x)‖ := by congr 1; ring
    _ ≤ ‖f u - f x‖ + ‖F n x - f x‖ + ‖F n u - F n x‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ < ε := by linarith [hlip n u hu', hlim u hu']

end Biharmonic
