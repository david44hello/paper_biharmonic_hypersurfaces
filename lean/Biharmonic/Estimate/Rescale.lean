-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Estimate.Growth

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic.Estimate
variable {m : ℕ} {k : ℂ → ℂ} {c : ℂ} {X : Fin m → Triple} {x : Triple}

/-- Point picking: maximise |k(u)| (r − |u − z|) on the closed disc. -/
theorem pick_point {z : ℂ} {r : ℝ} (hr : 0 < r) (hk : ContinuousOn k (closedBall z r))
    (hz : k z ≠ 0) :
    ∃ (w : ℂ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ r ∧ ball w ρ ⊆ ball z r ∧ ‖k z‖ * r ≤ ‖k w‖ * ρ ∧
      ∀ u ∈ ball w (ρ / 2), ‖k u‖ ≤ 2 * ‖k w‖ := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self hr.le⟩
    (hk.norm.mul (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn) :
      ContinuousOn (fun u => ‖k u‖ * (r - dist u z)) (closedBall z r))
  have h0 : ‖k z‖ * r ≤ ‖k w‖ * (r - dist w z) := by
    simpa using hmax (mem_closedBall_self hr.le)
  have hpos : 0 < ‖k w‖ * (r - dist w z) :=
    (mul_pos (norm_pos_iff.mpr hz) hr).trans_le h0
  have hρ : 0 < r - dist w z := pos_of_mul_pos_right hpos (norm_nonneg _)
  refine ⟨w, r - dist w z, hρ, by linarith [dist_nonneg (x := w) (y := z)],
    fun u hu => ?_, h0, fun u hu => ?_⟩
  · rw [mem_ball] at hu ⊢
    linarith [dist_triangle u w z]
  · rw [mem_ball] at hu
    have htri := dist_triangle u w z
    have hm : ‖k u‖ * (r - dist u z) ≤ ‖k w‖ * (r - dist w z) :=
      hmax (mem_closedBall.mpr (by linarith))
    have h1 : ‖k u‖ * ((r - dist w z) / 2) ≤ ‖k u‖ * (r - dist u z) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    refine le_of_mul_le_mul_right ?_ hρ
    linarith

/-- The triple in the variable s, where the original variable is w + b s. -/
def scaleTriple (w b : ℂ) (x : Triple) : Triple :=
  ⟨fun s => x.y (w + b * s), fun s => b * x.t (w + b * s), fun s => b * x.n (w + b * s)⟩

theorem scale_deriv {f : ℂ → ℂ} {f' w b s : ℂ} (h : HasDerivAt f f' (w + b * s)) :
    HasDerivAt (fun s => f (w + b * s)) (f' * b) s := by
  have hi : HasDerivAt (fun s => w + b * s) b s := by
    simpa using ((hasDerivAt_id s).const_mul b).const_add w
  exact h.comp s hi

theorem scale_system {w b : ℂ} {ρ R : ℝ} (hb : b ≠ 0)
    (hR : R * ‖b‖ = ρ) (h : TraceSystem c k X (ball w ρ)) :
    TraceSystem (c * b ^ 2) (fun s => b * k (w + b * s)) (fun i => scaleTriple w b (X i))
      (ball 0 R) := by
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hmem : ∀ s ∈ ball (0 : ℂ) R, w + b * s ∈ ball w ρ := by
    intro s hs
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, ← hR, mul_comm]
    exact mul_lt_mul_of_pos_right hs hbn
  refine ⟨?_, fun i => ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩, fun i => ?_,
    fun s hs hr => ?_⟩
  · intro s hs
    have := (h.holo.differentiableAt (isOpen_ball.mem_nhds (hmem s hs))).hasDerivAt
    exact ((scale_deriv this).const_mul b).differentiableAt.differentiableWithinAt
  · exact (scale_deriv ((h.lin i).dy _ (hmem s hs))).congr_deriv
      (by simp only [scaleTriple]; ring)
  · exact ((scale_deriv ((h.lin i).dt _ (hmem s hs))).const_mul b).congr_deriv
      (by simp only [scaleTriple]; ring)
  · exact ((scale_deriv ((h.lin i).dn _ (hmem s hs))).const_mul b).congr_deriv
      (by simp only [scaleTriple]; ring)
  · obtain ⟨z, hz, hn⟩ := h.nonzero i
    have he : w + b * ((z - w) / b) = z := by field_simp; ring
    refine ⟨(z - w) / b, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hbn, hR]
      exact mem_ball_iff_norm.mp hz
    · simpa only [scaleTriple, he] using hn
  · have ht := h.trace _ (hmem s hs) hr
    simp only [scaleTriple, mul_div_assoc, ← Finset.mul_sum]
    rw [← ht]; ring

/-- Failure of the estimate with a large constant gives a normalised system on a large disc. -/
theorem exists_normalised (n : ℕ) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : TraceSystem c k X (ball z r))
    (hk : (4 * (n + 1) : ℝ) * (1 / r + Real.sqrt ‖c‖) < ‖k z‖) :
    ∃ (c' : ℂ) (k' : ℂ → ℂ) (Y : Fin m → Triple) (R : ℝ), (n : ℝ) ≤ R ∧
      TraceSystem c' k' Y (ball 0 R) ∧ ‖c'‖ ≤ 1 / (n + 1 : ℝ) ∧
      (∀ s ∈ ball (0 : ℂ) R, ‖k' s‖ ≤ 2) ∧ ‖k' 0‖ = 1 ∧ ∀ i, ‖vec (Y i) 0‖ = 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hq := Real.sqrt_nonneg ‖c‖
  have hr' : (0 : ℝ) < 1 / r := one_div_pos.mpr hr
  have hkz : 0 < ‖k z‖ := lt_of_le_of_lt (by positivity) hk
  have hsub : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (by linarith)
  obtain ⟨w, ρ, hρ, hρr, hball, hmax, hbound⟩ := pick_point (half_pos hr)
    (h.holo.continuousOn.mono hsub) (norm_pos_iff.mp hkz)
  have hM : ‖k z‖ ≤ ‖k w‖ := by
    have : ‖k z‖ * (r / 2) ≤ ‖k w‖ * (r / 2) :=
      hmax.trans (mul_le_mul_of_nonneg_left hρr (norm_nonneg _))
    exact le_of_mul_le_mul_right this (half_pos hr)
  have hMpos : 0 < ‖k w‖ := hkz.trans_le hM
  -- the radius in the new variable
  have hrad : (n : ℝ) ≤ ‖k w‖ * (ρ / 2) := by
    have h1 : (4 * (n + 1) : ℝ) * (1 / r) * (r / 2) ≤ ‖k z‖ * (r / 2) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hk.le) (half_pos hr).le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (4 * (n + 1) : ℝ) * (1 / r) * (r / 2) = 2 * (n + 1) := by field_simp; ring
    linarith
  -- the curvature in the new variable
  have hcurv : ‖c‖ * (n + 1) ≤ ‖k w‖ ^ 2 := by
    have h1 : (n + 1 : ℝ) * Real.sqrt ‖c‖ ≤ ‖k w‖ := by
      refine le_trans ?_ (hk.le.trans hM)
      nlinarith [mul_nonneg hn.le hq, mul_nonneg hn.le hr'.le]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
    refine le_trans ?_ h2
    have h3 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  set b : ℂ := ((‖k w‖⁻¹ : ℝ) : ℂ) with hbdef
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hMpos.ne')
  have hbn : ‖b‖ = ‖k w‖⁻¹ := by rw [hbdef, Complex.norm_real, norm_inv, norm_norm]
  have hsys : TraceSystem c k X (ball w (ρ / 2)) :=
    restrict_open h isOpen_ball (convex_ball z r).isPreconnected isOpen_ball
      ⟨w, mem_ball_self (half_pos hρ)⟩
      (((ball_subset_ball (half_le_self hρ.le)).trans hball).trans
        (ball_subset_closedBall.trans hsub))
  have hR : ‖k w‖ * (ρ / 2) * ‖b‖ = ρ / 2 := by rw [hbn]; field_simp
  have hs := scale_system hb hR hsys
  have hc : ‖c * b ^ 2‖ ≤ 1 / (n + 1 : ℝ) := by
    rw [norm_mul, norm_pow, hbn, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hn]
    linarith
  have hk2 : ∀ s ∈ ball (0 : ℂ) (‖k w‖ * (ρ / 2)), ‖b * k (w + b * s)‖ ≤ 2 := by
    intro s hs
    have hmem : w + b * s ∈ ball w (ρ / 2) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, ← hR, mul_comm]
      exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hs) (norm_pos_iff.mpr hb)
    rw [norm_mul, hbn, inv_mul_le_iff₀ hMpos]
    exact (hbound _ hmem).trans_eq (mul_comm _ _)
  have hc1 : ‖c * b ^ 2‖ ≤ 1 := hc.trans <| by
    rw [div_le_one hn]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨Y, hY, hY0⟩ := normalise hs hk2 hc1
  refine ⟨_, _, Y, _, hrad, hY, hc, hk2, ?_, hY0⟩
  rw [mul_zero, add_zero, norm_mul, hbn, inv_mul_cancel₀ hMpos.ne']

end Biharmonic.Estimate
