-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.DiscLimit
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
open Estimate
variable {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {w b : ℂ} {ρ R : ℝ} {U : Set ℂ}

theorem FullSystem.subdisc (s : FullSystem c L k X U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hr : 0 < ρ) (hs : ball w ρ ⊆ U) :
    FullSystem c L k X (ball w ρ) :=
  ⟨s.toTraceSystem.restrict ho hc isOpen_ball ⟨w, mem_ball_self hr⟩ hs,
   fun _ hx => s.second _ (hs hx)⟩

theorem scaled_mem (hb : b ≠ 0) (hR : R * ‖b‖ = ρ) {w t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    w + b * t ∈ ball w ρ := by
  rw [mem_ball_zero_iff] at ht
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, ← hR, mul_comm]
  exact mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hb)

theorem FullSystem.scale (s : FullSystem c L k X (ball w ρ)) (hb : b ≠ 0)
    (hR : R * ‖b‖ = ρ) :
    FullSystem (c*b^2) (L*b^2) (fun t => b * k (w + b*t))
      (fun i => scaleTriple w b (X i)) (ball 0 R) := by
  refine ⟨scale_system hb hR s.toTraceSystem, ?_⟩
  intro t ht hr
  let u (t : ℂ) := w + b*t
  let f (t : ℂ) := b * k (u t)
  have hd (x) (hx : x ∈ ball (0 : ℂ) R) : deriv f x = b * (deriv k (u x) * b) := by
    have h := (s.holo.differentiableAt (isOpen_ball.mem_nhds (scaled_mem hb hR hx))).hasDerivAt
    exact ((scale_deriv h).const_mul b).deriv
  have hde : deriv f =ᶠ[𝓝 t] fun x => b * (deriv k (u x) * b) :=
    (isOpen_ball.eventually_mem ht).mono hd
  have h1 := ((s.holo.deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (scaled_mem hb hR ht))).hasDerivAt
  have hdd : deriv (deriv f) t = b * ((deriv (deriv k) (u t) * b) * b) :=
    ((((scale_deriv h1).mul_const b).const_mul b).congr_of_eventuallyEq hde).deriv
  have he := s.second _ (scaled_mem hb hR ht) hr
  unfold f u at hd hdd
  rw [hdd, hd t ht]
  simp only [scaleTriple, mul_pow, mul_div_assoc, ← Finset.mul_sum]
  linear_combination b ^ 3 * he

theorem FullSystem.rescale_triples (s : FullSystem c L k X U)
    (d : Fin m → ℂ) (hd : ∀ i, d i ≠ 0) :
    FullSystem c L k (fun i => smulTriple (d i) (X i)) U := by
  refine ⟨⟨s.holo, fun i => smulTriple_linear _ (s.lin i), fun i => ?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz, hn⟩ := s.nonzero i
    exact ⟨z, hz, mul_ne_zero (hd i) hn⟩
  · intro z hz hr
    rw [s.trace z hz fun i => right_ne_zero_of_mul (hr i)]
    exact Finset.sum_congr rfl fun i _ => (mul_div_mul_left _ _ (hd i)).symm
  · intro z hz hr
    have he := s.second z hz fun i => right_ne_zero_of_mul (hr i)
    simpa only [smulTriple, mul_pow, mul_div_mul_left _ _ (hd _),
      mul_div_mul_left _ _ (pow_ne_zero 2 (hd _))] using he

theorem FullSystem.normalize (s : FullSystem c L k X (ball 0 R))
    (hk : ∀ t ∈ ball (0 : ℂ) R, ‖k t‖ ≤ 2) (hc : ‖c‖ ≤ 1) :
    ∃ d : Fin m → ℂ, (∀ i, d i ≠ 0) ∧ (∀ i, ‖vec (smulTriple (d i) (X i)) 0‖ = 1) := by
  have hne (i) : ‖vec (X i) 0‖ ≠ 0 := by
    intro h0
    obtain ⟨t, ht, hn⟩ := s.nonzero i
    have h1 := growth (s.lin i) hk hc ht
    rw [h0, zero_mul] at h1
    exact hn (norm_le_zero_iff.mp ((norm_y_le _ _).trans h1))
  refine ⟨fun i => (‖vec (X i) 0‖⁻¹ : ℝ),
    fun i => Complex.ofReal_ne_zero.mpr (inv_ne_zero (hne i)), ?_⟩
  intro i
  change ‖((‖vec (X i) 0‖⁻¹ : ℝ) : ℂ) • vec (X i) 0‖ = 1
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hne i)]

end Biharmonic
