-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic.Estimate
variable {m : ℕ} {U V : Set ℂ} {k : ℂ → ℂ} {c : ℂ} {X : Fin m → Triple} {x : Triple} {R : ℝ}

/-- The three components of a triple as a vector, with the supremum norm. -/
def vec (x : Triple) (z : ℂ) : ℂ × ℂ × ℂ := (x.y z, x.t z, x.n z)

theorem norm_y_le (x : Triple) (z : ℂ) : ‖x.y z‖ ≤ ‖vec x z‖ := norm_fst_le (vec x z)
theorem norm_t_le (x : Triple) (z : ℂ) : ‖x.t z‖ ≤ ‖vec x z‖ :=
  (norm_fst_le (vec x z).2).trans (norm_snd_le (vec x z))
theorem norm_n_le (x : Triple) (z : ℂ) : ‖x.n z‖ ≤ ‖vec x z‖ :=
  (norm_snd_le (vec x z).2).trans (norm_snd_le (vec x z))

theorem vec_deriv (h : x.Linear c k U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (vec x) (x.t z, k z * x.n z - c * x.y z, -k z * x.t z) z :=
  (h.dy z hz).prodMk ((h.dt z hz).prodMk (h.dn z hz))

theorem norm_field_le {z : ℂ} (hk : ‖k z‖ ≤ 2) (hc : ‖c‖ ≤ 1) :
    ‖((x.t z, k z * x.n z - c * x.y z, -k z * x.t z) : ℂ × ℂ × ℂ)‖ ≤ 3 * ‖vec x z‖ := by
  have hv := norm_nonneg (vec x z)
  have hy := norm_y_le x z
  have ht := norm_t_le x z
  have hn := norm_n_le x z
  have h1 : ‖k z * x.n z‖ ≤ 2 * ‖vec x z‖ := by
    rw [norm_mul]; exact mul_le_mul hk hn (norm_nonneg _) zero_le_two
  have h2 : ‖c * x.y z‖ ≤ 1 * ‖vec x z‖ := by
    rw [norm_mul]; exact mul_le_mul hc hy (norm_nonneg _) zero_le_one
  have h3 : ‖-k z * x.t z‖ ≤ 2 * ‖vec x z‖ := by
    rw [norm_mul, norm_neg]; exact mul_le_mul hk ht (norm_nonneg _) zero_le_two
  have h4 := norm_sub_le (k z * x.n z) (c * x.y z)
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

/-- Growth of solutions along rays when the coefficients are bounded. -/
theorem growth (h : x.Linear c k (ball 0 R)) (hk : ∀ s ∈ ball (0 : ℂ) R, ‖k s‖ ≤ 2)
    (hc : ‖c‖ ≤ 1) {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) :
    ‖vec x s‖ ≤ ‖vec x 0‖ * Real.exp (3 * ‖s‖) := by
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (τ : ℂ) * s ∈ ball (0 : ℂ) R := by
    intro τ hτ
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hs
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => vec x ((τ : ℂ) * s))
      (s • ((x.t ((τ : ℂ) * s), k ((τ : ℂ) * s) * x.n ((τ : ℂ) * s) - c * x.y ((τ : ℂ) * s),
        -k ((τ : ℂ) * s) * x.t ((τ : ℂ) * s)) : ℂ × ℂ × ℂ)) τ := by
    intro τ hτ
    have hi : HasDerivAt (fun τ : ℝ => (τ : ℂ) * s) s τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const s
    exact HasDerivAt.scomp (h := fun τ : ℝ => (τ : ℂ) * s) τ (vec_deriv h (hmem τ hτ)) hi
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := ‖vec x 0‖) (K := 3 * ‖s‖) (ε := 0)
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp) (fun τ hτ => ?_) 1 (right_mem_Icc.mpr zero_le_one)
  · simpa [gronwallBound_ε0] using hb
  · have := norm_field_le (x := x) (c := c) (hk _ (hmem τ (Ico_subset_Icc_self hτ))) hc
    rw [norm_smul, add_zero]
    calc _ ≤ ‖s‖ * (3 * ‖vec x ((τ : ℂ) * s)‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring

/-- Restriction to a nonempty open subset of a connected domain. -/
theorem restrict_open (h : TraceSystem c k X U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hv : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ U) :
    TraceSystem c k X V := by
  refine ⟨h.holo.mono hs, fun i => ⟨fun _ hw => (h.lin i).dy _ (hs hw),
    fun _ hw => (h.lin i).dt _ (hs hw), fun _ hw => (h.lin i).dn _ (hs hw)⟩,
    ?_, fun _ hw => h.trace _ (hs hw)⟩
  intro i
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw, hn⟩ := h.nonzero i
  have ha : AnalyticOnNhd ℂ (X i).y U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    exact fun u hu => ((h.lin i).dy u hu).differentiableAt.differentiableWithinAt
  by_contra! hzero
  have he : (X i).y =ᶠ[𝓝 z] (0 : ℂ → ℂ) :=
    (hv.eventually_mem hz).mono fun u hu => hzero u hu
  exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hs hz) he hw)

/-- A constant multiple of a triple. -/
def smulTriple (b : ℂ) (x : Triple) : Triple :=
  ⟨fun z => b * x.y z, fun z => b * x.t z, fun z => b * x.n z⟩

theorem smulTriple_linear (b : ℂ) (h : x.Linear c k U) : (smulTriple b x).Linear c k U := by
  refine ⟨fun z hz => (h.dy z hz).const_mul b, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((h.dt z hz).const_mul b).congr_deriv (by simp only [smulTriple]; ring)
  · exact ((h.dn z hz).const_mul b).congr_deriv (by simp only [smulTriple]; ring)

/-- Every triple can be normalised to length one at the centre. -/
theorem normalise (h : TraceSystem c k X (ball 0 R)) (hk : ∀ s ∈ ball (0 : ℂ) R, ‖k s‖ ≤ 2)
    (hc : ‖c‖ ≤ 1) :
    ∃ Y : Fin m → Triple, TraceSystem c k Y (ball 0 R) ∧ ∀ i, ‖vec (Y i) 0‖ = 1 := by
  have hne : ∀ i, ‖vec (X i) 0‖ ≠ 0 := by
    intro i h0
    obtain ⟨z, hz, hn⟩ := h.nonzero i
    have hg := growth (h.lin i) hk hc hz
    rw [h0, zero_mul] at hg
    exact hn (norm_le_zero_iff.mp ((norm_y_le _ _).trans hg))
  have hb : ∀ i, ((‖vec (X i) 0‖⁻¹ : ℝ) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (hne i))
  refine ⟨fun i => smulTriple ((‖vec (X i) 0‖⁻¹ : ℝ) : ℂ) (X i),
    ⟨h.holo, fun i => smulTriple_linear _ (h.lin i), fun i => ?_, fun z hz hr => ?_⟩, fun i => ?_⟩
  · obtain ⟨z, hz, hn⟩ := h.nonzero i
    exact ⟨z, hz, mul_ne_zero (hb i) hn⟩
  · rw [h.trace z hz fun i => right_ne_zero_of_mul (hr i)]
    exact Finset.sum_congr rfl fun i _ => (mul_div_mul_left _ _ (hb i)).symm
  · have : vec (smulTriple ((‖vec (X i) 0‖⁻¹ : ℝ) : ℂ) (X i)) 0
        = ((‖vec (X i) 0‖⁻¹ : ℝ) : ℂ) • vec (X i) 0 := rfl
    rw [this, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (hne i)]

end Biharmonic.Estimate
