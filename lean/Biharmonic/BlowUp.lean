-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Sample
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
open Estimate

variable {m : ℕ} {U : Set ℂ} {k : ℂ → ℂ} {c L : ℂ} {X : Fin m → Triple}
  {R C : ℝ} {p e : ℂ}

theorem FullSystem.no_bad_sequence (s : FullSystem c L k X U)
    (basis : Inputs.FundamentalBasis)
    (ho : IsOpen U) (hconv : Convex ℝ U) (hR : 0 < R)
    (w δ : ℕ → ℂ) (hd : Tendsto δ atTop (𝓝 0)) (hne : ∀ j, δ j ≠ 0)
    (hU : ∀ j, ball (w j) (R * ‖δ j‖) ⊆ U)
    (hc : ∀ j, ‖c * δ j ^ 2‖ ≤ 1)
    (hb : ∀ j, ∀ t ∈ ball (0 : ℂ) R, ‖rescaledK k w δ j t‖ ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (hbad : ∀ j, ε ≤ ‖δ j * k (w j)‖) : False := by
  have hscaled (j) := (s.subdisc ho hconv.isPreconnected
    (mul_pos hR (norm_pos_iff.mpr (hne j))) (hU j)).scale (hne j) (R := R) rfl
  choose d hdne hdunit using fun j => (hscaled j).normalize (hb j) (hc j)
  have hfull (j) : FullSystem (c * δ j ^ 2) (L * δ j ^ 2) (rescaledK k w δ j)
      (rescaledX X w δ d j) (ball 0 R) :=
    (hscaled j).rescale_triples (d j) (hdne j)
  let 𝓕 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝓕 : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hδ := hd.mono_left hle
  have hzero (a : ℂ) : Tendsto (fun j => a * δ j ^ 2) 𝓕 (𝓝 0) := by
    simpa using (hδ.pow 2).const_mul a
  obtain ⟨K, Y, hlim⟩ := disc_compact 𝓕 hfull hc hb hdunit
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hn : K 0 ≠ 0 := by
    apply norm_pos_iff.mp
    apply hε.trans_le
    apply ge_of_tendsto (hlim.curvature.tendsto_at h0).norm
    exact Eventually.of_forall fun j => by simpa [rescaledK] using hbad j
  have hsol := hlim.full isOpen_ball h0 hfull (hzero c) (hzero L) hn hdunit
  exact DiscLimit.exclude s basis ho hconv hlim hδ hdne isOpen_ball
    (convex_ball 0 R).isPreconnected h0
    (fun j t ht => hU j (scaled_mem (hne j) rfl ht)) hsol hn

private theorem radial_ball (he : ‖e‖ = 1) {r : ℝ} (hr : r < R) :
    ball (p + e * (r : ℂ)) r ⊆ ball (p + e * (R : ℂ)) R := by
  apply ball_subset_ball'
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, he, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr)]
  linarith

theorem FullSystem.local_estimate (s : FullSystem c L k X U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hC : 0 < C)
    (est : ∀ (c : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (z : ℂ) (r : ℝ),
      0 < r → TraceSystem c k X (ball z r) → ‖k z‖ ≤ C * (1/r + Real.sqrt ‖c‖))
    {r : ℝ} (hr : 0 < r) (hs : r * Real.sqrt ‖c‖ ≤ 1)
    {w : ℂ} (hsub : ball w r ⊆ U) {t : ℂ} (ht : t ∈ ball w (r/2)) :
    r * ‖k t‖ ≤ 3 * C := by
  have hv : ball t (r/2) ⊆ U := by
    apply Set.Subset.trans _ hsub
    apply ball_subset_ball'
    rw [mem_ball] at ht
    linarith
  have h := est c k X t (r/2) (by positivity)
    (s.subdisc ho hc (by positivity) hv).toTraceSystem
  calc
    _ ≤ r * (C * (1/(r/2) + Real.sqrt ‖c‖)) := mul_le_mul_of_nonneg_left h hr.le
    _ = C * (2 + r * Real.sqrt ‖c‖) := by field_simp
    _ ≤ 3 * C := by nlinarith

/-- Proposition 4.1. The argument only uses rescalings on one fixed disc
about the radial sample, contained in the interior of the limiting half plane.
It applies whether or not the boundary point is a singularity. -/
theorem FullSystem.radial_decay
    (s : FullSystem c L k X (ball (p + e * (R : ℂ)) R))
    (basis : Inputs.FundamentalBasis)
    (hR : 0 < R) (he : ‖e‖ = 1) : RadialDecay k p e := by
  obtain ⟨C, hC, est⟩ := curvature_estimate m
  let M := 1 + 3 * C
  have hM : 1 < M := by dsimp [M]; linarith
  have hM0 : 0 < M := by linarith
  let a : ℝ → ℂ := fun r => ((r / M : ℝ) : ℂ)
  have hδ : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r/M) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const M
    simpa only [Complex.ofReal_zero, Function.comp_def, a] using (Complex.continuous_ofReal.tendsto 0).comp h
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R ∧
      r * Real.sqrt ‖c‖ ≤ 1 ∧ ‖c * (a r)^2‖ ≤ 1 := by
    have h1 : Tendsto (fun r : ℝ => r * Real.sqrt ‖c‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (Real.sqrt ‖c‖)
    have h2 : Tendsto (fun r => ‖c * a r ^ 2‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((hδ.pow 2).const_mul c).norm
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hR : Iio R ∈ 𝓝 (0 : ℝ)) |>
      mem_nhdsWithin_of_mem_nhds, h1.eventually (gt_mem_nhds zero_lt_one),
      h2.eventually (gt_mem_nhds zero_lt_one)] with r hp hr hu hv
    exact ⟨hp, hr, le_of_lt hu, le_of_lt hv⟩
  unfold RadialDecay
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hfail
  have hbad : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ε ≤ ‖(r : ℂ) * k (p + e * (r : ℂ))‖ := by
    intro hgood
    apply hfail
    filter_upwards [hgood] with r hr
    rw [dist_zero_right]
    exact lt_of_not_ge hr
  obtain ⟨r, hr, hb⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hsmall)
  let w := fun j => p + e * (r j : ℂ)
  let δ := fun j => a (r j)
  have hpos (j) : 0 < r j := (hb j).2.1
  have hnorm (j) : ‖δ j‖ = r j / M := by
    change ‖((r j / M : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hpos j) hM0)]
  have hn (j) : δ j ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact div_pos (hpos j) hM0)
  have radius (j) : M / 2 * ‖δ j‖ = r j / 2 := by rw [hnorm]; field_simp
  have hsub (j) : ball (w j) (r j) ⊆ ball (p + e * (R : ℂ)) R :=
    radial_ball he (hb j).2.2.1
  refine s.no_bad_sequence basis isOpen_ball (convex_ball _ _) (half_pos hM0)
    w δ (hδ.comp hr) hn ?_ (fun j => (hb j).2.2.2.2) ?_ (div_pos hε hM0) ?_
  · intro j
    rw [radius]
    exact (ball_subset_ball (half_le_self (hpos j).le)).trans (hsub j)
  · intro j t ht
    have ht' : w j + δ j * t ∈ ball (w j) (r j/2) := scaled_mem (hn j) (radius j) ht
    have hbound := s.local_estimate isOpen_ball (convex_ball _ _).isPreconnected hC est
      (hpos j) (hb j).2.2.2.1 (hsub j) ht'
    rw [rescaledK, norm_mul, hnorm, div_mul_eq_mul_div, div_le_iff₀ hM0]
    unfold M
    linarith
  · intro j
    have h := (hb j).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos j)] at h
    rw [norm_mul, hnorm, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hM0.le

theorem blow_up_decay (basis : Inputs.FundamentalBasis)
    (m : ℕ) : BlowUpDecay m := by
  intro c L k X p e R hR he s _
  exact s.radial_decay basis hR he

end Biharmonic
