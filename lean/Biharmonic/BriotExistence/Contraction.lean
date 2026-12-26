-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.BriotExistence.Average

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace Biharmonic.BBExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Picard iteration for `z v' + (M + 1) v = H (z, v)`. -/
def iter (M : ℕ) (H : ℂ × E → E) : ℕ → ℂ → E
  | 0 => fun _ => 0
  | n + 1 => average M fun z => H (z, iter M H n z)

/-- `H` is analytic and `K`-Lipschitz in the second variable on the polydisc of radius `δ`. -/
structure Controlled (H : ℂ × E → E) (δ K : ℝ) : Prop where
  analytic : ∀ z v, ‖z‖ ≤ δ → ‖v‖ ≤ δ → AnalyticAt ℂ H (z, v)
  lipschitz : ∀ z v w, ‖z‖ ≤ δ → ‖v‖ ≤ δ → ‖w‖ ≤ δ → ‖H (z, v) - H (z, w)‖ ≤ K * ‖v - w‖

lemma Controlled.differentiableOn {H : ℂ × E → E} {δ K r : ℝ} (hH : Controlled H δ K)
    (hr : r ≤ δ) {v : ℂ → E} (hv : DifferentiableOn ℂ v (ball 0 r))
    (hvδ : ∀ z ∈ ball (0 : ℂ) r, ‖v z‖ ≤ δ) :
    DifferentiableOn ℂ (fun z => H (z, v z)) (ball 0 r) := by
  intro z hz
  have hz' : ‖z‖ ≤ δ := (mem_ball_zero_iff.1 hz).le.trans hr
  have h1 : DifferentiableAt ℂ v z := hv.differentiableAt (isOpen_ball.mem_nhds hz)
  have h2 : DifferentiableAt ℂ H (z, v z) := (hH.analytic z _ hz' (hvδ z hz)).differentiableAt
  exact (h2.comp z (differentiableAt_id.prodMk h1)).differentiableWithinAt

lemma iter_spec [CompleteSpace E] {M : ℕ} {H : ℂ × E → E} {δ K r : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hH : Controlled H δ K) (hr : r ≤ δ)
    (hsmall : ∀ z ∈ ball (0 : ℂ) r, ‖H (z, 0)‖ ≤ ((M : ℝ) + 1 - K) * δ) (n : ℕ) :
    DifferentiableOn ℂ (iter M H n) (ball 0 r) ∧ ∀ z ∈ ball (0 : ℂ) r, ‖iter M H n z‖ ≤ δ := by
  induction n with
  | zero => exact ⟨differentiableOn_const 0, fun z _ => by simpa [iter] using hδ.le⟩
  | succ n ih =>
    have hdiff := hH.differentiableOn hr ih.1 ih.2
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact (hasDerivAt_average hdiff (mem_ball_zero_iff.1 hz) M).differentiableAt.differentiableWithinAt
    · have hbound : ∀ w ∈ ball (0 : ℂ) r, ‖H (w, iter M H n w)‖ ≤ ((M : ℝ) + 1) * δ := by
        intro w hw
        have hw' : ‖w‖ ≤ δ := (mem_ball_zero_iff.1 hw).le.trans hr
        have h1 := hH.lipschitz w (iter M H n w) 0 hw' (ih.2 w hw) (by simpa using hδ.le)
        have h2 : K * ‖iter M H n w - 0‖ ≤ K * δ := by
          rw [sub_zero]; exact mul_le_mul_of_nonneg_left (ih.2 w hw) hK
        have h3 := norm_le_norm_sub_add (H (w, iter M H n w)) (H (w, 0))
        have h4 := hsmall w hw
        linarith
      refine (norm_average_le hbound (mem_ball_zero_iff.1 hz) M).trans_eq ?_
      have : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp

lemma iter_step [CompleteSpace E] {M : ℕ} {H : ℂ × E → E} {δ K r : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hH : Controlled H δ K) (hr : r ≤ δ)
    (hsmall : ∀ z ∈ ball (0 : ℂ) r, ‖H (z, 0)‖ ≤ ((M : ℝ) + 1 - K) * δ) (n : ℕ) :
    ∀ z ∈ ball (0 : ℂ) r, ‖iter M H (n + 1) z - iter M H n z‖ ≤ δ * (K / (M + 1)) ^ n := by
  have hspec := iter_spec hδ hK hH hr hsmall
  induction n with
  | zero =>
    intro z hz
    simpa [iter] using (hspec 1).2 z hz
  | succ n ih =>
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    have hc := fun k => (hH.differentiableOn hr (hspec k).1 (hspec k).2).continuousOn
    have heq : iter M H (n + 1 + 1) z - iter M H (n + 1) z =
        average M (fun w => H (w, iter M H (n + 1) w) - H (w, iter M H n w)) z :=
      average_sub (hc (n + 1)) (hc n) hz' M
    rw [heq]
    have hbound : ∀ w ∈ ball (0 : ℂ) r,
        ‖H (w, iter M H (n + 1) w) - H (w, iter M H n w)‖ ≤ K * (δ * (K / (M + 1)) ^ n) := by
      intro w hw
      have hw' : ‖w‖ ≤ δ := (mem_ball_zero_iff.1 hw).le.trans hr
      exact (hH.lipschitz w _ _ hw' ((hspec (n + 1)).2 w hw) ((hspec n).2 w hw)).trans
        (mul_le_mul_of_nonneg_left (ih w hw) hK)
    refine (norm_average_le hbound hz' M).trans_eq ?_
    rw [pow_succ]
    ring

/-- The holomorphic fixed point, on a small disc. -/
theorem exists_fixed [CompleteSpace E] {M : ℕ} {H : ℂ × E → E} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) (hKM : K < M + 1) (hH : Controlled H δ K) (h0 : H (0, 0) = 0) :
    ∃ r > 0, ∃ v : ℂ → E, DifferentiableOn ℂ v (ball 0 r) ∧ v 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) r, z • deriv v z + ((M : ℂ) + 1) • v z = H (z, v z) := by
  -- a disc on which `H (z, 0)` is small
  have hcont : ContinuousAt (fun z : ℂ => ‖H (z, 0)‖) 0 := by
    have h1 : ContinuousAt H ((0 : ℂ), (0 : E)) :=
      (hH.analytic 0 0 (by simpa using hδ.le) (by simpa using hδ.le)).continuousAt
    have h2 : ContinuousAt (fun z : ℂ => (z, (0 : E))) 0 := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : E))) h1 h2).norm
  have hpos : 0 < ((M : ℝ) + 1 - K) * δ := mul_pos (by linarith) hδ
  have hev : ∀ᶠ z : ℂ in 𝓝 0, ‖H (z, 0)‖ < ((M : ℝ) + 1 - K) * δ :=
    hcont.eventually_lt_const (by simpa [h0] using hpos)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min r₁ δ with hrdef
  have hr0 : 0 < r := lt_min hr₁ hδ
  have hrδ : r ≤ δ := min_le_right _ _
  have hsmall : ∀ z ∈ ball (0 : ℂ) r, ‖H (z, 0)‖ ≤ ((M : ℝ) + 1 - K) * δ := fun z hz =>
    (hball z (ball_subset_ball (min_le_left _ _) hz)).le
  have hspec := iter_spec hδ hK hH hrδ hsmall
  have hstep := iter_step hδ hK hH hrδ hsmall
  -- the limit
  set q : ℝ := K / (M + 1) with hq
  have hM : (0 : ℝ) < M + 1 := by positivity
  have hq0 : 0 ≤ q := div_nonneg hK hM.le
  have hq1 : q < 1 := (div_lt_one hM).2 hKM
  have hdist : ∀ z ∈ ball (0 : ℂ) r, ∀ n, dist (iter M H n z) (iter M H (n + 1) z) ≤ δ * q ^ n :=
    fun z hz n => by rw [dist_comm, dist_eq_norm]; exact hstep n z hz
  let v : ℂ → E := fun z => limUnder atTop fun n => iter M H n z
  have hlim : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun n => iter M H n z) atTop (𝓝 (v z)) :=
    fun z hz => (cauchySeq_of_le_geometric q δ hq1 (hdist z hz)).tendsto_limUnder
  have hunif : TendstoUniformlyOn (iter M H) v atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeo : Tendsto (fun n : ℕ => δ * q ^ n / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul δ).div_const (1 - q)
    filter_upwards [hgeo.eventually_lt_const hε] with n hn z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto q δ hq1 (hdist z hz) (hlim z hz) n).trans_lt hn
  have hdiffs : ∀ᶠ n in atTop, DifferentiableOn ℂ (iter M H n) (ball 0 r) :=
    Eventually.of_forall fun n => (hspec n).1
  have hloc := hunif.tendstoLocallyUniformlyOn
  have hvdiff : DifferentiableOn ℂ v (ball 0 r) := hloc.differentiableOn hdiffs isOpen_ball
  have hvδ : ∀ z ∈ ball (0 : ℂ) r, ‖v z‖ ≤ δ := fun z hz =>
    le_of_tendsto (hlim z hz).norm (Eventually.of_forall fun n => (hspec n).2 z hz)
  have hode : ∀ z ∈ ball (0 : ℂ) r, z • deriv v z + ((M : ℂ) + 1) • v z = H (z, v z) := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    have hd : Tendsto (fun n => deriv (iter M H (n + 1)) z) atTop (𝓝 (deriv v z)) :=
      (((hloc.deriv hdiffs isOpen_ball).tendsto_at hz).comp (tendsto_add_atTop_nat 1))
    have hl : Tendsto (fun n => z • deriv (iter M H (n + 1)) z +
        ((M : ℂ) + 1) • iter M H (n + 1) z) atTop
        (𝓝 (z • deriv v z + ((M : ℂ) + 1) • v z)) :=
      (hd.const_smul z).add (((hlim z hz).comp (tendsto_add_atTop_nat 1)).const_smul _)
    have hHc : ContinuousAt H (z, v z) :=
      (hH.analytic z _ (hz'.le.trans hrδ) (hvδ z hz)).continuousAt
    have hr' : Tendsto (fun n => H (z, iter M H n z)) atTop (𝓝 (H (z, v z))) :=
      hHc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hlim z hz))
    refine tendsto_nhds_unique hl (hr'.congr fun n => ?_)
    exact (average_ode (hH.differentiableOn hrδ (hspec n).1 (hspec n).2) hz' M).symm
  refine ⟨r, hr0, v, hvdiff, ?_, hode⟩
  -- the value at the origin
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have h1 := hode 0 hmem
  rw [zero_smul, zero_add] at h1
  have h2 := hH.lipschitz 0 (v 0) 0 (by simpa using hδ.le) (hvδ 0 hmem) (by simpa using hδ.le)
  rw [h0, sub_zero, sub_zero, ← h1, norm_smul] at h2
  have h3 : ‖(M : ℂ) + 1‖ = (M : ℝ) + 1 := by
    have : (M : ℂ) + 1 = ((M + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  rw [h3] at h2
  have h4 : ((M : ℝ) + 1 - K) * ‖v 0‖ ≤ 0 := by linarith
  have h5 : ‖v 0‖ ≤ 0 := by
    by_contra hcon
    exact absurd h4 (not_le.2 (mul_pos (by linarith) (not_le.1 hcon)))
  exact norm_le_zero_iff.1 h5

/-- A strictly differentiable analytic map is controlled near the origin, with Lipschitz constant
arbitrarily near the norm of its derivative in the second variable. -/
lemma exists_controlled [CompleteSpace E] {H : ℂ × E → E} (hH : AnalyticAt ℂ H (0, 0)) {A : E →L[ℂ] E}
    (hA : HasFDerivAt (fun v => H (0, v)) A 0) {K : ℝ} (hK : ‖A‖ < K) :
    ∃ δ > 0, Controlled H δ K := by
  have hstrict : HasStrictFDerivAt H (fderiv ℂ H (0, 0)) (0, 0) := hH.hasStrictFDerivAt
  have hpart : ∀ v : E, fderiv ℂ H (0, 0) (0, v) = A v := by
    have h1 : HasFDerivAt (fun v : E => ((0 : ℂ), v)) (ContinuousLinearMap.inr ℂ ℂ E) 0 :=
      (ContinuousLinearMap.inr ℂ ℂ E).hasFDerivAt
    have h2 := HasFDerivAt.comp (f := fun v : E => ((0 : ℂ), v)) (0 : E) hstrict.hasFDerivAt h1
    intro v
    have h3 := h2.unique hA
    simpa using congrArg (fun T : E →L[ℂ] E => T v) h3
  have hc : (0 : ℝ) < K - ‖A‖ := by linarith
  obtain ⟨s, hs, happ⟩ := hstrict.approximates_deriv_on_nhds
    (c := ⟨K - ‖A‖, hc.le⟩) (Or.inr hc)
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hs hH.eventually_analyticAt)
  have hmem : ∀ (z : ℂ) (v : E), ‖z‖ ≤ δ → ‖v‖ ≤ δ →
      (z, v) ∈ closedBall ((0 : ℂ), (0 : E)) δ := fun z v hz hv => by
    rw [mem_closedBall, dist_eq_norm]
    simpa [Prod.norm_def] using ⟨hz, hv⟩
  refine ⟨δ, hδ, fun z v hz hv => (hsub (hmem z v hz hv)).2, fun z v w hz hv hw => ?_⟩
  have h1 := happ (z, v) (hsub (hmem z v hz hv)).1 (z, w) (hsub (hmem z w hz hw)).1
  have h2 : ((z, v) : ℂ × E) - (z, w) = (0, v - w) := by simp
  rw [h2, hpart] at h1
  have h3 : ‖((0 : ℂ), v - w)‖ = ‖v - w‖ := by simp [Prod.norm_def]
  rw [h3] at h1
  have h4 := A.le_opNorm (v - w)
  have h5 := norm_le_norm_sub_add (H (z, v) - H (z, w)) (A (v - w))
  have h6 : ‖H (z, v) - H (z, w) - A (v - w)‖ ≤ (K - ‖A‖) * ‖v - w‖ := h1
  linarith

/-- Every system `z u' = 𝓕 (z, u)` with an equilibrium `(0, u₀)` and linear part `A` has a
holomorphic solution through this equilibrium. -/
def Solvable (A : E →L[ℂ] E) : Prop :=
  ∀ (𝓕 : ℂ × E → E) (u₀ : E), AnalyticAt ℂ 𝓕 (0, u₀) → 𝓕 (0, u₀) = 0 →
    HasFDerivAt (fun u => 𝓕 (0, u)) A u₀ →
    ∃ u : ℂ → E, AnalyticAt ℂ u 0 ∧ u 0 = u₀ ∧ ∀ᶠ z : ℂ in 𝓝 0, z • deriv u z = 𝓕 (z, u z)

/-- The linear part `A - (M + 1)` with `‖A‖ < M + 1` is solvable by contraction. -/
theorem solvable_sub [CompleteSpace E] (A : E →L[ℂ] E) (M : ℕ) (hA : ‖A‖ < M + 1) :
    Solvable (A - ((M : ℂ) + 1) • ContinuousLinearMap.id ℂ E) := by
  intro 𝓕 u₀ h𝓕 h0 hd
  let H : ℂ × E → E := fun p => 𝓕 (p.1, u₀ + p.2) + ((M : ℂ) + 1) • p.2
  have hH : AnalyticAt ℂ H (0, 0) := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × E => (p.1, u₀ + p.2)) (0, 0) :=
      analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
    have h2 : AnalyticAt ℂ (fun p : ℂ × E => 𝓕 (p.1, u₀ + p.2)) (0, 0) :=
      AnalyticAt.comp_of_eq h𝓕 h1 (by simp)
    exact h2.add (analyticAt_const.smul analyticAt_snd)
  have hH0 : H (0, 0) = 0 := by simp [H, h0]
  have hHd : HasFDerivAt (fun v => H (0, v)) A 0 := by
    have h1 : HasFDerivAt (fun v : E => u₀ + v) (ContinuousLinearMap.id ℂ E) 0 :=
      (hasFDerivAt_id (0 : E)).const_add u₀
    have h2 : HasFDerivAt (fun v : E => 𝓕 (0, u₀ + v))
        ((A - ((M : ℂ) + 1) • ContinuousLinearMap.id ℂ E).comp (ContinuousLinearMap.id ℂ E)) 0 :=
      HasFDerivAt.comp (g := fun u => 𝓕 (0, u)) (0 : E) (by simpa using hd) h1
    have h3 := h2.add ((hasFDerivAt_id (0 : E)).const_smul ((M : ℂ) + 1))
    refine h3.congr_fderiv ?_
    ext v
    simp
  obtain ⟨K, hAK, hKM⟩ := exists_between hA
  obtain ⟨δ, hδ, hctrl⟩ := exists_controlled hH hHd hAK
  obtain ⟨r, hr, v, hv, hv0, hode⟩ :=
    exists_fixed hδ ((norm_nonneg A).trans hAK.le) hKM hctrl hH0
  have hball : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  refine ⟨fun z => u₀ + v z, analyticAt_const.add (hv.analyticAt hball), by simp [hv0], ?_⟩
  filter_upwards [hball] with z hz
  have h1 := hode z hz
  have h2 : deriv (fun z => u₀ + v z) z = deriv v z := deriv_const_add u₀
  rw [h2]
  exact add_right_cancel h1

end Biharmonic.BBExistence
