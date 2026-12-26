-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Removal.Euler
public import Biharmonic.Bounded.Stage

@[expose] public section
noncomputable section

/-!
# Section 5.3: `κ` is bounded on the radius

* `EulerData`: the hypotheses at `r → 0+` in the rotated real-variable functions: smoothness, `r K → 0`,
  the trace (A), the identities (5.4) and (5.6), and Lemma 5.1.
* `EulerData.bound`: if `N_i / Y_i = O(r^(-θ))` for `i ∉ J`, then `K = O(r^(-θ))`, `0 ≤ θ ≤ 1`.
* `EulerData.bounded`: both steps of Section 5.3.
* `eulerData_of_fullSystem`, `radial_bounded`: the same for a `FullSystem` on a disc with the point `p`
  on its boundary.

`J` may be empty; then the trace replaces the Euler equation.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Biharmonic.Bounded

variable {m : ℕ}

/-- The input of Section 5.3. `W i = r T_i / Y_i` and `Q i = N_i / Y_i` in the rotated variables,
`D = ((m + 3) c - Λ) / 2` in the rotated constants. -/
structure EulerData (J : Finset (Fin m)) (K K' K'' : ℝ → ℂ) (W Q : Fin m → ℝ → ℂ) (D : ℂ) :
    Prop where
  dK : ∀ᶠ r : ℝ in 𝓝[>] 0, HasDerivAt K (K' r) r
  dK' : ∀ᶠ r : ℝ in 𝓝[>] 0, HasDerivAt K' (K'' r) r
  decay : Tendsto (fun r : ℝ => (r : ℂ) * K r) (𝓝[>] 0) (𝓝 0)
  trace : ∀ᶠ r : ℝ in 𝓝[>] 0, 3 * K r = ∑ i, Q i r
  first : ∀ᶠ r : ℝ in 𝓝[>] 0,
    3 * (r : ℂ) * K' r = -K r * (3 + ∑ i, W i r) - ∑ i, (W i r - 1) * Q i r
  euler : ∀ᶠ r : ℝ in 𝓝[>] 0,
    2 * (r : ℂ) ^ 2 * K'' r + ((∑ i, W i r) + 6) * (r : ℂ) * K' r +
      (3 + 2 * (∑ i, W i r) - (∑ i, W i r ^ 2) + (r : ℂ) ^ 2 * K r ^ 2 - D * (r : ℂ) ^ 2) * K r =
        ∑ i, (W i r - 1) ^ 2 * Q i r
  wJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖W i r - 1‖ ≤
    C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖) + C * r ^ 2
  qJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r⁻¹
  wN : ∀ i ∉ J, Tendsto (W i) (𝓝[>] 0) (𝓝 0)

variable {J : Finset (Fin m)} {K K' K'' : ℝ → ℂ} {W Q : Fin m → ℝ → ℂ} {D : ℂ}

/-- The trace alone, for `J = ∅`. -/
lemma bound_of_trace {θ : ℝ} (htr : ∀ᶠ r : ℝ in 𝓝[>] 0, 3 * K r = ∑ i, Q i r)
    (hQ : ∀ i, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r ^ (-θ)) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ C * r ^ (-θ) := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨C, -, hC⟩ := exists_uniform_const (l := 𝓝[>] (0 : ℝ)) Finset.univ
    (f := fun i r => ‖Q i r‖) (g := fun r : ℝ => r ^ (-θ))
    (hpos.mono fun r hr => by positivity) (fun i _ => hQ i)
  refine ⟨m * C, ?_⟩
  filter_upwards [htr, hC] with r h1 h2
  have h3 : ‖3 * K r‖ ≤ m * (C * r ^ (-θ)) := by
    rw [h1]
    exact norm_sum_le_mul fun i => h2 i (Finset.mem_univ i)
  have h4 : ‖3 * K r‖ = 3 * ‖K r‖ := by rw [norm_mul]; norm_num
  rw [h4] at h3
  rw [mul_assoc]
  linarith [norm_nonneg (K r)]

/-- One step of Section 5.3, for every `J`. -/
theorem EulerData.bound (h : EulerData J K K' K'' W Q D) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hN : ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r ^ (-θ)) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ C * r ^ (-θ) := by
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · subst hJ
    exact bound_of_trace h.trace fun i => hN i (Finset.notMem_empty i)
  · exact stage_bound hJ hθ0 hθ1 h.dK h.dK' h.decay h.first h.euler h.wJ h.qJ h.wN hN

/-- If `K` is continuous near zero on the right and `K = O(r^(-1/2))`, it is integrable on a small positive interval. -/
lemma integrableOn_of_bound (hK : ∀ᶠ r : ℝ in 𝓝[>] 0, ContinuousAt K r)
    (hb : ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ C * r ^ (-(1 / 2) : ℝ)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ IntegrableOn K (Ioo 0 r₀) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨r₀, hr₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hK.and hC)
  have hr₀' : (0 : ℝ) < r₀ := hr₀
  refine ⟨r₀, hr₀', ?_⟩
  have hg : IntervalIntegrable (fun ρ : ℝ => C * ρ ^ (-(1 / 2) : ℝ)) volume 0 r₀ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hg' : IntegrableOn (fun ρ : ℝ => C * ρ ^ (-(1 / 2) : ℝ)) (Ioo 0 r₀) :=
    hg.1.mono_set Ioo_subset_Ioc_self
  have hcont : ContinuousOn K (Ioo 0 r₀) := fun x hx =>
    (hsub ⟨hx.1, hx.2.le⟩).1.continuousWithinAt
  exact Integrable.mono' hg' (hcont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hsub ⟨hx.1, hx.2.le⟩).2)

/-- Section 5.3 for the rotated real-variable functions. `hN` is the bound `r^(-o(1))` outside `J`,
used only with exponent `1/2`. `hint` is the bound outside `J` once `K` is integrable at `0`. -/
theorem EulerData.bounded (h : EulerData J K K' K'' W Q D)
    (hN : ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r ^ (-(1 / 2) : ℝ))
    (hint : (∃ r₀ : ℝ, 0 < r₀ ∧ IntegrableOn K (Ioo 0 r₀)) →
      ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ M := by
  have h1 := h.bound (θ := 1 / 2) (by norm_num) (by norm_num) hN
  have h2 := hint (integrableOn_of_bound (h.dK.mono fun r hr => hr.continuousAt) h1)
  simpa using h.bound (θ := 0) le_rfl zero_le_one (by simpa using h2)

section FullSystem

variable {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}

/-- `K r = e k(p + e r)`. -/
abbrev radK (k : ℂ → ℂ) (p e : ℂ) (r : ℝ) : ℂ := e * k (p + e * (r : ℂ))

/-- `w_i = r T_i / Y_i` with `T_i r = e t_i(p + e r)`, `Y_i r = y_i(p + e r)`. -/
abbrev radW (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  (r : ℂ) * (e * (X i).t (p + e * (r : ℂ))) / (X i).y (p + e * (r : ℂ))

/-- `N_i / Y_i` with `N_i r = e n_i(p + e r)`. -/
abbrev radQ (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  e * (X i).n (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ))

lemma hasDerivAt_radial {g : ℂ → ℂ} {g' : ℂ} {r : ℝ} (hg : HasDerivAt g g' (p + e * (r : ℂ))) :
    HasDerivAt (fun s : ℝ => g (p + e * (s : ℂ))) (g' * e) r := by
  have hin : HasDerivAt (fun w : ℂ => p + e * w) e (r : ℂ) := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul e).const_add p
  exact (HasDerivAt.comp (r : ℂ) hg hin).comp_ofReal

/-- The rotated data of a full system satisfy `EulerData`, given Lemma 5.1. -/
theorem eulerData_of_fullSystem (hR : 0 < R) (he : ‖e‖ = 1)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R)) (hd : RadialDecay k p e)
    (hreg : ∀ᶠ r : ℝ in 𝓝[>] 0, Regular X (p + e * (r : ℂ)))
    (hwJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radW X p e i r - 1‖ ≤
      C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radK k p e ρ‖) + C * r ^ 2)
    (hqJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C * r⁻¹)
    (hwN : ∀ i ∉ J, Tendsto (radW X p e i) (𝓝[>] 0) (𝓝 0)) :
    EulerData J (radK k p e) (fun r => e ^ 2 * deriv k (p + e * (r : ℂ)))
      (fun r => e ^ 3 * deriv (deriv k) (p + e * (r : ℂ))) (radW X p e) (radQ X p e)
      (e ^ 2 * ((((m : ℂ) + 3) * c - L) / 2)) := by
  have hU : IsOpen (Metric.ball (p + e * (R : ℂ)) R) := Metric.isOpen_ball
  have hIoo : ∀ᶠ r : ℝ in 𝓝[>] 0, p + e * (r : ℂ) ∈ Metric.ball (p + e * (R : ℂ)) R := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * R by linarith)] with r hr
    exact radial_mem_disc he hr
  have hana : AnalyticOnNhd ℂ k (Metric.ball (p + e * (R : ℂ)) R) := h.holo.analyticOnNhd hU
  have hw : ∀ (r : ℝ) (i : Fin m), e * (r : ℂ) *
      ((X i).t (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ))) = radW X p e i r := by
    intro r i; dsimp only [radW]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwJ, hqJ, hwN⟩
  · filter_upwards [hIoo] with r hz
    have h1 := (hasDerivAt_radial (hana _ hz).differentiableAt.hasDerivAt).const_mul e
    convert h1 using 1
    ring
  · filter_upwards [hIoo] with r hz
    have h1 := (hasDerivAt_radial (hana.deriv _ hz).differentiableAt.hasDerivAt).const_mul (e ^ 2)
    convert h1 using 1
    ring
  · have h1 := (hd : Tendsto _ _ _).const_mul e
    rw [mul_zero] at h1
    refine h1.congr fun r => ?_
    dsimp only [radK]; ring
  · filter_upwards [hIoo, hreg] with r hz hr
    have h1 := h.trace _ hz hr
    calc 3 * radK k p e r = e * (3 * k (p + e * (r : ℂ))) := by dsimp only [radK]; ring
      _ = _ := by
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [radQ]; ring
  · filter_upwards [hIoo, hreg] with r hz hr
    have h1 := h.toTraceSystem.rescaled_deriv_trace hU p hz hr
    simp only [add_sub_cancel_left, hw] at h1
    have h2 : ∑ i, (radW X p e i r - 1) * radQ X p e i r = e * ∑ i, (radW X p e i r - 1) *
        ((X i).n (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [radQ]; ring
    rw [h2]
    linear_combination e * h1
  · filter_upwards [hIoo, hreg] with r hz hr
    have h1 := h.complexEulerAt hU p hz hr
    simp only [ComplexEulerAt, add_sub_cancel_left, hw] at h1
    have h2 : ∑ i, (radW X p e i r - 1) ^ 2 * radQ X p e i r = e * ∑ i, (radW X p e i r - 1) ^ 2 *
        ((X i).n (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [radQ]; ring
    rw [h2]
    linear_combination e * h1

/-- **Section 5.3.** For a full system on a disc with `p` on its boundary, with `r k → 0` on the radius,
the estimates of Lemma 5.1 imply that `K r = e k(p + e r)` is bounded as `r → 0+`. `J` is any finite set
of indices with these estimates, also the empty set. -/
theorem radial_bounded (hR : 0 < R) (he : ‖e‖ = 1)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R)) (hd : RadialDecay k p e)
    (hreg : ∀ᶠ r : ℝ in 𝓝[>] 0, Regular X (p + e * (r : ℂ)))
    (J : Finset (Fin m))
    (hwJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radW X p e i r - 1‖ ≤
      C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radK k p e ρ‖) + C * r ^ 2)
    (hqJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C * r⁻¹)
    (hwN : ∀ i ∉ J, Tendsto (radW X p e i) (𝓝[>] 0) (𝓝 0))
    (hN : ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C * r ^ (-(1 / 2) : ℝ))
    (hint : (∃ r₀ : ℝ, 0 < r₀ ∧ IntegrableOn (radK k p e) (Ioo 0 r₀)) →
      ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radK k p e r‖ ≤ M :=
  (eulerData_of_fullSystem hR he h hd hreg hwJ hqJ hwN).bounded hN hint

/-- A function with a limit is bounded near the limit point, in the form used for `hint`. -/
lemma exists_bound_of_tendsto {f : ℝ → ℂ} {l : Filter ℝ} (h : ∃ q : ℂ, Tendsto f l (𝓝 q)) :
    ∃ C : ℝ, ∀ᶠ r in l, ‖f r‖ ≤ C := by
  obtain ⟨q, hq⟩ := h
  refine ⟨‖q‖ + 1, ?_⟩
  filter_upwards [hq.norm.eventually_lt_const (lt_add_one ‖q‖)] with r hr
  exact hr.le

/-- `radial_bounded` with convergence of `N_i / Y_i` outside `J` in the integrable case. -/
theorem radial_bounded_of_tendsto (hR : 0 < R) (he : ‖e‖ = 1)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R)) (hd : RadialDecay k p e)
    (hreg : ∀ᶠ r : ℝ in 𝓝[>] 0, Regular X (p + e * (r : ℂ)))
    (J : Finset (Fin m))
    (hwJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radW X p e i r - 1‖ ≤
      C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radK k p e ρ‖) + C * r ^ 2)
    (hqJ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C * r⁻¹)
    (hwN : ∀ i ∉ J, Tendsto (radW X p e i) (𝓝[>] 0) (𝓝 0))
    (hN : ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radQ X p e i r‖ ≤ C * r ^ (-(1 / 2) : ℝ))
    (hint : ∀ r₀ : ℝ, 0 < r₀ → IntegrableOn (radK k p e) (Ioo 0 r₀) →
      ∀ i ∉ J, ∃ q : ℂ, Tendsto (radQ X p e i) (𝓝[>] 0) (𝓝 q)) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖radK k p e r‖ ≤ M :=
  radial_bounded hR he h hd hreg J hwJ hqJ hwN hN fun ⟨r₀, h₀, h₁⟩ i hi =>
    exists_bound_of_tendsto (hint r₀ h₀ h₁ i hi)

end FullSystem

end Biharmonic.Bounded
