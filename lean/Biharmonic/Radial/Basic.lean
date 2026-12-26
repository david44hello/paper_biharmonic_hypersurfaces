-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology Interval

namespace Biharmonic

/-!
## Radial coordinates and basic definitions for Section 5.1
-/

abbrev radialK (k : ℂ → ℂ) (p e : ℂ) (r : ℝ) : ℂ :=
  e * k (p + e * (r : ℂ))

abbrev radialY {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  (X i).y (p + e * (r : ℂ))

abbrev radialT {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  e * (X i).t (p + e * (r : ℂ))

abbrev radialN {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  e * (X i).n (p + e * (r : ℂ))

abbrev radialW {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) (r : ℝ) : ℂ :=
  (r : ℂ) * radialT X p e i r / radialY X p e i r

def radialPhase (k : ℂ → ℂ) (p e : ℂ) (R : ℝ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ∫ ρ in R..r, radialK k p e ρ)

def radialYStar {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (radialY X p e i)

def radialTStar {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (radialT X p e i)

def radialNStar {m : ℕ} (X : Fin m → Triple) (p e : ℂ) (i : Fin m) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (radialN X p e i)

abbrev radialAlphaFun {m : ℕ} (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ)
    (i : Fin m) (r : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (radialT X p e i r - Complex.I * radialN X p e i r) * (radialPhase k p e R r)⁻¹

abbrev radialBetaFun {m : ℕ} (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ)
    (i : Fin m) (r : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (radialT X p e i r + Complex.I * radialN X p e i r) * radialPhase k p e R r

def radialAlpha {m : ℕ} (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ) (i : Fin m) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (radialAlphaFun k X p e R i)

def radialBeta {m : ℕ} (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ) (i : Fin m) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (radialBetaFun k X p e R i)

def radialJ {m : ℕ} (X : Fin m → Triple) (p e : ℂ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => radialYStar X p e i = 0)

@[simp]
theorem mem_radialJ {m : ℕ} {X : Fin m → Triple} {p e : ℂ} {i : Fin m} :
    i ∈ radialJ X p e ↔ radialYStar X p e i = 0 := by
  simp [radialJ]

/-!
## Small filter, interval, and real/complex derivative helpers
-/

theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), P x) :
    ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, P x := by
  rcases Metric.mem_nhdsWithin_iff.mp h with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun x hx => hsub ⟨?_, hx.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
  exact hx.2

theorem uIcc_subset_Ioo_of_mem {a b u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    [[u, v]] ⊆ Ioo a b := by
  rw [uIcc]
  exact Icc_subset_Ioo (lt_min hu.1 hv.1) (max_lt hu.2 hv.2)

theorem hasDerivAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x := by
  simpa using! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf)

theorem hasDerivAt_complex_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).im) f'.im x := by
  simpa using! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf)

/-!
## Geometry of the radial ray inside `ball (p + e * R) R`
-/

theorem mem_ball_radial (p : ℂ) {e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    p + e * (r : ℂ) ∈ Metric.ball (p + e * (R : ℂ)) R := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : (p + e * (r : ℂ)) - (p + e * (R : ℂ)) = e * ((r - R : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem hasDerivAt_radialPoint (p e : ℂ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => p + e * (t : ℂ)) e r := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  simpa using (h1.const_mul e).const_add p

/-!
## Radial ODE system, trace equation (A), and second-order equation (B)
-/

/-- A general solution `(y, τ, ν)` of the radial linear ODE on an interval `s`. -/
structure RadialLinearSol (c : ℂ) (K : ℝ → ℂ) (y t n : ℝ → ℂ) (s : Set ℝ) : Prop where
  dy : ∀ r ∈ s, HasDerivAt y (t r) r
  dt : ∀ r ∈ s, HasDerivAt t (K r * n r - c * y r) r
  dn : ∀ r ∈ s, HasDerivAt n (-K r * t r) r

theorem RadialLinearSol.sub {c : ℂ} {K y₁ t₁ n₁ y₂ t₂ n₂ : ℝ → ℂ} {s : Set ℝ}
    (h₁ : RadialLinearSol c K y₁ t₁ n₁ s) (h₂ : RadialLinearSol c K y₂ t₂ n₂ s) :
    RadialLinearSol c K (fun r => y₁ r - y₂ r) (fun r => t₁ r - t₂ r)
      (fun r => n₁ r - n₂ r) s where
  dy r hr := (h₁.dy r hr).sub (h₂.dy r hr)
  dt r hr := by
    convert (h₁.dt r hr).sub (h₂.dt r hr) using 1
    ring
  dn r hr := by
    convert (h₁.dn r hr).sub (h₂.dn r hr) using 1
    ring

theorem RadialLinearSol.const_mul {c : ℂ} {K y t n : ℝ → ℂ} {s : Set ℝ}
    (h : RadialLinearSol c K y t n s) (μ : ℂ) :
    RadialLinearSol c K (fun r => μ * y r) (fun r => μ * t r)
      (fun r => μ * n r) s where
  dy r hr := (h.dy r hr).const_mul μ
  dt r hr := by
    convert (h.dt r hr).const_mul μ using 1
    ring
  dn r hr := by
    convert (h.dn r hr).const_mul μ using 1
    ring

theorem hasDerivAt_radialY {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (radialY X p e i) (radialT X p e i r) r := by
  have hz := mem_ball_radial p he hr
  have hdy := (ht.lin i).dy (p + e * (r : ℂ)) hz
  have hcomp := hdy.scomp r (hasDerivAt_radialPoint p e r)
  simpa [radialY, radialT, smul_eq_mul] using! hcomp

theorem hasDerivAt_radialT {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (radialT X p e i)
      (radialK k p e r * radialN X p e i r - e ^ 2 * c * radialY X p e i r) r := by
  have hz := mem_ball_radial p he hr
  have hdt := (ht.lin i).dt (p + e * (r : ℂ)) hz
  have hcomp : HasDerivAt (radialT X p e i)
      (e * (e * (k (p + e * (r : ℂ)) * (X i).n (p + e * (r : ℂ)) -
        c * (X i).y (p + e * (r : ℂ))))) r := by
    simpa [radialT, smul_eq_mul] using! (hdt.scomp r (hasDerivAt_radialPoint p e r)).const_mul e
  exact hcomp.congr_deriv (by simp only [radialK, radialN, radialY]; ring)

theorem hasDerivAt_radialN {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (radialN X p e i) (-radialK k p e r * radialT X p e i r) r := by
  have hz := mem_ball_radial p he hr
  have hdn := (ht.lin i).dn (p + e * (r : ℂ)) hz
  have hcomp : HasDerivAt (radialN X p e i)
      (e * (e * (-k (p + e * (r : ℂ)) * (X i).t (p + e * (r : ℂ))))) r := by
    simpa [radialN, smul_eq_mul] using! (hdn.scomp r (hasDerivAt_radialPoint p e r)).const_mul e
  exact hcomp.congr_deriv (by simp only [radialK, radialT]; ring)

theorem radialLinearSol_of_traceSystem {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R)) (i : Fin m) :
    RadialLinearSol (e ^ 2 * c) (radialK k p e)
      (radialY X p e i) (radialT X p e i) (radialN X p e i) (Ioo 0 (2 * R)) where
  dy _ hr := hasDerivAt_radialY he ht i hr
  dt _ hr := hasDerivAt_radialT he ht i hr
  dn _ hr := hasDerivAt_radialN he ht i hr

theorem hasDerivAt_radialK {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (radialK k p e) (e ^ 2 * deriv k (p + e * (r : ℂ))) r := by
  have hz := mem_ball_radial p he hr
  have hdk : HasDerivAt k (deriv k (p + e * (r : ℂ))) (p + e * (r : ℂ)) :=
    (ht.holo.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (radialK k p e)
      (e * (e * deriv k (p + e * (r : ℂ)))) r := by
    simpa [radialK, smul_eq_mul] using! (hdk.scomp r (hasDerivAt_radialPoint p e r)).const_mul e
  exact hcomp.congr_deriv (by ring)

theorem continuousOn_radialK {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R)) :
    ContinuousOn (radialK k p e) (Ioo 0 (2 * R)) :=
  fun _ hr => (hasDerivAt_radialK he ht hr).continuousAt.continuousWithinAt

theorem hasDerivAt_deriv_radialK {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (deriv (radialK k p e))
      (e ^ 3 * deriv (deriv k) (p + e * (r : ℂ))) r := by
  have hz := mem_ball_radial p he hr
  have hana := ht.holo.analyticOnNhd isOpen_ball
  have hddk : HasDerivAt (deriv k) (deriv (deriv k) (p + e * (r : ℂ))) (p + e * (r : ℂ)) :=
    (hana.deriv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => e ^ 2 * deriv k (p + e * (t : ℂ)))
      (e ^ 2 * (e * deriv (deriv k) (p + e * (r : ℂ)))) r := by
    simpa [smul_eq_mul] using! (hddk.scomp r (hasDerivAt_radialPoint p e r)).const_mul (e ^ 2)
  have heq : deriv (radialK k p e) =ᶠ[𝓝 r] (fun t : ℝ => e ^ 2 * deriv k (p + e * (t : ℂ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht'
    exact (hasDerivAt_radialK he ht ht').deriv
  exact (hcomp.congr_of_eventuallyEq heq).congr_deriv (by ring)

theorem radial_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    3 * radialK k p e r = ∑ i, radialN X p e i r / radialY X p e i r := by
  have hz := mem_ball_radial p he hr
  have htr := ht.trace (p + e * (r : ℂ)) hz hreg
  calc
    3 * radialK k p e r = e * (3 * k (p + e * (r : ℂ))) := by simp only [radialK]; ring
    _ = e * ∑ i, (X i).n (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ)) := by rw [htr]
    _ = ∑ i, radialN X p e i r / radialY X p e i r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [radialN, radialY, mul_div_assoc]

theorem radial_second {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (he : ‖e‖ = 1) (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    deriv (deriv (radialK k p e)) r +
        deriv (radialK k p e) r * ∑ i, radialT X p e i r / radialY X p e i r =
      radialK k p e r *
        (radialK k p e r ^ 2 + ∑ i, radialN X p e i r ^ 2 / radialY X p e i r ^ 2 - e ^ 2 * L) := by
  have hz := mem_ball_radial p he hr
  have hsec := h.second (p + e * (r : ℂ)) hz hreg
  have hd1 : deriv (radialK k p e) r = e ^ 2 * deriv k (p + e * (r : ℂ)) :=
    (hasDerivAt_radialK he h.toTraceSystem hr).deriv
  have hd2 : deriv (deriv (radialK k p e)) r = e ^ 3 * deriv (deriv k) (p + e * (r : ℂ)) :=
    (hasDerivAt_deriv_radialK he h.toTraceSystem hr).deriv
  rw [hd1, hd2]
  have hsumT : ∑ i, radialT X p e i r / radialY X p e i r =
      e * ∑ i, (X i).t (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [radialT, radialY, mul_div_assoc]
  have hsumN : ∑ i, radialN X p e i r ^ 2 / radialY X p e i r ^ 2 =
      e ^ 2 * ∑ i, (X i).n (p + e * (r : ℂ)) ^ 2 / (X i).y (p + e * (r : ℂ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [radialN, radialY]
    ring
  rw [hsumT, hsumN]
  calc
    e ^ 3 * deriv (deriv k) (p + e * (r : ℂ)) +
        e ^ 2 * deriv k (p + e * (r : ℂ)) *
          (e * ∑ i, (X i).t (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ)))
      = e ^ 3 * (deriv (deriv k) (p + e * (r : ℂ)) +
          deriv k (p + e * (r : ℂ)) *
            ∑ i, (X i).t (p + e * (r : ℂ)) / (X i).y (p + e * (r : ℂ))) := by ring
    _ = e ^ 3 * (k (p + e * (r : ℂ)) *
          (k (p + e * (r : ℂ)) ^ 2 +
            ∑ i, (X i).n (p + e * (r : ℂ)) ^ 2 / (X i).y (p + e * (r : ℂ)) ^ 2 - L)) := by
        rw [hsec]
    _ = radialK k p e r *
          (radialK k p e r ^ 2 +
            e ^ 2 * ∑ i, (X i).n (p + e * (r : ℂ)) ^ 2 / (X i).y (p + e * (r : ℂ)) ^ 2 -
            e ^ 2 * L) := by
        simp only [radialK]
        ring

theorem tendsto_mul_radialK {k : ℂ → ℂ} {p e : ℂ} (hd : RadialDecay k p e) :
    Tendsto (fun r : ℝ => (r : ℂ) * radialK k p e r) (𝓝[>] 0) (𝓝 0) := by
  have h := hd.const_mul e
  simpa [radialK, mul_left_comm] using h

theorem tendsto_mul_norm_radialK {k : ℂ → ℂ} {p e : ℂ} (hd : RadialDecay k p e) :
    Tendsto (fun r : ℝ => r * ‖radialK k p e r‖) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_mul_radialK hd).norm
  rw [norm_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-!
## Isolated zeros of `(X i).y` along the radial ray
-/

theorem analyticOnNhd_triple_y {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {U : Set ℂ}
    (hU : IsOpen U) (ht : TraceSystem c k X U) (i : Fin m) :
    AnalyticOnNhd ℂ (X i).y U := by
  have hdiff : DifferentiableOn ℂ (X i).y U :=
    fun z hz => ((ht.lin i).dy z hz).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd hU

theorem eventually_ne_zero_nhdsNE_triple_y {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {z₀ : ℂ} {R : ℝ} (ht : TraceSystem c k X (Metric.ball z₀ R)) (i : Fin m)
    {w : ℂ} (hw : w ∈ Metric.ball z₀ R) :
    ∀ᶠ z in 𝓝[≠] w, (X i).y z ≠ 0 := by
  have hana := analyticOnNhd_triple_y isOpen_ball ht i
  rcases (hana w hw).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    rcases ht.nonzero i with ⟨z₁, hz₁, hnz₁⟩
    have hall := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z₀ R).isPreconnected hw hzero
    exact hnz₁ (hall hz₁)
  · exact hne

theorem eventually_ne_zero_nhdsNE_radialY {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R)) (i : Fin m)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) (2 * R)) :
    ∀ᶠ r in 𝓝[≠] r₀, radialY X p e i r ≠ 0 := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hw := mem_ball_radial p he hr₀
  have hne := eventually_ne_zero_nhdsNE_triple_y ht i hw
  have hcont : Continuous (fun r : ℝ => p + e * (r : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have htend : Tendsto (fun r : ℝ => p + e * (r : ℂ)) (𝓝[≠] r₀) (𝓝[≠] (p + e * (r₀ : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    intro heq
    apply hr
    have hmul : e * (r : ℂ) = e * (r₀ : ℂ) := add_left_cancel heq
    exact Complex.ofReal_injective (mul_left_cancel₀ he0 hmul)
  exact htend.eventually hne

theorem eventually_regular_nhdsNE_radial {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) (2 * R)) :
    ∀ᶠ (r : ℝ) in 𝓝[≠] r₀, Regular X (p + e * (r : ℂ)) := by
  change ∀ᶠ (r : ℝ) in 𝓝[≠] r₀, ∀ i, (X i).y (p + e * (r : ℂ)) ≠ 0
  rw [Filter.eventually_all]
  intro i
  exact eventually_ne_zero_nhdsNE_radialY he ht i hr₀

theorem exists_radialY_ne_zero {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R)) (i : Fin m) :
    ∃ r ∈ Ioo (0 : ℝ) (2 * R), radialY X p e i r ≠ 0 := by
  have hRmem : R ∈ Ioo (0 : ℝ) (2 * R) := ⟨hR, by linarith⟩
  have hmem : ∀ᶠ r in 𝓝[≠] R, r ∈ Ioo (0 : ℝ) (2 * R) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hRmem)
  have hev : ∀ᶠ r in 𝓝[≠] R, r ∈ Ioo (0 : ℝ) (2 * R) ∧ radialY X p e i r ≠ 0 :=
    hmem.and (eventually_ne_zero_nhdsNE_radialY he ht i hRmem)
  rcases hev.exists with ⟨r, hr, hne⟩
  exact ⟨r, hr, hne⟩

/-!
## 1D Calculus Helpers: Complex MVT, Improper Power Bounds, and Gronwall Uniqueness
-/

theorem norm_sub_le_of_hasDerivAt_le {f f' : ℝ → ℂ} {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ g' x) :
    ‖f b - f a‖ ≤ g b - g a := by
  by_cases hzero : f b - f a = 0
  · rw [hzero, norm_zero]
    have hmono : MonotoneOn g (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc a b)
        (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (norm_nonneg (f' x)).trans (hbound x hx)
    linarith [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
  · set w := f b - f a
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
    set ξ : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
    have hξnorm : ‖ξ‖ = 1 := by
      simp only [ξ, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w)]
      exact div_self hw
    have hξw : (ξ * w).re = ‖w‖ := by
      have hmul : starRingEnd ℂ w * w = (‖w‖ : ℂ) ^ 2 := Complex.conj_mul' w
      have h1 : ξ * w = (‖w‖ : ℂ) ^ 2 / (‖w‖ : ℂ) := by
        simp only [ξ, div_mul_eq_mul_div, hmul]
      have h2 : (‖w‖ : ℂ) ^ 2 / (‖w‖ : ℂ) = (‖w‖ : ℂ) := by
        rw [sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hw)]
      rw [h1, h2, Complex.ofReal_re]
    set φ : ℝ → ℝ := fun x => g x - (ξ * f x).re
    have hφderiv : ∀ x ∈ Icc a b, HasDerivAt φ (g' x - (ξ * f' x).re) x := by
      intro x hx
      have h1 : HasDerivAt (fun t => ξ * f t) (ξ * f' x) x := (hf x hx).const_mul ξ
      have h2 : HasDerivAt (fun t => (ξ * f t).re) (ξ * f' x).re x :=
        hasDerivAt_complex_re h1
      exact (hg x hx).sub h2
    have hmono : MonotoneOn φ (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun x => g' x - (ξ * f' x).re) (convex_Icc a b)
        (fun x hx => (hφderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hφderiv x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hre : (ξ * f' x).re ≤ ‖f' x‖ := by
          calc
            (ξ * f' x).re ≤ ‖ξ * f' x‖ := Complex.re_le_norm _
            _ = ‖ξ‖ * ‖f' x‖ := norm_mul _ _
            _ = ‖f' x‖ := by rw [hξnorm, one_mul]
        linarith [hbound x hx]
    have hle := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hdiff : (ξ * f b).re - (ξ * f a).re = ‖w‖ := by
      rw [← Complex.sub_re, ← mul_sub, hξw]
    dsimp [φ] at hle
    linarith

theorem eq_const_of_hasDerivAt_zero {f : ℝ → ℂ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) {r s : ℝ}
    (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) : f r = f s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr (le_of_not_ge hrs)).symm
  have hsub : Icc r s ⊆ Ioo a b := Icc_subset_Ioo hr.1 hs.2
  have hle := norm_sub_le_of_hasDerivAt_le hrs
    (fun x hx => hf x (hsub hx))
    (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun _ _ => by simp)
  simpa [sub_eq_zero, eq_comm] using hle

theorem exists_tendsto_and_bound_of_hasDerivAt_le_rpow {f f' : ℝ → ℂ} {r₁ C γ : ℝ}
    (hr₁ : 0 < r₁) (hC : 0 ≤ C) (hγ : -1 < γ)
    (hf : ∀ x ∈ Ioo 0 r₁, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo 0 r₁, ‖f' x‖ ≤ C * x ^ γ) :
    ∃ L : ℂ, Tendsto f (𝓝[>] 0) (𝓝 L) ∧
      ∀ x ∈ Ioo 0 r₁, ‖f x - L‖ ≤ (C / (γ + 1)) * x ^ (γ + 1) := by
  have hγ1 : 0 < γ + 1 := by linarith
  set g : ℝ → ℝ := fun x => (C / (γ + 1)) * x ^ (γ + 1)
  have hgderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (C * x ^ γ) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ (γ + 1)) ((γ + 1) * x ^ (γ + 1 - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hx.ne')
    have h2 := h1.const_mul (C / (γ + 1))
    refine h2.congr_deriv ?_
    have hne : γ + 1 ≠ 0 := hγ1.ne'
    rw [add_sub_cancel_right, ← mul_assoc, div_mul_cancel₀ _ hne]
  have hdiff_bound : ∀ ⦃r s : ℝ⦄, 0 < r → r ≤ s → s < r₁ → ‖f s - f r‖ ≤ g s - g r := by
    intro r s hr hrs hs
    have hsub : Icc r s ⊆ Ioo 0 r₁ := Icc_subset_Ioo hr hs
    exact norm_sub_le_of_hasDerivAt_le hrs
      (fun x hx => hf x (hsub hx))
      (fun x hx => hgderiv x (hsub hx).1)
      (fun x hx => hbound x (hsub (Ioo_subset_Icc_self hx)))
  have hgtend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (γ + 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hγ1.ne'] using
        (Real.continuousAt_rpow_const 0 (γ + 1) (Or.inr hγ1.le)).tendsto
    simpa [g] using (h0.mono_left nhdsWithin_le_nhds).const_mul (C / (γ + 1))
  have hcauchy : Cauchy (map f (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hev1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < r₁ :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hr₁) (fun _ hx => hx.2)
    have hev2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), dist (g x) 0 < ε / 2 :=
      Metric.tendsto_nhds.mp hgtend (ε / 2) (half_pos hε)
    rcases exists_Ioo_of_eventually_nhdsGT (hev1.and hev2) with ⟨δ, hδ, hδsub⟩
    refine ⟨f '' Ioo 0 δ, Filter.image_mem_map (Ioo_mem_nhdsGT hδ), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hx' := hδsub x hx
    have hy' := hδsub y hy
    have hgx : 0 ≤ g x := mul_nonneg (div_nonneg hC hγ1.le) (Real.rpow_nonneg hx.1.le _)
    have hgy : 0 ≤ g y := mul_nonneg (div_nonneg hC hγ1.le) (Real.rpow_nonneg hy.1.le _)
    have hgxlt : g x < ε / 2 := by simpa [Real.dist_eq, abs_of_nonneg hgx] using hx'.2
    have hgylt : g y < ε / 2 := by simpa [Real.dist_eq, abs_of_nonneg hgy] using hy'.2
    rcases le_total x y with hxy | hyx
    · rw [dist_comm, dist_eq_norm]
      linarith [hdiff_bound hx.1 hxy hy'.1]
    · rw [dist_eq_norm]
      linarith [hdiff_bound hy.1 hyx hx'.1]
  rcases cauchy_map_iff_exists_tendsto.mp hcauchy with ⟨L, hL⟩
  refine ⟨L, hL, fun s hs => ?_⟩
  have hlhs : Tendsto (fun r => ‖f s - f r‖) (𝓝[>] 0) (𝓝 ‖f s - L‖) :=
    (tendsto_const_nhds.sub hL).norm
  have hrhs : Tendsto (fun r => g s - g r) (𝓝[>] 0) (𝓝 (g s - 0)) :=
    tendsto_const_nhds.sub hgtend
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖f s - f r‖ ≤ g s - g r := by
    filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
    exact hdiff_bound hr.1 hr.2.le hs.2
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs hle
  simpa [g] using hlim

theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * ((f x).re * f'.re + (f x).im * f'.im)) x := by
  have heq : (fun t => ‖f t‖ ^ 2) = (fun t => (f t).re ^ 2 + (f t).im ^ 2) := by
    ext t
    simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq (f t)).symm
  rw [heq]
  have hre : HasDerivAt (fun t => (f t).re) f'.re x := hasDerivAt_complex_re hf
  have him : HasDerivAt (fun t => (f t).im) f'.im x := hasDerivAt_complex_im hf
  convert (hre.pow 2).add (him.pow 2) using 1
  ring

theorem abs_re_mul_add_im_mul_le (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have h : z.re * w.re + z.im * w.im = (starRingEnd ℂ z * w).re := by
    simp [Complex.mul_re]
  rw [h]
  calc
    |(starRingEnd ℂ z * w).re| ≤ ‖starRingEnd ℂ z * w‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ := by rw [norm_mul, RCLike.norm_conj]

/-- Compact-interval Gronwall uniqueness for the radial linear ODE. -/
theorem RadialLinearSol.eq_zero_of_eq_zero_at {c : ℂ} {K y t n : ℝ → ℂ} {a b r₀ : ℝ}
    (hsol : RadialLinearSol c K y t n (Ioo a b))
    (hK : ContinuousOn K (Ioo a b))
    (hr₀ : r₀ ∈ Ioo a b) (hy₀ : y r₀ = 0) (ht₀ : t r₀ = 0) (hn₀ : n r₀ = 0) :
    ∀ r ∈ Ioo a b, y r = 0 ∧ t r = 0 ∧ n r = 0 := by
  intro r hr
  set u := min r r₀
  set v := max r r₀
  have huv_sub : Icc u v ⊆ Ioo a b := Icc_subset_Ioo (lt_min hr.1 hr₀.1) (max_lt hr.2 hr₀.2)
  have hKcomp : IsCompact (Icc u v) := isCompact_Icc
  rcases hKcomp.exists_bound_of_continuousOn (hK.mono huv_sub) with ⟨MK, hMK⟩
  have hMK0 : 0 ≤ MK := by
    have h0 := hMK r₀ ⟨min_le_right _ _, le_max_right _ _⟩
    exact (norm_nonneg _).trans h0
  set C : ℝ := 2 * MK + 1 + ‖c‖
  set E : ℝ → ℝ := fun x => ‖y x‖ ^ 2 + ‖t x‖ ^ 2 + ‖n x‖ ^ 2
  have hE0 : E r₀ = 0 := by simp [E, hy₀, ht₀, hn₀]
  have hEnonneg : ∀ x, 0 ≤ E x := fun x => by positivity
  have hEderiv : ∀ x ∈ Icc u v,
      ∃ E' : ℝ, HasDerivAt E E' x ∧ |E'| ≤ C * E x := by
    intro x hx
    have hx' := huv_sub hx
    have hdy := hasDerivAt_norm_sq_complex (hsol.dy x hx')
    have hdt := hasDerivAt_norm_sq_complex (hsol.dt x hx')
    have hdn := hasDerivAt_norm_sq_complex (hsol.dn x hx')
    set d₁ := 2 * ((y x).re * (t x).re + (y x).im * (t x).im)
    set d₂ := 2 * ((t x).re * (K x * n x - c * y x).re + (t x).im * (K x * n x - c * y x).im)
    set d₃ := 2 * ((n x).re * (-K x * t x).re + (n x).im * (-K x * t x).im)
    refine ⟨d₁ + d₂ + d₃, (hdy.add hdt).add hdn, ?_⟩
    have hb1 : |d₁| ≤ ‖y x‖ ^ 2 + ‖t x‖ ^ 2 := by
      have h1 := abs_re_mul_add_im_mul_le (y x) (t x)
      dsimp [d₁]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (‖y x‖ - ‖t x‖)]
    have hb2 : |d₂| ≤ 2 * MK * ‖t x‖ * ‖n x‖ + ‖c‖ * (‖t x‖ ^ 2 + ‖y x‖ ^ 2) := by
      have h1 := abs_re_mul_add_im_mul_le (t x) (K x * n x - c * y x)
      have h2 : ‖K x * n x - c * y x‖ ≤ MK * ‖n x‖ + ‖c‖ * ‖y x‖ := by
        calc
          ‖K x * n x - c * y x‖ ≤ ‖K x * n x‖ + ‖c * y x‖ := norm_sub_le _ _
          _ = ‖K x‖ * ‖n x‖ + ‖c‖ * ‖y x‖ := by rw [norm_mul, norm_mul]
          _ ≤ MK * ‖n x‖ + ‖c‖ * ‖y x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hMK x hx) (norm_nonneg _)) le_rfl
      have h3 : ‖t x‖ * ‖K x * n x - c * y x‖ ≤
          ‖t x‖ * (MK * ‖n x‖ + ‖c‖ * ‖y x‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      calc
        |d₂| = 2 * |(t x).re * (K x * n x - c * y x).re +
            (t x).im * (K x * n x - c * y x).im| := by
          rw [show d₂ = 2 * ((t x).re * (K x * n x - c * y x).re +
            (t x).im * (K x * n x - c * y x).im) from rfl,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        _ ≤ 2 * (‖t x‖ * ‖K x * n x - c * y x‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 2 * MK * ‖t x‖ * ‖n x‖ + ‖c‖ * (‖t x‖ ^ 2 + ‖y x‖ ^ 2) := by
          nlinarith [h3, mul_nonneg (norm_nonneg c) (sq_nonneg (‖t x‖ - ‖y x‖))]
    have hb3 : |d₃| ≤ 2 * MK * ‖t x‖ * ‖n x‖ := by
      have h1 := abs_re_mul_add_im_mul_le (n x) (-K x * t x)
      have h2 : ‖-K x * t x‖ ≤ MK * ‖t x‖ := by
        rw [norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_right (hMK x hx) (norm_nonneg _)
      have h3 : ‖n x‖ * ‖-K x * t x‖ ≤ ‖n x‖ * (MK * ‖t x‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      dsimp [d₃]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    have htri : |d₁ + d₂ + d₃| ≤ |d₁| + |d₂| + |d₃| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h4 : 4 * MK * ‖t x‖ * ‖n x‖ ≤ 2 * MK * (‖t x‖ ^ 2 + ‖n x‖ ^ 2) := by
      nlinarith [hMK0, sq_nonneg (‖t x‖ - ‖n x‖)]
    have hE_def : C * E x = (2 * MK + 1 + ‖c‖) * (‖y x‖ ^ 2 + ‖t x‖ ^ 2 + ‖n x‖ ^ 2) := rfl
    rw [hE_def]
    nlinarith [norm_nonneg c, sq_nonneg ‖y x‖, sq_nonneg ‖t x‖, sq_nonneg ‖n x‖]
  have hEr : E r ≤ 0 := by
    rcases le_total r₀ r with hle | hle
    · have hu : u = r₀ := min_eq_right hle
      have hv : v = r := max_eq_left hle
      set ψ : ℝ → ℝ := fun x => -(Real.exp (-C * (x - r₀)) * E x)
      have hψ : ∀ x ∈ Icc u v, ∃ ψ', HasDerivAt ψ ψ' x ∧ 0 ≤ ψ' := by
        intro x hx
        rcases hEderiv x hx with ⟨E', hE', hbE'⟩
        have hlin : HasDerivAt (fun s => -C * (s - r₀)) (-C) x := by
          simpa using ((hasDerivAt_id x).sub_const r₀).const_mul (-C)
        have hexp : HasDerivAt (fun s => Real.exp (-C * (s - r₀)))
            (Real.exp (-C * (x - r₀)) * (-C)) x := hlin.exp
        refine ⟨_, (hexp.mul hE').neg, ?_⟩
        have hpos : 0 < Real.exp (-C * (x - r₀)) := Real.exp_pos _
        have hle' : E' ≤ C * E x := (le_abs_self E').trans hbE'
        nlinarith
      have hmono : MonotoneOn ψ (Icc u v) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun x => if hx : x ∈ Icc u v then (hψ x hx).choose else 0)
          (convex_Icc u v)
          (fun x hx => (hψ x hx).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hx' := Ioo_subset_Icc_self hx
          simp only [hx', ↓reduceDIte]
          exact (hψ x hx').choose_spec.1.hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' := Ioo_subset_Icc_self hx
          simp only [hx', ↓reduceDIte]
          exact (hψ x hx').choose_spec.2
      have hcomp := hmono ⟨le_rfl, hu ▸ hv ▸ hle⟩ ⟨hu ▸ hv ▸ hle, le_rfl⟩ (hu ▸ hv ▸ hle)
      rw [hu, hv] at hcomp
      dsimp [ψ] at hcomp
      rw [hE0, mul_zero, neg_zero] at hcomp
      have hpos : 0 < Real.exp (-C * (r - r₀)) := Real.exp_pos _
      nlinarith
    · have hu : u = r := min_eq_left hle
      have hv : v = r₀ := max_eq_right hle
      set ψ : ℝ → ℝ := fun x => Real.exp (C * (x - r₀)) * E x
      have hψ : ∀ x ∈ Icc u v, ∃ ψ', HasDerivAt ψ ψ' x ∧ 0 ≤ ψ' := by
        intro x hx
        rcases hEderiv x hx with ⟨E', hE', hbE'⟩
        have hlin : HasDerivAt (fun s => C * (s - r₀)) C x := by
          simpa using ((hasDerivAt_id x).sub_const r₀).const_mul C
        have hexp : HasDerivAt (fun s => Real.exp (C * (s - r₀)))
            (Real.exp (C * (x - r₀)) * C) x := hlin.exp
        refine ⟨_, hexp.mul hE', ?_⟩
        have hpos : 0 < Real.exp (C * (x - r₀)) := Real.exp_pos _
        have hge' : -C * E x ≤ E' := by linarith [(neg_le_abs E'), hbE']
        nlinarith
      have hmono : MonotoneOn ψ (Icc u v) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun x => if hx : x ∈ Icc u v then (hψ x hx).choose else 0)
          (convex_Icc u v)
          (fun x hx => (hψ x hx).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hx' := Ioo_subset_Icc_self hx
          simp only [hx', ↓reduceDIte]
          exact (hψ x hx').choose_spec.1.hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' := Ioo_subset_Icc_self hx
          simp only [hx', ↓reduceDIte]
          exact (hψ x hx').choose_spec.2
      have hcomp := hmono ⟨le_rfl, hu ▸ hv ▸ hle⟩ ⟨hu ▸ hv ▸ hle, le_rfl⟩ (hu ▸ hv ▸ hle)
      rw [hu, hv] at hcomp
      dsimp [ψ] at hcomp
      rw [hE0, mul_zero] at hcomp
      have hpos : 0 < Real.exp (C * (r - r₀)) := Real.exp_pos _
      nlinarith
  have hEeq : E r = 0 := le_antisymm hEr (hEnonneg r)
  have hy0 : ‖y r‖ ^ 2 = 0 := by
    dsimp [E] at hEeq; nlinarith [sq_nonneg ‖y r‖, sq_nonneg ‖t r‖, sq_nonneg ‖n r‖]
  have ht0 : ‖t r‖ ^ 2 = 0 := by
    dsimp [E] at hEeq; nlinarith [sq_nonneg ‖y r‖, sq_nonneg ‖t r‖, sq_nonneg ‖n r‖]
  have hn0 : ‖n r‖ ^ 2 = 0 := by
    dsimp [E] at hEeq; nlinarith [sq_nonneg ‖y r‖, sq_nonneg ‖t r‖, sq_nonneg ‖n r‖]
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hy0),
    norm_eq_zero.mp (sq_eq_zero_iff.mp ht0),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)⟩

/-!
## Phase function `radialPhase` and Gronwall `O(r^(-η))` bounds
-/

theorem radialPhase_ne_zero (k : ℂ → ℂ) (p e : ℂ) (R r : ℝ) :
    radialPhase k p e R r ≠ 0 :=
  Complex.exp_ne_zero _

theorem hasDerivAt_radialPhase {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (radialPhase k p e R)
      (Complex.I * radialK k p e r * radialPhase k p e R r) r := by
  have hcont := continuousOn_radialK he ht
  have hRmem : R ∈ Ioo (0 : ℝ) (2 * R) := ⟨hR, by linarith⟩
  have hsub : [[R, r]] ⊆ Ioo (0 : ℝ) (2 * R) :=
    uIcc_subset_Ioo_of_mem hRmem hr
  have hint : IntervalIntegrable (radialK k p e) volume R r :=
    (hcont.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (radialK k p e) r :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds hr)
  have hmeas : StronglyMeasurableAtFilter (radialK k p e) (𝓝 r) :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo r hr
  have hftc : HasDerivAt (fun u => ∫ ρ in R..u, radialK k p e ρ) (radialK k p e r) r :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hmul : HasDerivAt (fun u => Complex.I * ∫ ρ in R..u, radialK k p e ρ)
      (Complex.I * radialK k p e r) r := hftc.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).scomp r hmul
  change HasDerivAt (radialPhase k p e R) _ r at hexp
  refine hexp.congr_deriv ?_
  rw [smul_eq_mul, radialPhase, mul_assoc]

theorem hasDerivAt_inv_radialPhase {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (fun u => (radialPhase k p e R u)⁻¹)
      (-Complex.I * radialK k p e r * (radialPhase k p e R r)⁻¹) r := by
  have hp := hasDerivAt_radialPhase hR he ht hr
  have hinv := hp.inv (radialPhase_ne_zero k p e R r)
  refine hinv.congr_deriv ?_
  have hne := radialPhase_ne_zero k p e R r
  field_simp [hne]

theorem norm_radialPhase_div_le {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) :
    ∃ r₁ ∈ Ioo (0 : ℝ) R, ∀ ⦃ρ r : ℝ⦄, 0 < ρ → ρ ≤ r → r ≤ r₁ →
      ‖radialPhase k p e R ρ / radialPhase k p e R r‖ ≤ (r / ρ) ^ η ∧
      ‖radialPhase k p e R r / radialPhase k p e R ρ‖ ≤ (r / ρ) ^ η := by
  have hlim := Metric.tendsto_nhds.mp (tendsto_mul_norm_radialK hd) η hη
  rcases exists_Ioo_of_eventually_nhdsGT hlim with ⟨δ, hδ, hδbound⟩
  set r₁ := min (R / 2) (δ / 2)
  have hr₁pos : 0 < r₁ := lt_min (half_pos hR) (half_pos hδ)
  have hr₁ltR : r₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  refine ⟨r₁, ⟨hr₁pos, hr₁ltR⟩, ?_⟩
  intro ρ r hρ hρr hrr₁
  have hKbound : ∀ u ∈ Icc ρ r, ‖radialK k p e u‖ ≤ η / u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hρ hu.1
    have hu_ltδ : u < δ :=
      lt_of_le_of_lt (hu.2.trans hrr₁) ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hd_u := hδbound u ⟨hu_pos, hu_ltδ⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hu_pos.le (norm_nonneg _))] at hd_u
    exact (le_div_iff₀ hu_pos).mpr (by linarith)
  set φ : ℝ → ℝ := fun u => (Complex.I * ∫ t in R..u, radialK k p e t).re
  have hφderiv : ∀ u ∈ Icc ρ r, HasDerivAt φ (Complex.I * radialK k p e u).re u := by
    intro u hu
    have humem : u ∈ Ioo (0 : ℝ) (2 * R) :=
      ⟨lt_of_lt_of_le hρ hu.1, lt_of_le_of_lt (hu.2.trans hrr₁) (hr₁ltR.trans (by linarith))⟩
    have hcont := continuousOn_radialK he ht
    have hRmem : R ∈ Ioo (0 : ℝ) (2 * R) := ⟨hR, by linarith⟩
    have hint : IntervalIntegrable (radialK k p e) volume R u :=
      (hcont.mono (uIcc_subset_Ioo_of_mem hRmem humem)).intervalIntegrable
    have hcontAt : ContinuousAt (radialK k p e) u :=
      hcont.continuousAt (isOpen_Ioo.mem_nhds humem)
    have hmeas : StronglyMeasurableAtFilter (radialK k p e) (𝓝 u) :=
      hcont.stronglyMeasurableAtFilter isOpen_Ioo u humem
    have hftc : HasDerivAt (fun s => ∫ t in R..s, radialK k p e t) (radialK k p e u) u :=
      intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
    exact hasDerivAt_complex_re (hftc.const_mul Complex.I)
  have hnorm_div : ∀ a b : ℝ,
      ‖radialPhase k p e R a / radialPhase k p e R b‖ = Real.exp (φ a - φ b) := by
    intro a b
    rw [norm_div, radialPhase, radialPhase, Complex.norm_exp, Complex.norm_exp, ← Real.exp_sub]
  have hlog : ∀ u ∈ Icc ρ r, HasDerivAt (fun s => η * Real.log s) (η / u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hρ hu.1
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu_pos.ne').const_mul η
  have hmono1 : MonotoneOn (fun u => φ u + η * Real.log u) (Icc ρ r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => (Complex.I * radialK k p e u).re + η / u)
      (convex_Icc ρ r)
      (fun u hu => ((hφderiv u hu).add (hlog u hu)).continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact ((hφderiv u (Ioo_subset_Icc_self hu)).add
        (hlog u (Ioo_subset_Icc_self hu))).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      have h1 : -‖radialK k p e u‖ ≤ (Complex.I * radialK k p e u).re := by
        have habs := Complex.abs_re_le_norm (Complex.I * radialK k p e u)
        rw [norm_mul, Complex.norm_I, one_mul] at habs
        exact neg_le_of_abs_le habs
      linarith [hKbound u hu']
  have hmono2 : MonotoneOn (fun u => -φ u + η * Real.log u) (Icc ρ r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => -(Complex.I * radialK k p e u).re + η / u)
      (convex_Icc ρ r)
      (fun u hu => ((hφderiv u hu).neg.add (hlog u hu)).continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact ((hφderiv u (Ioo_subset_Icc_self hu)).neg.add
        (hlog u (Ioo_subset_Icc_self hu))).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      have h1 : (Complex.I * radialK k p e u).re ≤ ‖radialK k p e u‖ := by
        have habs := Complex.abs_re_le_norm (Complex.I * radialK k p e u)
        rw [norm_mul, Complex.norm_I, one_mul] at habs
        exact le_of_abs_le habs
      linarith [hKbound u hu']
  have hrpos : 0 < r := lt_of_lt_of_le hρ hρr
  have hdiv_pos : 0 < r / ρ := div_pos hrpos hρ
  have hexp_rpow : Real.exp (η * (Real.log r - Real.log ρ)) = (r / ρ) ^ η := by
    rw [← Real.log_div hrpos.ne' hρ.ne', Real.rpow_def_of_pos hdiv_pos, mul_comm]
  constructor
  · rw [hnorm_div, ← hexp_rpow]
    apply Real.exp_le_exp.mpr
    have hle := hmono1 (left_mem_Icc.mpr hρr) (right_mem_Icc.mpr hρr) hρr
    linarith
  · rw [hnorm_div, ← hexp_rpow]
    apply Real.exp_le_exp.mpr
    have hle := hmono2 (left_mem_Icc.mpr hρr) (right_mem_Icc.mpr hρr) hρr
    linarith

theorem norm_radialPhase_bound {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialPhase k p e R r‖ ≤ C * r ^ (-η) ∧
      ‖(radialPhase k p e R r)⁻¹‖ ≤ C * r ^ (-η) := by
  rcases norm_radialPhase_div_le hR he ht hd hη with ⟨r₁, hr₁, hdiv⟩
  set M := max ‖radialPhase k p e R r₁‖ ‖(radialPhase k p e R r₁)⁻¹‖
  set C := M * r₁ ^ η + 1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hCpos : 0 < C := by
    have : 0 ≤ M * r₁ ^ η := mul_nonneg hM0 (Real.rpow_nonneg hr₁.1.le _)
    linarith
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁.1] with r hr
  have hb := hdiv hr.1 hr.2.le le_rfl
  have hrpow : (r₁ / r) ^ η = r₁ ^ η * r ^ (-η) := by
    rw [div_eq_mul_inv, Real.mul_rpow hr₁.1.le (inv_nonneg.mpr hr.1.le),
      Real.inv_rpow hr.1.le, Real.rpow_neg hr.1.le]
  have hrpow_pos : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr.1.le _
  have hrpow_div_pos : 0 ≤ (r₁ / r) ^ η := Real.rpow_nonneg (div_nonneg hr₁.1.le hr.1.le) _
  constructor
  · have h1 : ‖radialPhase k p e R r‖ =
        ‖radialPhase k p e R r / radialPhase k p e R r₁‖ * ‖radialPhase k p e R r₁‖ := by
      rw [← norm_mul, div_mul_cancel₀ _ (radialPhase_ne_zero k p e R r₁)]
    rw [h1]
    calc
      ‖radialPhase k p e R r / radialPhase k p e R r₁‖ * ‖radialPhase k p e R r₁‖
        ≤ (r₁ / r) ^ η * M :=
          mul_le_mul hb.1 (le_max_left _ _) (norm_nonneg _) hrpow_div_pos
      _ = (M * r₁ ^ η) * r ^ (-η) := by rw [hrpow]; ring
      _ ≤ C * r ^ (-η) := by dsimp [C]; nlinarith
  · have h1 : ‖(radialPhase k p e R r)⁻¹‖ =
        ‖radialPhase k p e R r₁ / radialPhase k p e R r‖ * ‖(radialPhase k p e R r₁)⁻¹‖ := by
      rw [← norm_mul, div_eq_mul_inv, mul_right_comm,
        mul_inv_cancel₀ (radialPhase_ne_zero k p e R r₁), one_mul]
    rw [h1]
    calc
      ‖radialPhase k p e R r₁ / radialPhase k p e R r‖ * ‖(radialPhase k p e R r₁)⁻¹‖
        ≤ (r₁ / r) ^ η * M :=
          mul_le_mul hb.2 (le_max_right _ _) (norm_nonneg _) hrpow_div_pos
      _ = (M * r₁ ^ η) * r ^ (-η) := by rw [hrpow]; ring
      _ ≤ C * r ^ (-η) := by dsimp [C]; nlinarith

/-- Gronwall `O(r^(-η))` estimate near `0⁺` for any radial linear solution. -/
theorem RadialLinearSol.bound_rpow {c : ℂ} {K y t n : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hsol : RadialLinearSol c K y t n (Ioo 0 (2 * R)))
    (hd : Tendsto (fun r : ℝ => r * ‖K r‖) (𝓝[>] 0) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ r₁ ∈ Ioo (0 : ℝ) R, ∀ r ∈ Ioo 0 r₁,
      ‖y r‖ ≤ C * r ^ (-η) ∧ ‖t r‖ ≤ C * r ^ (-η) ∧ ‖n r‖ ≤ C * r ^ (-η) := by
  have hlim1 : Tendsto (fun r : ℝ => r * (2 * ‖K r‖ + 1 + ‖c‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 2 * (r * ‖K r‖) + r * (1 + ‖c‖)) (𝓝[>] 0)
        (𝓝 (2 * 0 + 0 * (1 + ‖c‖))) := by
      refine (hd.const_mul 2).add ?_
      exact ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (1 + ‖c‖)
    have h2 : Tendsto (fun r : ℝ => 2 * (r * ‖K r‖) + r * (1 + ‖c‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1
    exact h2.congr (fun r => by ring)
  rcases exists_Ioo_of_eventually_nhdsGT
      (Metric.tendsto_nhds.mp hlim1 (2 * η) (by positivity)) with ⟨δ, hδ, hδbound⟩
  set r₁ := min (R / 2) (δ / 2)
  have hr₁pos : 0 < r₁ := lt_min (half_pos hR) (half_pos hδ)
  have hr₁ltR : r₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  set E : ℝ → ℝ := fun u => ‖y u‖ ^ 2 + ‖t u‖ ^ 2 + ‖n u‖ ^ 2 + 1
  have hEpos : ∀ u, 1 ≤ E u := fun u => by
    dsimp [E]; nlinarith [sq_nonneg ‖y u‖, sq_nonneg ‖t u‖, sq_nonneg ‖n u‖]
  have hEderiv : ∀ u ∈ Ioo (0 : ℝ) (2 * R),
      ∃ E' : ℝ, HasDerivAt E E' u ∧ |E'| ≤ (2 * ‖K u‖ + 1 + ‖c‖) * E u := by
    intro u hu
    have hdy := hasDerivAt_norm_sq_complex (hsol.dy u hu)
    have hdt := hasDerivAt_norm_sq_complex (hsol.dt u hu)
    have hdn := hasDerivAt_norm_sq_complex (hsol.dn u hu)
    set d₁ := 2 * ((y u).re * (t u).re + (y u).im * (t u).im)
    set d₂ := 2 * ((t u).re * (K u * n u - c * y u).re + (t u).im * (K u * n u - c * y u).im)
    set d₃ := 2 * ((n u).re * (-K u * t u).re + (n u).im * (-K u * t u).im)
    refine ⟨d₁ + d₂ + d₃, ((hdy.add hdt).add hdn).add_const (1 : ℝ), ?_⟩
    have hb1 : |d₁| ≤ ‖y u‖ ^ 2 + ‖t u‖ ^ 2 := by
      have h1 := abs_re_mul_add_im_mul_le (y u) (t u)
      dsimp [d₁]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (‖y u‖ - ‖t u‖)]
    have hb2 : |d₂| ≤ 2 * ‖K u‖ * ‖t u‖ * ‖n u‖ + ‖c‖ * (‖t u‖ ^ 2 + ‖y u‖ ^ 2) := by
      have h1 := abs_re_mul_add_im_mul_le (t u) (K u * n u - c * y u)
      have h2 : ‖K u * n u - c * y u‖ ≤ ‖K u‖ * ‖n u‖ + ‖c‖ * ‖y u‖ := by
        calc
          ‖K u * n u - c * y u‖ ≤ ‖K u * n u‖ + ‖c * y u‖ := norm_sub_le _ _
          _ = ‖K u‖ * ‖n u‖ + ‖c‖ * ‖y u‖ := by rw [norm_mul, norm_mul]
      have h3 : ‖t u‖ * ‖K u * n u - c * y u‖ ≤
          ‖t u‖ * (‖K u‖ * ‖n u‖ + ‖c‖ * ‖y u‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      calc
        |d₂| = 2 * |(t u).re * (K u * n u - c * y u).re +
            (t u).im * (K u * n u - c * y u).im| := by
          rw [show d₂ = 2 * ((t u).re * (K u * n u - c * y u).re +
            (t u).im * (K u * n u - c * y u).im) from rfl,
            abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        _ ≤ 2 * (‖t u‖ * ‖K u * n u - c * y u‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 2 * ‖K u‖ * ‖t u‖ * ‖n u‖ + ‖c‖ * (‖t u‖ ^ 2 + ‖y u‖ ^ 2) := by
          nlinarith [h3, mul_nonneg (norm_nonneg c) (sq_nonneg (‖t u‖ - ‖y u‖))]
    have hb3 : |d₃| ≤ 2 * ‖K u‖ * ‖t u‖ * ‖n u‖ := by
      have h1 := abs_re_mul_add_im_mul_le (n u) (-K u * t u)
      have h2 : ‖-K u * t u‖ = ‖K u‖ * ‖t u‖ := by rw [norm_mul, norm_neg]
      rw [h2] at h1
      dsimp [d₃]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    have htri : |d₁ + d₂ + d₃| ≤ |d₁| + |d₂| + |d₃| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h4 : 4 * ‖K u‖ * ‖t u‖ * ‖n u‖ ≤ 2 * ‖K u‖ * (‖t u‖ ^ 2 + ‖n u‖ ^ 2) := by
      nlinarith [norm_nonneg (K u), sq_nonneg (‖t u‖ - ‖n u‖)]
    have hE_def : (2 * ‖K u‖ + 1 + ‖c‖) * E u =
        (2 * ‖K u‖ + 1 + ‖c‖) * (‖y u‖ ^ 2 + ‖t u‖ ^ 2 + ‖n u‖ ^ 2 + 1) := rfl
    rw [hE_def]
    nlinarith [norm_nonneg (K u), norm_nonneg c,
      sq_nonneg ‖y u‖, sq_nonneg ‖t u‖, sq_nonneg ‖n u‖]
  set C := Real.sqrt (E r₁) * r₁ ^ η
  have hCpos : 0 < C :=
    mul_pos (Real.sqrt_pos.mpr (by linarith [hEpos r₁])) (Real.rpow_pos_of_pos hr₁pos _)
  refine ⟨C, hCpos, r₁, ⟨hr₁pos, hr₁ltR⟩, ?_⟩
  intro r hr
  set ψ : ℝ → ℝ := fun u => Real.log (E u) + 2 * η * Real.log u
  have hψ : ∀ u ∈ Icc r r₁, ∃ ψ', HasDerivAt ψ ψ' u ∧ 0 ≤ ψ' := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hr.1 hu.1
    have hu_2R : u ∈ Ioo (0 : ℝ) (2 * R) :=
      ⟨hu_pos, lt_of_le_of_lt hu.2 (hr₁ltR.trans (by linarith))⟩
    rcases hEderiv u hu_2R with ⟨E', hE', hbE'⟩
    have hEu_pos : 0 < E u := by linarith [hEpos u]
    have hlogE : HasDerivAt (fun s => Real.log (E s)) (E' / E u) u := hE'.log hEu_pos.ne'
    have hlogu : HasDerivAt (fun s => 2 * η * Real.log s) (2 * η / u) u := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu_pos.ne').const_mul (2 * η)
    refine ⟨_, hlogE.add hlogu, ?_⟩
    have hu_ltδ : u < δ :=
      lt_of_le_of_lt hu.2 ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hd_u := hδbound u ⟨hu_pos, hu_ltδ⟩
    have hnonneg : 0 ≤ u * (2 * ‖K u‖ + 1 + ‖c‖) := by
      have : 0 ≤ 2 * ‖K u‖ + 1 + ‖c‖ := by positivity
      exact mul_nonneg hu_pos.le this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd_u
    have hrate : 2 * ‖K u‖ + 1 + ‖c‖ ≤ 2 * η / u :=
      (le_div_iff₀ hu_pos).mpr (by linarith)
    have hdiv : -(2 * ‖K u‖ + 1 + ‖c‖) ≤ E' / E u := by
      rw [le_div_iff₀ hEu_pos]
      linarith [neg_le_abs E', hbE']
    linarith
  have hmono : MonotoneOn ψ (Icc r r₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => if hu : u ∈ Icc r r₁ then (hψ u hu).choose else 0)
      (convex_Icc r r₁)
      (fun u hu => (hψ u hu).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      simp only [hu', ↓reduceDIte]
      exact (hψ u hu').choose_spec.1.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := Ioo_subset_Icc_self hu
      simp only [hu', ↓reduceDIte]
      exact (hψ u hu').choose_spec.2
  have hle := hmono (left_mem_Icc.mpr hr.2.le) (right_mem_Icc.mpr hr.2.le) hr.2.le
  dsimp [ψ] at hle
  have hEr_pos : 0 < E r := by linarith [hEpos r]
  have hEr₁_pos : 0 < E r₁ := by linarith [hEpos r₁]
  have hexp_le : Real.exp (Real.log (E r)) ≤
      Real.exp (Real.log (E r₁) + 2 * η * (Real.log r₁ - Real.log r)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_log hEr_pos, Real.exp_add, Real.exp_log hEr₁_pos,
    ← Real.log_div hr₁pos.ne' hr.1.ne'] at hexp_le
  have hrpow2 : Real.exp (2 * η * Real.log (r₁ / r)) = (r₁ ^ η * r ^ (-η)) ^ 2 := by
    have hdiv_pos : 0 < r₁ / r := div_pos hr₁pos hr.1
    rw [show 2 * η * Real.log (r₁ / r) = Real.log (r₁ / r) * (η * 2) by ring,
      ← Real.rpow_def_of_pos hdiv_pos, Real.rpow_mul hdiv_pos.le, Real.rpow_two,
      div_eq_mul_inv, Real.mul_rpow hr₁pos.le (inv_nonneg.mpr hr.1.le),
      Real.inv_rpow hr.1.le, Real.rpow_neg hr.1.le]
  rw [hrpow2] at hexp_le
  have hsqrt_le : Real.sqrt (E r) ≤ C * r ^ (-η) := by
    have hCeq : Real.sqrt (E r₁ * (r₁ ^ η * r ^ (-η)) ^ 2) = C * r ^ (-η) := by
      have hpos : 0 ≤ r₁ ^ η * r ^ (-η) :=
        mul_nonneg (Real.rpow_nonneg hr₁pos.le _) (Real.rpow_nonneg hr.1.le _)
      rw [Real.sqrt_mul hEr₁_pos.le, Real.sqrt_sq hpos]
      dsimp [C]; ring
    rw [← hCeq]
    exact Real.sqrt_le_sqrt hexp_le
  refine ⟨?_, ?_, ?_⟩
  · refine (Real.le_sqrt_of_sq_le ?_).trans hsqrt_le
    dsimp [E]; nlinarith [sq_nonneg ‖t r‖, sq_nonneg ‖n r‖]
  · refine (Real.le_sqrt_of_sq_le ?_).trans hsqrt_le
    dsimp [E]; nlinarith [sq_nonneg ‖y r‖, sq_nonneg ‖n r‖]
  · refine (Real.le_sqrt_of_sq_le ?_).trans hsqrt_le
    dsimp [E]; nlinarith [sq_nonneg ‖y r‖, sq_nonneg ‖t r‖]

theorem radialTriple_bound {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r‖ ≤ C * r ^ (-η) ∧
      ‖radialT X p e i r‖ ≤ C * r ^ (-η) ∧
      ‖radialN X p e i r‖ ≤ C * r ^ (-η) := by
  rcases (radialLinearSol_of_traceSystem he ht i).bound_rpow hR
      (tendsto_mul_norm_radialK hd) hη with ⟨C, hC, r₁, hr₁, hb⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁.1] with r hr
  exact hb r hr

end Biharmonic
