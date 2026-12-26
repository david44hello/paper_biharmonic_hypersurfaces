-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace Biharmonic

section EulerIdentities

variable {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {U : Set ℂ}

/-- Regularity is open along a `TraceSystem` on an open set `U`. -/
lemma TraceSystem.regular_on_nhds (h : TraceSystem c k X U) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hreg : Regular X z) :
    ∀ᶠ w in 𝓝 z, w ∈ U ∧ Regular X w := by
  have hmem : U ∈ 𝓝 z := hU.mem_nhds hz
  have hall : ∀ᶠ w in 𝓝 z, ∀ i : Fin m, (X i).y w ≠ 0 := by
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (X i).y z := ((h.lin i).dy z hz).continuousAt
    exact hcont.tendsto.eventually_ne (hreg i)
  filter_upwards [hmem, hall] with w hwU hwR
  exact ⟨hwU, hwR⟩

/-- Derivative of `(X i).n / (X i).y` at a regular point. -/
lemma Triple.Linear.hasDerivAt_n_div_y {T : Triple} (hlin : T.Linear c k U)
    {z : ℂ} (hz : z ∈ U) (hy : T.y z ≠ 0) :
    HasDerivAt (fun w => T.n w / T.y w)
      (-k z * (T.t z / T.y z) - (T.t z / T.y z) * (T.n z / T.y z)) z := by
  have hd := (hlin.dn z hz).div (hlin.dy z hz) hy
  convert hd using 1
  field_simp [hy]

/-- Derivative of `(X i).t / (X i).y` at a regular point. -/
lemma Triple.Linear.hasDerivAt_t_div_y {T : Triple} (hlin : T.Linear c k U)
    {z : ℂ} (hz : z ∈ U) (hy : T.y z ≠ 0) :
    HasDerivAt (fun w => T.t w / T.y w)
      (k z * (T.n z / T.y z) - c - (T.t z / T.y z) ^ 2) z := by
  have hd := (hlin.dt z hz).div (hlin.dy z hz) hy
  convert hd using 1
  field_simp [hy]

/-- Equation (5.3): first derivative of the trace identity (A). -/
lemma TraceSystem.deriv_trace (h : TraceSystem c k X U) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hreg : Regular X z) :
    3 * deriv k z =
      -k z * (∑ i, (X i).t z / (X i).y z) -
        ∑ i, ((X i).t z / (X i).y z) * ((X i).n z / (X i).y z) := by
  have hev : (fun w => 3 * k w) =ᶠ[𝓝 z] (fun w => ∑ i, (X i).n w / (X i).y w) := by
    filter_upwards [h.regular_on_nhds hU hz hreg] with w hw
    exact h.trace w hw.1 hw.2
  have hdk : HasDerivAt (fun w => 3 * k w) (3 * deriv k z) z :=
    ((h.holo.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul 3
  have hds : HasDerivAt (fun w => ∑ i, (X i).n w / (X i).y w)
      (∑ i, (-k z * ((X i).t z / (X i).y z) -
        ((X i).t z / (X i).y z) * ((X i).n z / (X i).y z))) z := by
    have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
      (h.lin i).hasDerivAt_n_div_y hz (hreg i)
    have hfn : (∑ i : Fin m, fun w => (X i).n w / (X i).y w) =
        (fun w => ∑ i : Fin m, (X i).n w / (X i).y w) := by ext w; simp
    rwa [hfn] at h0
  have heq : 3 * deriv k z =
      ∑ i, (-k z * ((X i).t z / (X i).y z) -
        ((X i).t z / (X i).y z) * ((X i).n z / (X i).y z)) :=
    (hev.hasDerivAt_iff.mp hdk).unique hds
  rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Equation (5.4) in complex displacement `(z - p)`: first-order rescaled trace derivative. -/
lemma TraceSystem.rescaled_deriv_trace (h : TraceSystem c k X U) (hU : IsOpen U)
    (p : ℂ) {z : ℂ} (hz : z ∈ U) (hreg : Regular X z) :
    let w : Fin m → ℂ := fun i => (z - p) * ((X i).t z / (X i).y z)
    3 * (z - p) * deriv k z =
      -k z * (3 + ∑ i, w i) - ∑ i, (w i - 1) * ((X i).n z / (X i).y z) := by
  intro w
  have hd1 := h.deriv_trace hU hz hreg
  have htr := h.trace z hz hreg
  have h1 : 3 * (z - p) * deriv k z = (z - p) * (3 * deriv k z) := by ring
  rw [h1, hd1]
  have hw1 : (z - p) * (∑ i, (X i).t z / (X i).y z) = ∑ i, w i := by
    rw [Finset.mul_sum]
  have hw2 : (z - p) * (∑ i, ((X i).t z / (X i).y z) * ((X i).n z / (X i).y z)) =
      ∑ i, w i * ((X i).n z / (X i).y z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]
    ring
  have hw3 : ∑ i, (w i - 1) * ((X i).n z / (X i).y z) =
      (∑ i, w i * ((X i).n z / (X i).y z)) - ∑ i, (X i).n z / (X i).y z := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hw3, ← htr, ← hw2, ← hw1]
  ring

/-- Equation (5.5): combined second derivative of `k` after cancelling `∑ (n_i / y_i)^2` with (B). -/
lemma FullSystem.deriv_deriv_trace (h : FullSystem c L k X U) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (hreg : Regular X z) :
    2 * deriv (deriv k) z =
      -deriv k z * (∑ i, (X i).t z / (X i).y z) - k z ^ 3 +
        (((m : ℂ) + 3) * c - L) / 2 * k z +
        k z * (∑ i, ((X i).t z / (X i).y z) ^ 2) +
        ∑ i, ((X i).t z / (X i).y z) ^ 2 * ((X i).n z / (X i).y z) := by
  have hev : (fun w => 3 * deriv k w) =ᶠ[𝓝 z]
      (fun w => -k w * (∑ i, (X i).t w / (X i).y w) -
        ∑ i, ((X i).t w / (X i).y w) * ((X i).n w / (X i).y w)) := by
    filter_upwards [h.toTraceSystem.regular_on_nhds hU hz hreg] with w hw
    exact h.toTraceSystem.deriv_trace hU hw.1 hw.2
  have hk_ana : AnalyticOnNhd ℂ k U := h.holo.analyticOnNhd hU
  have hddk : HasDerivAt (fun w => 3 * deriv k w) (3 * deriv (deriv k) z) z :=
    (((hk_ana.deriv.differentiableOn).differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_mul 3
  let A : Fin m → ℂ := fun i => (X i).t z / (X i).y z
  let B : Fin m → ℂ := fun i => (X i).n z / (X i).y z
  have hA : ∀ i, HasDerivAt (fun w => (X i).t w / (X i).y w)
      (k z * B i - c - A i ^ 2) z := fun i =>
    (h.lin i).hasDerivAt_t_div_y hz (hreg i)
  have hB : ∀ i, HasDerivAt (fun w => (X i).n w / (X i).y w)
      (-k z * A i - A i * B i) z := fun i =>
    (h.lin i).hasDerivAt_n_div_y hz (hreg i)
  have hk1 : HasDerivAt k (deriv k z) z :=
    (h.holo.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hsumA : HasDerivAt (fun w => ∑ i, (X i).t w / (X i).y w)
      (∑ i, (k z * B i - c - A i ^ 2)) z := by
    have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hA i
    have hfn : (∑ i : Fin m, fun w => (X i).t w / (X i).y w) =
        (fun w => ∑ i : Fin m, (X i).t w / (X i).y w) := by ext w; simp
    rwa [hfn] at h0
  have hterm1 : HasDerivAt (fun w => -k w * (∑ i, (X i).t w / (X i).y w))
      ((-deriv k z) * (∑ i, A i) + (-k z) * (∑ i, (k z * B i - c - A i ^ 2))) z :=
    (hk1.neg).mul hsumA
  have hterm2 : HasDerivAt
      (fun w => ∑ i, ((X i).t w / (X i).y w) * ((X i).n w / (X i).y w))
      (∑ i, ((k z * B i - c - A i ^ 2) * B i + A i * (-k z * A i - A i * B i))) z := by
    have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => (hA i).mul (hB i)
    have hfn : (∑ i : Fin m,
          ((fun w => (X i).t w / (X i).y w) * fun w => (X i).n w / (X i).y w)) =
        (fun w => ∑ i : Fin m, ((X i).t w / (X i).y w) * ((X i).n w / (X i).y w)) := by
      ext w; simp
    rw [hfn] at h0
    exact h0
  have heq3 : 3 * deriv (deriv k) z =
      ((-deriv k z) * (∑ i, A i) + (-k z) * (∑ i, (k z * B i - c - A i ^ 2))) -
        ∑ i, ((k z * B i - c - A i ^ 2) * B i + A i * (-k z * A i - A i * B i)) :=
    (hev.hasDerivAt_iff.mp hddk).unique (hterm1.sub hterm2)
  have htr : ∑ i, B i = 3 * k z := (h.trace z hz hreg).symm
  have hsec := h.second z hz hreg
  have hsec' : deriv (deriv k) z + deriv k z * (∑ i, A i) =
      k z * (k z ^ 2 + (∑ i, B i ^ 2) - L) := by
    have hb2 : ∑ i, B i ^ 2 = ∑ i, (X i).n z ^ 2 / (X i).y z ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [B]
      rw [div_pow]
    rw [hb2]
    exact hsec
  have hsum1 : ∑ i : Fin m, (k z * B i - c - A i ^ 2) =
      k z * (∑ i, B i) - (m : ℂ) * c - ∑ i, A i ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ i : Fin m, ((k z * B i - c - A i ^ 2) * B i + A i * (-k z * A i - A i * B i)) =
      k z * (∑ i, B i ^ 2) - c * (∑ i, B i) - k z * (∑ i, A i ^ 2) -
        2 * ∑ i, A i ^ 2 * B i := by
    have hpt : ∀ i : Fin m,
        (k z * B i - c - A i ^ 2) * B i + A i * (-k z * A i - A i * B i) =
          k z * B i ^ 2 - c * B i - k z * A i ^ 2 - 2 * (A i ^ 2 * B i) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, htr] at heq3
  dsimp [A, B] at heq3 hsec' ⊢
  linear_combination (1 / 2 : ℂ) * heq3 + (1 / 2 : ℂ) * hsec'

/-- Exact complex Euler identity (5.6) centered at `p` at a single point `z`. -/
def ComplexEulerAt (c L : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple) (p z : ℂ) : Prop :=
  let w : Fin m → ℂ := fun i => (z - p) * ((X i).t z / (X i).y z)
  let S : ℂ := ∑ i, w i
  let S₂ : ℂ := ∑ i, w i ^ 2
  2 * (z - p) ^ 2 * deriv (deriv k) z + (S + 6) * (z - p) * deriv k z +
      (3 + 2 * S - S₂ + (z - p) ^ 2 * k z ^ 2 -
        (((m : ℂ) + 3) * c - L) / 2 * (z - p) ^ 2) * k z =
    ∑ i, (w i - 1) ^ 2 * ((X i).n z / (X i).y z)

/-- Exact radial Euler identity (5.6) along `p + e * r` for `r ∈ (0, 2 * R)` where `X` is regular. -/
def RadialEulerIdentity (c L : ℂ) (k : ℂ → ℂ) (X : Fin m → Triple)
    (p e : ℂ) (R : ℝ) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) (2 * R), Regular X (p + e * (r : ℂ)) →
    ComplexEulerAt c L k X p (p + e * (r : ℂ))

/-- Derivation of the exact complex Euler identity (5.6) from `FullSystem`. -/
lemma FullSystem.complexEulerAt (h : FullSystem c L k X U) (hU : IsOpen U)
    (p : ℂ) {z : ℂ} (hz : z ∈ U) (hreg : Regular X z) :
    ComplexEulerAt c L k X p z := by
  unfold ComplexEulerAt
  dsimp only
  let w : Fin m → ℂ := fun i => (z - p) * ((X i).t z / (X i).y z)
  have hdd := h.deriv_deriv_trace hU hz hreg
  have hd1 := h.toTraceSystem.deriv_trace hU hz hreg
  have htr := h.trace z hz hreg
  have hwS : (z - p) * (∑ i, (X i).t z / (X i).y z) = ∑ i, w i := by
    rw [Finset.mul_sum]
  have hwS2 : (z - p) ^ 2 * (∑ i, ((X i).t z / (X i).y z) ^ 2) = ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; ring
  have hwB1 : (z - p) * (∑ i, ((X i).t z / (X i).y z) * ((X i).n z / (X i).y z)) =
      ∑ i, w i * ((X i).n z / (X i).y z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; ring
  have hwB2 : (z - p) ^ 2 * (∑ i, ((X i).t z / (X i).y z) ^ 2 * ((X i).n z / (X i).y z)) =
      ∑ i, w i ^ 2 * ((X i).n z / (X i).y z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [w]; ring
  have hrhs : ∑ i, (w i - 1) ^ 2 * ((X i).n z / (X i).y z) =
      (∑ i, w i ^ 2 * ((X i).n z / (X i).y z)) -
        2 * (∑ i, w i * ((X i).n z / (X i).y z)) +
        ∑ i, (X i).n z / (X i).y z := by
    have hpt : ∀ i : Fin m, (w i - 1) ^ 2 * ((X i).n z / (X i).y z) =
        w i ^ 2 * ((X i).n z / (X i).y z) - 2 * (w i * ((X i).n z / (X i).y z)) +
          (X i).n z / (X i).y z := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdd' : 2 * (z - p) ^ 2 * deriv (deriv k) z =
      (z - p) ^ 2 * (2 * deriv (deriv k) z) := by ring
  have hd1' : 3 * (z - p) * deriv k z = (z - p) * (3 * deriv k z) := by ring
  rw [hrhs, ← htr, ← hwB2, ← hwB1]
  change 2 * (z - p) ^ 2 * deriv (deriv k) z +
      ((∑ i, w i) + 6) * (z - p) * deriv k z +
      (3 + 2 * (∑ i, w i) - (∑ i, w i ^ 2) + (z - p) ^ 2 * k z ^ 2 -
        (((m : ℂ) + 3) * c - L) / 2 * (z - p) ^ 2) * k z = _
  rw [← hwS, ← hwS2]
  linear_combination (z - p) ^ 2 * hdd + 2 * (z - p) * hd1

/-- Points `p + e * r` for `r ∈ (0, 2 * R)` and `‖e‖ = 1` lie in `Metric.ball (p + e * R) R`. -/
lemma radial_mem_disc {p e : ℂ} (he : ‖e‖ = 1) {R r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    p + e * (r : ℂ) ∈ Metric.ball (p + e * (R : ℂ)) R := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : (p + e * (r : ℂ)) - (p + e * (R : ℂ)) = e * ((r - R : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Derivation of `RadialEulerIdentity` from `FullSystem` on `Metric.ball (p + e * R) R`. -/
lemma FullSystem.radialEulerIdentity {p e : ℂ} (he : ‖e‖ = 1) {R : ℝ}
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R)) :
    RadialEulerIdentity c L k X p e R := by
  intro r hr hreg
  exact h.complexEulerAt Metric.isOpen_ball p (radial_mem_disc he hr) hreg

end EulerIdentities

section EulerODE

/-- Mean value bound from `0+`: if `f(a) → u₀` as `a → 0+` and `‖f'(x)‖ ≤ C` on `(0, r₁]`,
then `‖f r - u₀‖ ≤ C * r` on `(0, r₁]`. -/
lemma norm_sub_le_mul_of_tendsto_zero_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ C : ℝ} {f f' : ℝ → E} {u₀ : E}
    (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 u₀))
    (hderiv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt f (f' x) x)
    (hbdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖f' x‖ ≤ C) :
    ∀ r ∈ Ioc (0 : ℝ) r₁, ‖f r - u₀‖ ≤ C * r := by
  intro r hr
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖f r - f a‖ ≤ C * (r - a) := by
    have hmem : Ioo (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)
    filter_upwards [hmem] with a ha
    have hsub : Icc a r ⊆ Ioc (0 : ℝ) r₁ := fun x hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, hx.2.trans hr.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hderiv x (hsub hx)).hasDerivWithinAt)
      (fun x hx => hbdd x (hsub ⟨hx.1, hx.2.le⟩))
      r ⟨ha.2.le, le_rfl⟩
  have h1 : Tendsto (fun a : ℝ => ‖f r - f a‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖f r - u₀‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have h2 : Tendsto (fun a : ℝ => C * (r - a)) (𝓝[>] (0 : ℝ)) (𝓝 (C * r)) := by
    have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub ha0)
  exact le_of_tendsto_of_tendsto h1 h2 hev

/-- If `ψ : ℝ → ℝ` tends to `0` at `0+` and `ψ' ≤ 0` on `(0, r₁]`, then `ψ ≤ 0` on `(0, r₁]`. -/
lemma nonpos_of_tendsto_zero_right_of_deriv_nonpos
    {r₁ : ℝ} {ψ ψ' : ℝ → ℝ}
    (hlim : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hderiv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt ψ (ψ' x) x)
    (hnonpos : ∀ x ∈ Ioc (0 : ℝ) r₁, ψ' x ≤ 0) :
    ∀ r ∈ Ioc (0 : ℝ) r₁, ψ r ≤ 0 := by
  intro r hr
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hanti : AntitoneOn ψ (Ioc (0 : ℝ) r₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := ψ') (convex_Ioc 0 r₁)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      have hx' : x ∈ Ioc (0 : ℝ) r₁ := interior_subset hx
      exact (hderiv x hx').hasDerivWithinAt
    · intro x hx
      exact hnonpos x (interior_subset hx)
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ψ r ≤ ψ a := by
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)] with a ha
    exact hanti ⟨ha.1, ha.2.le.trans hr.2⟩ hr ha.2.le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev

/-- Scalar first-order Euler variation of constants: if `f` is bounded on `(0, r₁]`,
`σ.re < 0`, and `‖r f'(r) - σ f(r)‖ ≤ C * r` on `(0, r₁]`, then
`‖f r‖ ≤ (C / (1 - σ.re)) * r` on `(0, r₁]`. -/
lemma norm_le_mul_of_euler_first_order
    {r₁ M C : ℝ} {f f' : ℝ → ℂ} {σ : ℂ}
    (hσ : σ.re < 0)
    (hderiv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt f (f' x) x)
    (hbdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖f x‖ ≤ M)
    (hode : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * f' x - σ * f x‖ ≤ C * x) :
    ∀ r ∈ Ioc (0 : ℝ) r₁, ‖f r‖ ≤ (C / (1 - σ.re)) * r := by
  intro r hr
  let p : ℝ := -σ.re
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 + p := by linarith
  let E : ℝ → ℂ := fun x => Complex.exp ((-σ) * (Real.log x : ℂ))
  let h : ℝ → ℂ := fun x => E x * f x
  let h' : ℝ → ℂ := fun x => (E x / (x : ℂ)) * ((x : ℂ) * f' x - σ * f x)
  let B : ℝ → ℝ := fun x => (C / (1 + p)) * x ^ (1 + p)
  have hEnorm : ∀ x : ℝ, 0 < x → ‖E x‖ = x ^ p := by
    intro x hx
    dsimp [E, p]
    rw [Complex.norm_exp]
    have hre : ((-σ) * (Real.log x : ℂ)).re = (-σ.re) * Real.log x := by
      simp
    rw [hre, Real.rpow_def_of_pos hx, mul_comm]
  have hh_deriv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt h (h' x) x := by
    intro x hx
    have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
      (Real.hasDerivAt_log hx.1.ne').ofReal_comp
    have hE : HasDerivAt E (E x * ((-σ) * ((x⁻¹ : ℝ) : ℂ))) x := by
      have hmul : HasDerivAt (fun y : ℝ => (-σ) * (Real.log y : ℂ))
          ((-σ) * ((x⁻¹ : ℝ) : ℂ)) x := hlog.const_mul (-σ)
      exact hmul.cexp
    have hh := hE.mul (hderiv x hx)
    convert hh using 1
    dsimp [h']
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    push_cast
    field_simp [hx0]
    ring
  have hh'_bdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖h' x‖ ≤ C * x ^ p := by
    intro x hx
    dsimp [h']
    rw [norm_mul, norm_div, hEnorm x hx.1, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    calc (x ^ p / x) * ‖(x : ℂ) * f' x - σ * f x‖
        ≤ (x ^ p / x) * (C * x) := by
          gcongr
          · exact div_nonneg (Real.rpow_nonneg hx.1.le p) hx.1.le
          · exact hode x hx
      _ = C * x ^ p := by
          field_simp [hx.1.ne']
  have hB_deriv : ∀ x : ℝ, 0 < x → HasDerivAt B (C * x ^ p) x := by
    intro x hx
    have hrp : HasDerivAt (fun y : ℝ => y ^ (1 + p)) ((1 + p) * x ^ ((1 + p) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hBm := hrp.const_mul (C / (1 + p))
    convert hBm using 1
    have hsub : (1 + p) - 1 = p := by ring
    rw [hsub]
    field_simp [hp1.ne']
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖h r‖ ≤ ‖h a‖ + B r - B a := by
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)] with a ha
    have hsub : Icc a r ⊆ Ioc (0 : ℝ) r₁ := fun x hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, hx.2.trans hr.2⟩
    let Ba : ℝ → ℝ := fun x => ‖h a‖ + B x - B a
    have hBa_cont : ContinuousOn Ba (Icc a r) := by
      refine ContinuousOn.sub (continuousOn_const.add ?_) continuousOn_const
      exact fun x hx => (hB_deriv x (hsub hx).1).continuousAt.continuousWithinAt
    have hBa_deriv : ∀ x ∈ Ico a r, HasDerivWithinAt Ba (C * x ^ p) (Ici x) x := by
      intro x hx
      have hd : HasDerivAt Ba (0 + C * x ^ p - 0) x := by
        dsimp [Ba]
        exact ((hasDerivAt_const x ‖h a‖).add (hB_deriv x (hsub ⟨hx.1, hx.2.le⟩).1)).sub
          (hasDerivAt_const x (B a))
      rw [zero_add, sub_zero] at hd
      exact hd.hasDerivWithinAt
    have hh_cont : ContinuousOn h (Icc a r) :=
      fun x hx => (hh_deriv x (hsub hx)).continuousAt.continuousWithinAt
    have hh_dright : ∀ x ∈ Ico a r, HasDerivWithinAt h (h' x) (Ici x) x :=
      fun x hx => (hh_deriv x (hsub ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt
    have hha : ‖h a‖ ≤ Ba a := by dsimp [Ba]; linarith
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      hh_cont hh_dright hha hBa_cont hBa_deriv
      (fun x hx => hh'_bdd x (hsub ⟨hx.1, hx.2.le⟩)) ⟨ha.2.le, le_rfl⟩
  have hrpow_lim : ∀ q : ℝ, 0 < q →
      Tendsto (fun a : ℝ => a ^ q) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    intro q hq
    have hcont : ContinuousAt (fun a : ℝ => a ^ q) 0 :=
      Real.continuousAt_rpow_const 0 q (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hha_lim : Tendsto (fun a : ℝ => ‖h a‖) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hrpow_lim p hp).const_mul M)
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr.1)] with a ha
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [h]
    rw [norm_mul, hEnorm a ha.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbdd a ⟨ha.1, ha.2.le.trans hr.2⟩)
      (Real.rpow_nonneg ha.1.le p)
  have hBa_lim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    dsimp [B]
    simpa using (hrpow_lim (1 + p) hp1).const_mul (C / (1 + p))
  have hrhs_lim : Tendsto (fun a : ℝ => ‖h a‖ + B r - B a) (𝓝[>] (0 : ℝ)) (𝓝 (B r)) := by
    simpa using (hha_lim.add tendsto_const_nhds).sub hBa_lim
  have hle : ‖h r‖ ≤ B r := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim hev
  dsimp [h, B] at hle
  rw [norm_mul, hEnorm r hr.1, Real.rpow_add hr.1 1 p, Real.rpow_one, mul_comm r (r ^ p),
    ← mul_assoc] at hle
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr.1 p
  have hle' : ‖f r‖ * r ^ p ≤ ((C / (1 + p)) * r) * r ^ p := by
    linarith
  have hres := le_of_mul_le_mul_right hle' hrp_pos
  have hp_eq : 1 + p = 1 - σ.re := by dsimp [p]; ring
  rwa [hp_eq] at hres

/-- Roots of `2 σ^2 + (m_J + 4) σ + (m_J + 3) = 0` both have strictly negative real part. -/
lemma exists_euler_roots (m_J : ℕ) :
    ∃ σ₁ σ₂ : ℂ, σ₁.re < 0 ∧ σ₂.re < 0 ∧
      σ₁ + σ₂ = -(((m_J : ℂ) + 4) / 2) ∧
      σ₁ * σ₂ = ((m_J : ℂ) + 3) / 2 := by
  let a : ℝ := ((m_J : ℝ) + 4) / 4
  have ha_pos : 0 < a := by dsimp [a]; positivity
  by_cases hm : m_J ≤ 2
  · have hdisc : 0 ≤ 8 - (m_J : ℝ) ^ 2 := by
      have hm' : (m_J : ℝ) ≤ 2 := Nat.cast_le.mpr hm
      have hm0 : (0 : ℝ) ≤ m_J := Nat.cast_nonneg m_J
      nlinarith
    let d : ℝ := Real.sqrt (8 - (m_J : ℝ) ^ 2) / 4
    refine ⟨(-a : ℂ) + Complex.I * (d : ℂ), (-a : ℂ) - Complex.I * (d : ℂ), ?_, ?_, ?_, ?_⟩
    · simp [ha_pos]
    · simp [ha_pos]
    · dsimp [a]; push_cast; ring
    · have hd2 : d ^ 2 = (8 - (m_J : ℝ) ^ 2) / 16 := by
        dsimp [d]
        rw [div_pow, Real.sq_sqrt hdisc]
        norm_num
      have hprod : ((-a : ℂ) + Complex.I * (d : ℂ)) * ((-a : ℂ) - Complex.I * (d : ℂ)) =
          ((a ^ 2 + d ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [hprod]
      have hreal : a ^ 2 + d ^ 2 = ((m_J : ℝ) + 3) / 2 := by
        rw [hd2]; dsimp [a]; ring
      rw [hreal]; push_cast; ring
  · have hm3 : 3 ≤ m_J := Nat.lt_of_not_le hm
    have hdisc : 0 ≤ (m_J : ℝ) ^ 2 - 8 := by
      have hm' : (3 : ℝ) ≤ m_J := Nat.cast_le.mpr hm3
      nlinarith
    let d : ℝ := Real.sqrt ((m_J : ℝ) ^ 2 - 8) / 4
    have hd_nonneg : 0 ≤ d := by dsimp [d]; positivity
    have hd2 : d ^ 2 = ((m_J : ℝ) ^ 2 - 8) / 16 := by
      dsimp [d]
      rw [div_pow, Real.sq_sqrt hdisc]
      norm_num
    have had : a ^ 2 - d ^ 2 = ((m_J : ℝ) + 3) / 2 := by
      rw [hd2]; dsimp [a]; ring
    have hlt : d < a := by
      have hpos : 0 < a ^ 2 - d ^ 2 := by rw [had]; positivity
      nlinarith
    refine ⟨((-a + d : ℝ) : ℂ), ((-a - d : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
    · simp; linarith
    · simp; linarith
    · dsimp [a]; push_cast; ring
    · have hprod : ((-a + d : ℝ) : ℂ) * ((-a - d : ℝ) : ℂ) = ((a ^ 2 - d ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hprod, had]; push_cast; ring

/-- Second-order Euler variation of constants: if `u` and `r u'` are bounded on `(0, r₁]` and
`‖2 r^2 u'' + (m_J + 6) r u' + (m_J + 3) u‖ ≤ C * r`, then both `‖u r‖` and `‖r u'(r)‖` are `O(r)`
on `(0, r₁]`. -/
lemma norm_le_mul_of_euler_second_order
    (m_J : ℕ) {r₁ M₀ M₁ C : ℝ} {u u' u'' : ℝ → ℂ}
    (hC : 0 ≤ C)
    (hdu : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt u (u' x) x)
    (hdu' : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt u' (u'' x) x)
    (hbdd₀ : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖u x‖ ≤ M₀)
    (hbdd₁ : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * u' x‖ ≤ M₁)
    (hode : ∀ x ∈ Ioc (0 : ℝ) r₁,
      ‖2 * (x : ℂ) ^ 2 * u'' x + ((m_J : ℂ) + 6) * (x : ℂ) * u' x +
        ((m_J : ℂ) + 3) * u x‖ ≤ C * x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖u r‖ ≤ K * r ∧ ‖(r : ℂ) * u' r‖ ≤ K * r := by
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hsum, hprod⟩ := exists_euler_roots m_J
  let v : ℝ → ℂ := fun x => (x : ℂ) * u' x - σ₂ * u x
  let v' : ℝ → ℂ := fun x => (1 - σ₂) * u' x + (x : ℂ) * u'' x
  have hdv : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt v (v' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) ((1 : ℝ) : ℂ) x :=
      (hasDerivAt_id x).ofReal_comp
    have h2 := (h1.mul (hdu' x hx)).sub ((hdu x hx).const_mul σ₂)
    convert h2 using 1
    dsimp [v']
    ring
  have hvbdd : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖v x‖ ≤ M₁ + ‖σ₂‖ * M₀ := by
    intro x hx
    have hsub1 : ‖(x : ℂ) * u' x - σ₂ * u x‖ ≤ ‖(x : ℂ) * u' x‖ + ‖σ₂ * u x‖ :=
      norm_sub_le _ _
    have hsub2 : ‖σ₂ * u x‖ ≤ ‖σ₂‖ * M₀ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbdd₀ x hx) (norm_nonneg σ₂)
    exact hsub1.trans (add_le_add (hbdd₁ x hx) hsub2)
  have hvode : ∀ x ∈ Ioc (0 : ℝ) r₁, ‖(x : ℂ) * v' x - σ₁ * v x‖ ≤ (C / 2) * x := by
    intro x hx
    have hident : (x : ℂ) * v' x - σ₁ * v x =
        (1 / 2 : ℂ) * (2 * (x : ℂ) ^ 2 * u'' x + ((m_J : ℂ) + 6) * (x : ℂ) * u' x +
          ((m_J : ℂ) + 3) * u x) := by
      dsimp [v, v']
      have hs : σ₁ + σ₂ = -(((m_J : ℂ) + 4) / 2) := hsum
      have hp : σ₁ * σ₂ = ((m_J : ℂ) + 3) / 2 := hprod
      calc (x : ℂ) * ((1 - σ₂) * u' x + (x : ℂ) * u'' x) - σ₁ * ((x : ℂ) * u' x - σ₂ * u x)
          = (x : ℂ) ^ 2 * u'' x + (1 - (σ₁ + σ₂)) * (x : ℂ) * u' x + (σ₁ * σ₂) * u x := by ring
        _ = _ := by rw [hs, hp]; ring
    rw [hident, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    linarith [hode x hx]
  let C₁ : ℝ := (C / 2) / (1 - σ₁.re)
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    exact div_nonneg (by linarith) (by linarith)
  have hv_est : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖v r‖ ≤ C₁ * r :=
    norm_le_mul_of_euler_first_order hσ₁ hdv hvbdd hvode
  let C₂ : ℝ := C₁ / (1 - σ₂.re)
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    exact div_nonneg hC₁ (by linarith)
  have hu_est : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖u r‖ ≤ C₂ * r :=
    norm_le_mul_of_euler_first_order hσ₂ hdu hbdd₀ hv_est
  let K : ℝ := C₂ + C₁ + ‖σ₂‖ * C₂
  have hKC₂ : 0 ≤ ‖σ₂‖ * C₂ := mul_nonneg (norm_nonneg σ₂) hC₂
  refine ⟨K, by dsimp [K]; linarith, fun r hr => ⟨?_, ?_⟩⟩
  · have hK : C₂ ≤ K := by dsimp [K]; linarith
    exact (hu_est r hr).trans (mul_le_mul_of_nonneg_right hK hr.1.le)
  · have hdecomp : (r : ℂ) * u' r = v r + σ₂ * u r := by dsimp [v]; ring
    rw [hdecomp]
    have h1 : ‖v r + σ₂ * u r‖ ≤ ‖v r‖ + ‖σ₂‖ * ‖u r‖ := by
      simpa [norm_mul] using norm_add_le (v r) (σ₂ * u r)
    have h2 : ‖v r‖ + ‖σ₂‖ * ‖u r‖ ≤ C₁ * r + ‖σ₂‖ * (C₂ * r) :=
      add_le_add (hv_est r hr) (mul_le_mul_of_nonneg_left (hu_est r hr) (norm_nonneg σ₂))
    have h3 : C₁ * r + ‖σ₂‖ * (C₂ * r) = (C₁ + ‖σ₂‖ * C₂) * r := by ring
    have h4 : C₁ + ‖σ₂‖ * C₂ ≤ K := by dsimp [K]; linarith
    exact (h1.trans h2).trans (by rw [h3]; exact mul_le_mul_of_nonneg_right h4 hr.1.le)

end EulerODE

end Biharmonic
