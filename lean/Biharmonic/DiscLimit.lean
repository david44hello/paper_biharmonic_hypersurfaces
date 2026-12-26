-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.OrbitBridge
public import Biharmonic.LocalLimit
public import Biharmonic.Curvature
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Biharmonic
open Estimate

variable {m : ℕ} {R : ℝ} {p : Ultrafilter ℕ}
  {c L : ℕ → ℂ} {k : ℕ → ℂ → ℂ} {X : ℕ → Fin m → Triple}
  {U : Set ℂ} {K : ℂ → ℂ} {Y : Fin m → Triple}

theorem TraceSystem.regular_near (s : TraceSystem 0 K Y U) (ho : IsOpen U)
    (hc : IsPreconnected U) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, Regular Y w := by
  refine eventually_all.mpr fun i => ?_
  have ha := (s.lin i).analytic_y ho
  rcases (ha z hz).eventually_eq_zero_or_eventually_ne_zero with he | hn
  · obtain ⟨x, hx, hne⟩ := s.nonzero i
    exact (hne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz he hx)).elim
  · exact hn

/-- Compactness on a fixed disc. All components use the same ultrafilter. -/
structure DiscLimit (p : Ultrafilter ℕ) (U : Set ℂ) (k : ℕ → ℂ → ℂ)
    (X : ℕ → Fin m → Triple) (K : ℂ → ℂ) (Y : Fin m → Triple) : Prop where
  curvature : TendstoLocallyUniformlyOn k K p U
  y : ∀ i, TendstoLocallyUniformlyOn (fun j => (X j i).y) (Y i).y p U
  t : ∀ i, TendstoLocallyUniformlyOn (fun j => (X j i).t) (Y i).t p U
  n : ∀ i, TendstoLocallyUniformlyOn (fun j => (X j i).n) (Y i).n p U

theorem disc_compact (p : Ultrafilter ℕ)
    (s : ∀ j, FullSystem (c j) (L j) (k j) (X j) (ball 0 R))
    (hc : ∀ j, ‖c j‖ ≤ 1) (hk : ∀ j, ∀ w ∈ ball (0 : ℂ) R, ‖k j w‖ ≤ 2)
    (hn : ∀ j i, ‖vec (X j i) 0‖ = 1) :
    ∃ K Y, DiscLimit p (ball 0 R) k X K Y := by
  have hv (j i) (w) (hw : w ∈ ball (0 : ℂ) R) :
      ‖vec (X j i) w‖ ≤ Real.exp (3 * R) := by
    apply (growth ((s j).lin i) (hk j) (hc j) hw).trans
    rw [hn, one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le
      (by norm_num))
  obtain ⟨K, hK⟩ := fixed_montel p isOpen_ball (fun j => (s j).holo) hk
  have hy (i) := fixed_montel p isOpen_ball
    (F := fun j => (X j i).y)
    (fun j w hw => (((s j).lin i).dy w hw).differentiableAt.differentiableWithinAt)
    (fun j w hw => (norm_y_le _ _).trans (hv j i w hw))
  have ht (i) := fixed_montel p isOpen_ball
    (F := fun j => (X j i).t)
    (fun j w hw => (((s j).lin i).dt w hw).differentiableAt.differentiableWithinAt)
    (fun j w hw => (norm_t_le _ _).trans (hv j i w hw))
  have hn' (i) := fixed_montel p isOpen_ball
    (F := fun j => (X j i).n)
    (fun j w hw => (((s j).lin i).dn w hw).differentiableAt.differentiableWithinAt)
    (fun j w hw => (norm_n_le _ _).trans (hv j i w hw))
  choose y hy using hy
  choose t ht using ht
  choose n hn' using hn'
  exact ⟨K, fun i => ⟨y i, t i, n i⟩, hK, hy, ht, hn'⟩

private theorem deriv_limit {F G : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {w b : ℂ}
    (ho : IsOpen U) (h : TendstoLocallyUniformlyOn F f p U)
    (hd : ∀ j u, u ∈ U → HasDerivAt (F j) (G j u) u)
    (hw : w ∈ U) (hG : Tendsto (fun j => G j w) p (𝓝 b)) : HasDerivAt f b w := by
  have hF : ∀ᶠ j in (p : Filter ℕ), DifferentiableOn ℂ (F j) U :=
    Eventually.of_forall fun j u hu => (hd j u hu).differentiableAt.differentiableWithinAt
  have hl := (h.deriv hF ho).tendsto_at hw
  have he : Tendsto (fun j => deriv (F j) w) p (𝓝 b) :=
    hG.congr fun j => (hd j w hw).deriv.symm
  rw [← tendsto_nhds_unique hl he]
  exact ((h.differentiableOn hF ho).differentiableAt (ho.mem_nhds hw)).hasDerivAt

namespace DiscLimit

theorem linear (h : DiscLimit p U k X K Y) (ho : IsOpen U)
    (s : ∀ j, FullSystem (c j) (L j) (k j) (X j) U)
    (hc : Tendsto c p (𝓝 0)) (i : Fin m) :
    (Y i).Linear 0 K U := by
  constructor
  · intro w hw
    exact deriv_limit ho (h.y i) (fun j t ht => ((s j).lin i).dy t ht) hw ((h.t i).tendsto_at hw)
  · intro w hw
    exact deriv_limit ho (h.t i) (fun j t ht => ((s j).lin i).dt t ht) hw
      (((h.curvature.tendsto_at hw).mul ((h.n i).tendsto_at hw)).sub (hc.mul ((h.y i).tendsto_at hw)))
  · intro w hw
    exact deriv_limit ho (h.n i) (fun j t ht => ((s j).lin i).dn t ht) hw
      ((h.curvature.tendsto_at hw).neg.mul ((h.t i).tendsto_at hw))

theorem nonzero (h : DiscLimit p U k X K Y) (ho : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (s : ∀ j, FullSystem (c j) (L j) (k j) (X j) U) (hc : Tendsto c p (𝓝 0))
    (hk : K 0 ≠ 0) (hn : ∀ j i, ‖vec (X j i) 0‖ = 1) (i : Fin m) :
    ∃ w ∈ U, (Y i).y w ≠ 0 := by
  by_contra! hz
  have hlin := h.linear ho s hc i
  have ht : ∀ t ∈ U, (Y i).t t = 0 := fun t hut =>
    (hlin.dy t hut).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      ((ho.eventually_mem hut).mono hz))
  have hm : (Y i).n 0 = 0 := by
    have he := (hlin.dt 0 h0).unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((ho.eventually_mem h0).mono ht))
    simpa [hk] using he
  have hlim : Tendsto (fun j => ‖vec (X j i) 0‖) p (𝓝 ‖vec (Y i) 0‖) :=
    (((h.y i).tendsto_at h0).prodMk_nhds
      (((h.t i).tendsto_at h0).prodMk_nhds ((h.n i).tendsto_at h0))).norm
  have he := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => (hn j i).symm)
  simp [vec, hz 0 h0, ht 0 h0, hm] at he

theorem full (h : DiscLimit p U k X K Y) (ho : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (s : ∀ j, FullSystem (c j) (L j) (k j) (X j) U) (hc : Tendsto c p (𝓝 0))
    (hL : Tendsto L p (𝓝 0)) (hk : K 0 ≠ 0) (hn : ∀ j i, ‖vec (X j i) 0‖ = 1) :
    FullSystem 0 0 K Y U := by
  have hhol : ∀ᶠ j in (p : Filter ℕ), DifferentiableOn ℂ (k j) U :=
    Eventually.of_forall fun j => (s j).holo
  have hreg (w) (hw : w ∈ U) (hr : Regular Y w) :
      ∀ᶠ j in (p : Filter ℕ), Regular (X j) w :=
    eventually_all.mpr fun i => ((h.y i).tendsto_at hw).eventually_ne (hr i)
  refine ⟨⟨h.curvature.differentiableOn hhol ho, h.linear ho s hc, h.nonzero ho h0 s hc hk hn,
    ?_⟩, ?_⟩
  · intro w hw hr
    have hleft := (h.curvature.tendsto_at hw).const_mul 3
    have hright := tendsto_finsetSum Finset.univ fun i _ =>
      ((h.n i).tendsto_at hw).div ((h.y i).tendsto_at hw) (hr i)
    refine tendsto_nhds_unique hleft (hright.congr' ?_)
    filter_upwards [hreg w hw hr] with j hj using ((s j).trace w hw hj).symm
  · intro w hw hr
    have hd := h.curvature.deriv hhol ho
    have hdd := hd.deriv (hhol.mono fun j hj => hj.deriv ho) ho
    have hsumt := tendsto_finsetSum Finset.univ fun i _ =>
      ((h.t i).tendsto_at hw).div ((h.y i).tendsto_at hw) (hr i)
    have hsumn := tendsto_finsetSum Finset.univ fun i _ =>
      (((h.n i).tendsto_at hw).pow 2).div (((h.y i).tendsto_at hw).pow 2)
        (pow_ne_zero 2 (hr i))
    have kw := h.curvature.tendsto_at hw
    have hleft := (hdd.tendsto_at hw).add ((hd.tendsto_at hw).mul hsumt)
    have hright := kw.mul (((kw.pow 2).add hsumn).sub hL)
    refine tendsto_nhds_unique hleft (hright.congr' ?_)
    filter_upwards [hreg w hw hr] with j hj using ((s j).second w hw hj).symm

theorem regular_point (h : FullSystem 0 0 K Y U) (ho : IsOpen U) (hc : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) (hk : K 0 ≠ 0) : ∃ w ∈ U, K w ≠ 0 ∧ Regular Y w := by
  have hv := h.toTraceSystem.regular_near ho hc h0
  have he := (ho.eventually_mem h0).and ((h.holo.continuousOn.continuousAt
    (ho.mem_nhds h0)).eventually_ne hk)
  obtain ⟨w, hw, hu, hn⟩ := (hv.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨w, hu, hn, hw⟩

end DiscLimit

end Biharmonic
