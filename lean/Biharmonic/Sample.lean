-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Rescaling
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Biharmonic

variable {m : ℕ} {U V : Set ℂ} {k K : ℂ → ℂ} {c L : ℂ}
  {X Y : Fin m → Triple} {w δ : ℕ → ℂ} {d : ℕ → Fin m → ℂ}
  {p : Ultrafilter ℕ}

def rescaledK (k : ℂ → ℂ) (w δ : ℕ → ℂ) (j : ℕ) (t : ℂ) :=
  δ j * k (w j + δ j * t)

def rescaledX (X : Fin m → Triple) (w δ : ℕ → ℂ) (d : ℕ → Fin m → ℂ) (j : ℕ) (i : Fin m) :=
  Estimate.smulTriple (d j i) (Estimate.scaleTriple (w j) (δ j) (X i))

namespace DiscLimit

theorem sample (s : TraceSystem c k X U) (ho : IsOpen U)
    (h : DiscLimit p V (rescaledK k w δ) (rescaledX X w δ d) K Y)
    (hδ : Tendsto δ p (𝓝 0)) (hd : ∀ j i, d j i ≠ 0)
    {t : ℂ} (ht : t ∈ V) (hr : Regular Y t)
    (hu : ∀ j, w j + δ j * t ∈ U) :
    SampleLimit U k (fun i => (X i).aux) (fun i => (X i).lam) (K t)
      (fun i => (Y i).aux t) (fun i => (Y i).lam t) := by
  let u := fun j => w j + δ j * t
  have he : ∀ᶠ j in (p : Filter ℕ), Regular X (u j) :=
    eventually_all.mpr fun i =>
      (((h.y i).tendsto_at ht).eventually_ne (hr i)).mono fun _ hne =>
        right_ne_zero_of_mul hne
  refine ⟨p, u, δ, ?_, hδ, h.curvature.tendsto_at ht, ?_, ?_⟩
  · filter_upwards [he] with j hj
    refine ⟨hu j, s.holo.continuousOn.continuousAt (ho.mem_nhds (hu j)), fun i => ?_⟩
    have hy := ((s.lin i).dy _ (hu j)).continuousAt
    exact ⟨((s.lin i).dt _ (hu j)).continuousAt.neg.div hy (hj i),
      ((s.lin i).dn _ (hu j)).continuousAt.neg.div hy (hj i)⟩
  · intro i
    refine ((((h.t i).tendsto_at ht).neg).div ((h.y i).tendsto_at ht) (hr i)).congr ?_
    intro j
    change -(d j i * (δ j * (X i).t (u j))) / (d j i * (X i).y (u j)) =
      δ j * (-(X i).t (u j) / (X i).y (u j))
    rw [neg_div, mul_div_mul_left _ _ (hd j i), neg_div, mul_neg, mul_div_assoc]
  · intro i
    refine ((((h.n i).tendsto_at ht).neg).div ((h.y i).tendsto_at ht) (hr i)).congr ?_
    intro j
    change -(d j i * (δ j * (X i).n (u j))) / (d j i * (X i).y (u j)) =
      δ j * (-(X i).n (u j) / (X i).y (u j))
    rw [neg_div, mul_div_mul_left _ _ (hd j i), neg_div, mul_neg, mul_div_assoc]

theorem exclude (s : FullSystem c L k X U)
    (basis : Inputs.FundamentalBasis)
    (ho : IsOpen U) (hc : Convex ℝ U)
    (h : DiscLimit p V (rescaledK k w δ) (rescaledX X w δ d) K Y)
    (hδ : Tendsto δ p (𝓝 0)) (hd : ∀ j i, d j i ≠ 0)
    (hv : IsOpen V) (hvc : IsPreconnected V) (h0 : (0 : ℂ) ∈ V)
    (hu : ∀ j t, t ∈ V → w j + δ j * t ∈ U) (lim : FullSystem 0 0 K Y V)
    (hn : K 0 ≠ 0) : False := by
  obtain ⟨z, hz, hkz, hrz⟩ := regular_point lim hv hvc h0 hn
  obtain ⟨W, hW, hzw, sl⟩ := lim.local_solution hv hz hrz
  have hs : ∀ᶠ t in 𝓝 z, SampleLimit U k (fun i => (X i).aux) (fun i => (X i).lam)
      (K t) (fun i => (Y i).aux t) (fun i => (Y i).lam t) := by
    filter_upwards [hv.eventually_mem hz, lim.eventually_regular hz hrz] with t ht hr
    exact sample s.toTraceSystem ho h hδ hd ht hr (fun j => hu j t ht)
  have hreg : ∀ᶠ j in (p : Filter ℕ), Regular X (w j + δ j * z) :=
    eventually_all.mpr fun i =>
      (((h.y i).tendsto_at hz).eventually_ne (hrz i)).mono fun _ hne =>
        right_ne_zero_of_mul hne
  obtain ⟨j, hj, hj'⟩ := (hreg.and ((h.curvature.tendsto_at hz).eventually_ne hkz)).exists
  exact s.exclude_limit basis ho hc (hu j z hz) hj (right_ne_zero_of_mul hj')
    hW hzw hkz sl hs

end DiscLimit
end Biharmonic
