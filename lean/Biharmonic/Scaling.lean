-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Transport
public import Biharmonic.Infinity
public import Biharmonic.GermSystem
@[expose] public section
noncomputable section
open Set Filter Metric MvPolynomial
open scoped Topology

namespace Biharmonic
open Mero

variable {m : ℕ} {z w : ℂ} {U V : Set ℂ}
  {k K : ℂ → ℂ} {a l A L : Fin m → ℂ → ℂ}

/-- A pointwise limit after dilation. The scale and sample points can depend
on the chosen regular point in the limiting domain. -/
def SampleLimit (U : Set ℂ) (k : ℂ → ℂ) (a l : Fin m → ℂ → ℂ)
    (t : ℂ) (b d : Fin m → ℂ) : Prop :=
  ∃ (𝓕 : Ultrafilter ℕ) (u δ : ℕ → ℂ), (∀ᶠ j in (𝓕 : Filter ℕ), u j ∈ U ∧
      ContinuousAt k (u j) ∧ ∀ i, ContinuousAt (a i) (u j) ∧ ContinuousAt (l i) (u j)) ∧
    Tendsto δ (𝓕 : Filter ℕ) (𝓝 0) ∧ Tendsto (fun j => δ j * k (u j)) (𝓕 : Filter ℕ) (𝓝 t) ∧
    (∀ i, Tendsto (fun j => δ j * a i (u j)) (𝓕 : Filter ℕ) (𝓝 (b i))) ∧
    (∀ i, Tendsto (fun j => δ j * l i (u j)) (𝓕 : Filter ℕ) (𝓝 (d i)))

def chartFamily (u : ℂ) (k : ℂ → ℂ) (a l : Fin m → ℂ → ℂ) (i : Direction m) (z : ℂ) :=
  chartPoint u (k z) (fun j => a j z) (fun j => l j z) i

theorem chart_mero (u : ℂ) (hk : MeromorphicAt k z) (ha : ∀ i, MeromorphicAt (a i) z)
    (hl : ∀ i, MeromorphicAt (l i) z) (i : Direction m) :
    MeromorphicAt (chartFamily u k a l i) z := by
  rcases i with _ | (i | i)
  · exact (analyticAt_const (v := u)).meromorphicAt.div hk
  · exact (ha i).div hk
  · exact (hl i).div hk

theorem chart_germ (u : ℂ) (hk : MeromorphicAt k z) (ha : ∀ i, MeromorphicAt (a i) z)
    (hl : ∀ i, MeromorphicAt (l i) z) (hn : ∀ᶠ v in 𝓝[≠] z, k v ≠ 0) :
    (fun i => germ _ (chart_mero u hk ha hl i)) =
      chartPoint (algebraMap ℂ (Local z) u) (germ _ hk)
        (fun i => germ _ (ha i)) (fun i => germ _ (hl i)) := by
  funext i
  rcases i with _ | (i | i)
  · exact Mero.div_eq (f := fun _ => u) analyticAt_const.meromorphicAt hk hn
  · exact Mero.div_eq (ha i) hk hn
  · exact Mero.div_eq (hl i) hk hn

theorem SampleLimit.project {t : ℂ} {b d : Fin m → ℂ}
    (hs : SampleLimit U k a l t b d) (ht : t ≠ 0) :
    ∃ (𝓕 : Ultrafilter ℕ) (u : ℕ → ℂ), (∀ᶠ j in (𝓕 : Filter ℕ), u j ∈ U ∧
      ∀ i, ContinuousAt (chartFamily 1 k a l i) (u j)) ∧
      ∀ i, Tendsto (fun j => chartFamily 1 k a l i (u j)) (𝓕 : Filter ℕ) (𝓝 (chartPoint 0 t b d i)) := by
  obtain ⟨𝓕, u, δ, hu, he, hk, ha, hl⟩ := hs
  have hn : ∀ᶠ j in (𝓕 : Filter ℕ), δ j ≠ 0 ∧ k (u j) ≠ 0 :=
    (hk.eventually_ne ht).mono fun _ h => mul_ne_zero_iff.mp h
  refine ⟨𝓕, u, ?_, ?_⟩
  · filter_upwards [hn, hu] with j hj hj'
    refine ⟨hj'.1, ?_⟩
    rintro (_ | (i | i))
    · exact (continuousAt_const (y := (1 : ℂ))).div hj'.2.1 hj.2
    · exact (hj'.2.2 i).1.div hj'.2.1 hj.2
    · exact (hj'.2.2 i).2.div hj'.2.1 hj.2
  · rintro (_ | (i | i))
    · refine (he.div hk ht).congr' ?_
      filter_upwards [hn] with j hj
      simp only [chartFamily, chartPoint]
      simpa only [Pi.div_apply, mul_one] using mul_div_mul_left (1 : ℂ) (k (u j)) hj.1
    · refine ((ha i).div hk ht).congr' ?_
      filter_upwards [hn] with j hj using mul_div_mul_left _ _ hj.1
    · refine ((hl i).div hk ht).congr' ?_
      filter_upwards [hn] with j hj using mul_div_mul_left _ _ hj.1

/-- A rescaled limit with nonzero curvature is impossible when the original field
has transcendence degree at most two. This combines (4.2) with Sections 4.2–4.4. -/
theorem no_scaled_limit
    (hc : IsPreconnected U) (hz : z ∈ U)
    (hk : AnalyticOnNhd ℂ k U) (hkz : k z ≠ 0)
    (ha : ∀ i, MeromorphicOn (a i) U) (hl : ∀ i, MeromorphicOn (l i) U)
    (hmem : germ k (hk z hz).meromorphicAt ∈
      ratioField (fun i => germ _ (ha i z hz)) (fun i => germ _ (hl i z hz)))
    (hdeg : Algebra.trdeg ℂ (ratioField (fun i => germ _ (ha i z hz))
      (fun i => germ _ (hl i z hz))) ≤ 2)
    (s : Solves m 0 0 K L A V) (ho : IsOpen V) (hw : w ∈ V) (hn : K w ≠ 0)
    (hs : ∀ᶠ t in 𝓝 w, SampleLimit U k a l (K t) (fun i => A i t) (fun i => L i t)) :
    False := by
  have hmk := (hk z hz).meromorphicAt
  have hK := (s.holo.analyticOnNhd ho w hw).meromorphicAt
  have hA (i) := (DifferentiableOn.analyticOnNhd
    (f := A i) (fun x hx => (s.da i x hx).differentiableAt.differentiableWithinAt)
    ho w hw).meromorphicAt
  have hL (i) := (DifferentiableOn.analyticOnNhd
    (f := L i) (fun x hx => (s.dl i x hx).differentiableAt.differentiableWithinAt)
    ho w hw).meromorphicAt
  have hnK := (s.holo.continuousOn.continuousAt (ho.mem_nhds hw)).eventually_ne hn
  have hnk := (hk z hz).continuousAt.eventually_ne hkz
  apply (s.degree_obstruction ho hw hn hA hL hK).not_ge
  apply degree_at_infinity (germ k hmk) _ _ _ _ _ (germ_ne_zero hmk
    (hk z hz).continuousAt hkz) hmem hdeg
  intro P hp
  have hx (i) : MeromorphicOn (chartFamily 1 k a l i) U :=
    fun v hv => chart_mero 1 (hk v hv).meromorphicAt (fun j => ha j v hv) (fun j => hl j v hv) i
  have hy := chart_mero 0 hK hA hL
  have h1 := chart_germ 1 hmk (fun i => ha i z hz) (fun i => hl i z hz)
    (hnk.filter_mono nhdsWithin_le_nhds)
  have h0 := chart_germ 0 hK hA hL (hnK.filter_mono nhdsWithin_le_nhds)
  rw [map_one] at h1
  rw [map_zero] at h0
  rw [← h1] at hp
  rw [← h0]
  apply transfer_limit P hc hx hz hp hy
  exact ((hs.and hnK).mono fun _ h => h.1.project h.2).filter_mono nhdsWithin_le_nhds

end Biharmonic
