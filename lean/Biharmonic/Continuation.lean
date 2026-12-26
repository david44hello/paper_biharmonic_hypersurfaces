-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Linear
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
variable {m : ℕ} {U : Set ℂ} {k : ℂ → ℂ} {c L : ℂ} {X : Fin m → Triple}
  {z : ℂ}

private theorem clear_quotients (a : ℂ) (b d : Fin m → ℂ) (hn : ∀ i, d i ≠ 0) :
    a = ∑ i, b i / d i ↔
      a * (∏ j, d j) = ∑ i, b i * (∏ j ∈ Finset.univ.erase i, d j) := by
  have h : ∏ j, d j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  rw [← mul_left_inj' h, Finset.sum_mul]
  have hs : (∑ i, b i / d i * (∏ j, d j)) =
      ∑ i, b i * (∏ j ∈ Finset.univ.erase i, d j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase _ d hi, ← mul_assoc, div_mul_cancel₀ _ (hn i)]
  rw [hs]

/-- Analytic continuation of a sum of quotients from one regular point. -/
theorem continue_quotients {a : ℂ → ℂ} {b d : Fin m → ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a U) (hb : ∀ i, AnalyticOnNhd ℂ (b i) U)
    (hd : ∀ i, AnalyticOnNhd ℂ (d i) U) (hc : IsPreconnected U) (hz : z ∈ U)
    (hr : ∀ᶠ w in 𝓝 z, ∀ i, d i w ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, a w = ∑ i, b i w / d i w) :
    ∀ w ∈ U, (∀ i, d i w ≠ 0) → a w = ∑ i, b i w / d i w := by
  let F := a * (∏ j, d j)
  let G := ∑ i, b i * (∏ j ∈ Finset.univ.erase i, d j)
  have hf : AnalyticOnNhd ℂ F U :=
    ha.mul (Finset.univ.analyticOnNhd_prod fun i _ => hd i)
  have hg : AnalyticOnNhd ℂ G U :=
    Finset.univ.analyticOnNhd_sum fun i _ =>
      (hb i).mul ((Finset.univ.erase i).analyticOnNhd_prod fun j _ => hd j)
  have iff (w : ℂ) (hw : ∀ i, d i w ≠ 0) :
      a w = ∑ i, b i w / d i w ↔ F w = G w := by
    simpa only [F, G, Pi.mul_apply, Finset.prod_apply, Finset.sum_apply] using
      clear_quotients (a w) (fun i => b i w) (fun i => d i w) hw
  have heq : F =ᶠ[𝓝 z] G := by
    filter_upwards [hr, he] with w hw ew using (iff w hw).mp ew
  exact fun w hw hn => (iff w hn).mpr (hf.eqOn_of_preconnected_of_eventuallyEq hg hc hz heq hw)

private theorem second_iff (k d e L : ℂ) (y t n : Fin m → ℂ) (h : ∀ i, y i ≠ 0) :
    e + d * (∑ i, t i / y i) = k * (k ^ 2 + (∑ i, n i ^ 2 / y i ^ 2) - L) ↔
    e - k * (k ^ 2 - L) = ∑ i, (k * n i ^ 2 - d * t i * y i) / y i ^ 2 := by
  have hu : (∑ i, (k * n i ^ 2 - d * t i * y i) / y i ^ 2) =
      k * (∑ i, n i ^ 2 / y i ^ 2) - d * (∑ i, t i / y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := h i
    field_simp
  rw [hu]
  constructor <;> intro he <;> linear_combination he

/-- The linear equations propagate the two quotient identities beyond zeros of y. -/
theorem propagate (ho : IsOpen U) (hc : IsPreconnected U) (hz : z ∈ U)
    (hk : DifferentiableOn ℂ k U) (hx : ∀ i, (X i).Linear c k U)
    (hr : Regular X z)
    (hA : ∀ᶠ w in 𝓝 z, 3 * k w = ∑ i, (X i).n w / (X i).y w)
    (hB : ∀ᶠ w in 𝓝 z, deriv (deriv k) w + deriv k w * (∑ i, (X i).t w / (X i).y w) =
      k w * (k w ^ 2 + (∑ i, (X i).n w ^ 2 / (X i).y w ^ 2) - L)) :
    FullSystem c L k X U := by
  have hy (i) : AnalyticOnNhd ℂ (X i).y U :=
    DifferentiableOn.analyticOnNhd (fun w hw => ((hx i).dy w hw).differentiableAt.differentiableWithinAt) ho
  have ht (i) : AnalyticOnNhd ℂ (X i).t U :=
    DifferentiableOn.analyticOnNhd (fun w hw => ((hx i).dt w hw).differentiableAt.differentiableWithinAt) ho
  have hn (i) : AnalyticOnNhd ℂ (X i).n U :=
    DifferentiableOn.analyticOnNhd (fun w hw => ((hx i).dn w hw).differentiableAt.differentiableWithinAt) ho
  have hv : ∀ᶠ w in 𝓝 z, Regular X w :=
    eventually_all.mpr fun i => (hy i z hz).continuousAt.eventually_ne (hr i)
  have ak := hk.analyticOnNhd ho
  have ad := (hk.deriv ho).analyticOnNhd ho
  have ae := ((hk.deriv ho).deriv ho).analyticOnNhd ho
  refine ⟨⟨hk, hx, fun i => ⟨z, hz, hr i⟩, ?_⟩, ?_⟩
  · exact continue_quotients (a := fun w => 3 * k w)
      (fun w hw => analyticAt_const.mul (ak w hw)) hn hy hc hz hv hA
  · have he := continue_quotients
      (a := fun w => deriv (deriv k) w - k w * (k w ^ 2 - L))
      (b := fun i w => k w * (X i).n w ^ 2 - deriv k w * (X i).t w * (X i).y w)
      (d := fun i w => (X i).y w ^ 2)
      (fun w hw => (ae w hw).sub ((ak w hw).mul (((ak w hw).pow 2).sub analyticAt_const)))
      (fun i w hw => ((ak w hw).mul ((hn i w hw).pow 2)).sub
        (((ad w hw).mul (ht i w hw)).mul (hy i w hw)))
      (fun i w hw => (hy i w hw).pow 2) hc hz
      (hv.mono fun _ hw i => pow_ne_zero 2 (hw i))
    have iffB (w) (hw : Regular X w) := second_iff (k w) (deriv k w) (deriv (deriv k) w)
      L (fun i => (X i).y w) (fun i => (X i).t w) (fun i => (X i).n w) hw
    specialize he ((hv.and hB).mono fun w h => (iffB w h.1).mp h.2)
    exact fun w hw hreg => (iffB w hreg).mpr (he w hw fun i => pow_ne_zero 2 (hreg i))

end Biharmonic
