-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Finset Filter Set Metric
open scoped Topology
namespace Biharmonic

/-- The limit of the rational trace on a ray contradicts its negative constant value. -/
theorem exp_trace_impossible {m : ℕ} (A B C : Fin m → ℂ)
    (hne : ∀ i, A i ≠ 0 ∨ B i ≠ 0 ∨ C i ≠ 0)
    (ht : ∀ z : ℂ, z ≠ 0 → (∀ i, A i + (B i * z + C i / z) ≠ 0) →
      ∑ i, (B i * z + C i / z) / (A i + (B i * z + C i / z)) = -3) :
    False := by
  classical
  let F := 𝓝[≠] (0 : ℂ)
  let g := fun i (t : ℂ) => B i * t⁻¹ + C i / t⁻¹
  have h0 : Tendsto (fun z : ℂ => z) F (𝓝 0) := nhdsWithin_le_nhds
  have ht0 : ∀ᶠ t in F, t ≠ 0 := self_mem_nhdsWithin
  have step (i) : ∃ r : ℂ, 0 ≤ r.re ∧ (∀ᶠ t in F, A i + g i t ≠ 0) ∧
      Tendsto (fun t => g i t / (A i + g i t)) F (𝓝 r) := by
    have small : Tendsto (fun t => C i * t) F (𝓝 0) := by
      simpa using h0.const_mul (C i)
    by_cases hb : B i = 0
    · by_cases ha : A i = 0
      · have hc : C i ≠ 0 := by simpa [ha, hb] using hne i
        have hn : ∀ᶠ t in F, A i + g i t ≠ 0 := by
          filter_upwards [ht0] with t ht'
          simp [ha, hb, g, div_eq_mul_inv, ht', hc]
        refine ⟨1, by simp, hn, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [hn] with t ht'
        rw [ha, zero_add] at ht' ⊢
        exact (div_self ht').symm
      · have hg : Tendsto (g i) F (𝓝 0) := by simpa [g, hb, div_eq_mul_inv] using small
        have hd : Tendsto (fun t => A i + g i t) F (𝓝 (A i)) := by
          simpa using hg.const_add (A i)
        have hlim := hg.div hd ha
        rw [zero_div] at hlim
        exact ⟨0, by simp, hd.eventually_ne ha, hlim⟩
    · have hg : Tendsto (fun t => t * g i t) F (𝓝 (B i)) := by
        have hh : Tendsto (fun t => B i + t * (C i * t)) F (𝓝 (B i)) := by
          simpa using (h0.mul small).const_add (B i)
        refine hh.congr' ?_
        filter_upwards [ht0] with t htn
        simp only [g, div_eq_mul_inv, inv_inv]
        field_simp
      have hd : Tendsto (fun t => t * (A i + g i t)) F (𝓝 (B i)) := by
        simpa only [mul_add, zero_mul, zero_add] using (h0.mul_const (A i)).add hg
      refine ⟨1, by simp, (hd.eventually_ne hb).mono fun _ hh => right_ne_zero_of_mul hh, ?_⟩
      have he := hg.div hd hb
      rw [div_self hb] at he
      exact he.congr' (ht0.mono fun t htn => mul_div_mul_left (g i t) (A i + g i t) htn)
  choose r hr hne' hlim using step
  have he : ∀ᶠ t in F, (∑ i, g i t / (A i + g i t)) = -3 := by
    filter_upwards [ht0, eventually_all.mpr hne'] with t ht' ha using ht t⁻¹ (inv_ne_zero ht') ha
  have hsum : ∑ i, r i = -3 := tendsto_nhds_unique
    (tendsto_finsetSum _ (fun i _ => hlim i)) (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  have hpos : 0 ≤ (∑ i, r i).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ => hr i)
  rw [hsum] at hpos
  norm_num at hpos

end Biharmonic
