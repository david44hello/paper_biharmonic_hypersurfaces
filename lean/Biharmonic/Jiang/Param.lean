-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
set_option linter.unusedSectionVars false

/-! # Jiang: derivative of an integral over a compact set
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_hasDerivAt (t : ℝ) (u : E) : HasDerivAt (fun s : ℝ => (s, u)) ((1 : ℝ), (0 : E)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t u)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hasDerivAt_setIntegral {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {δ : ℝ} (hδ : 0 < δ)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ) δ ×ˢ Ω)) :
    HasDerivAt (fun t => ∫ u in K, f (t, u) ∂μ) (∫ u in K, fderiv ℝ f (0, u) (1, 0) ∂μ) 0 := by
  have hS : IsOpen (Ioo (-δ) δ ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have cf : ContinuousOn (fun p => fderiv ℝ f p (1, 0)) (Ioo (-δ) δ ×ˢ Ω) :=
    (hf.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const
  have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ Ioo (-δ) δ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (cf.mono (prod_mono hsub hKΩ))
  have slice : ∀ {G : ℝ × E → ℝ}, ContinuousOn G (Ioo (-δ) δ ×ˢ Ω) → ∀ t ∈ Ioo (-δ) δ,
      ContinuousOn (fun u => G (t, u)) K := by
    intro G hG t ht
    have m : MapsTo (fun u : E => (t, u)) K (Ioo (-δ) δ ×ˢ Ω) := fun u hu => ⟨ht, hKΩ hu⟩
    exact hG.comp (Continuous.prodMk_right t).continuousOn m
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (F := fun t u => f (t, u)) (F' := fun t u => fderiv ℝ f (t, u) (1, 0))
    (s := Icc (-(δ / 2)) (δ / 2)) (bound := fun _ => M) (Icc_mem_nhds (by linarith) (by linarith))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact (slice hf.continuousOn t ht).aestronglyMeasurable hK.measurableSet
  · exact (slice hf.continuousOn 0 h0).integrableOn_compact hK
  · exact (slice cf 0 h0).aestronglyMeasurable hK.measurableSet
  · exact ae_restrict_of_forall_mem hK.measurableSet fun u hu t ht => hM (t, u) ⟨ht, hu⟩
  · exact integrableOn_const hK.measure_lt_top.ne
  · refine ae_restrict_of_forall_mem hK.measurableSet fun u hu t ht => ?_
    have hp : (t, u) ∈ Ioo (-δ) δ ×ˢ Ω := ⟨hsub ht, hKΩ hu⟩
    have d := ((hf.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact d.comp_hasDerivAt t (line_hasDerivAt t u)

end Biharmonic
