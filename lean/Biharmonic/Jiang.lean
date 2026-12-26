-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Jiang.Green

@[expose] public section
noncomputable section
open Set Filter Topology Module MeasureTheory
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Jiang: first variation of the bienergy

`first_variation` is the formula `d/dt E₂(φ_t) = ∫ ⟨V, τ₂(φ)⟩ dvol` at `t = 0`, for variations
with compact support and metrics of any signature. `criticalBienergy_iff` is the theorem of
Jiang (1986). `jiangFirstVariation` is the statement used in the project. There are no external
inputs. -/

namespace Biharmonic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {h : E → Bil E} {g : F → Bil F} {U : Set F} {φ : E → F} {Ω K : Set E} {δ : ℝ}
  {Φ : ℝ → E → F}

theorem IsVariation.zero_mem (H : IsVariation φ Ω U K δ Φ) : (0 : ℝ) ∈ Ioo (-δ) δ :=
  ⟨by linarith [H.pos], H.pos⟩

theorem IsVariation.smap (H : IsVariation φ Ω U K δ Φ) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hg : MetricOn g U) : SMap g U (fun p : ℝ × E => Φ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω) where
  openU := hU
  openΩ := isOpen_Ioo.prod hΩ
  metric := hg
  maps := fun p hp => H.maps p.1 hp.1 hp.2
  smooth := H.smooth

/-- The variation field. -/
theorem IsVariation.field (H : IsVariation φ Ω U K δ Φ) (hΩ : IsOpen Ω) {u : E} (hu : u ∈ Ω) :
    deriv (fun t => Φ t u) 0 = fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (0, u) (1, 0) := by
  have hp : ((0 : ℝ), u) ∈ Ioo (-δ) δ ×ˢ Ω := ⟨H.zero_mem, hu⟩
  have d := (smooth_diff (isOpen_Ioo.prod hΩ) H.smooth hp).hasFDerivAt
  exact (d.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt 0 u)).deriv

theorem IsVariation.field_zero (H : IsVariation φ Ω U K δ Φ) {u : E} (hu : u ∈ Ω \ K) :
    deriv (fun t => Φ t u) 0 = 0 := by
  have e : (fun t => Φ t u) =ᶠ[𝓝 0] fun _ => φ u := by
    filter_upwards [isOpen_Ioo.mem_nhds H.zero_mem] with t ht using H.fixed t ht u hu
  rw [e.deriv_eq, deriv_const]

theorem IsVariation.field_smooth (H : IsVariation φ Ω U K δ Φ) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ ∞ (fun u => deriv (fun t => Φ t u) 0) Ω := by
  have s := smooth_fderiv (isOpen_Ioo.prod hΩ) H.smooth
  have s1 : ContDiffOn ℝ ∞ (fun u : E => fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (0, u) (1, 0)) Ω :=
    (s.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun u hu => ⟨H.zero_mem, hu⟩).clm_apply
      contDiffOn_const
  exact s1.congr fun u hu => H.field hΩ hu

/-- Pointwise first variation: the derivative of the density is `⟨V, τ₂⟩` plus a divergence. -/
theorem density_variation (hΩ : IsOpen Ω) (hU : IsOpen U) (hm : MetricOn h Ω) (hg : MetricOn g U)
    (Hφ : SMap g U φ Ω) (H : IsVariation φ Ω U K δ Φ) {u : E} (hu : u ∈ Ω) :
    fderiv ℝ (dens h g fun p : ℝ × E => Φ p.1 p.2) (0, u) (1, 0) =
      g (φ u) (deriv (fun t => Φ t u) 0) (bitensionOf h g φ u) * volDensity h u +
      tr (fderiv ℝ (fun v => volDensity h v •
        fluxVec h g φ (fun w => deriv (fun t => Φ t w) 0) (tensionOf h g φ) v) u) := by
  have HΦ := H.smap hΩ hU hg
  have hφ : ∀ v ∈ Ω, φ v = (fun p : ℝ × E => Φ p.1 p.2) (0, v) := fun v hv => (H.start v hv).symm
  let V : E → F := fun w => deriv (fun t => Φ t w) 0
  have sV : ContDiffOn ℝ ∞ V Ω := H.field_smooth hΩ
  have sτ := smooth_tension hm Hφ
  change _ = g (φ u) (V u) (bitensionOf h g φ u) * volDensity h u +
    tr (fderiv ℝ (fun v => volDensity h v • fluxVec h g φ V (tensionOf h g φ) v) u)
  rw [fderiv_dens hΩ hm HΦ H.zero_mem hu,
    cov_time (V := V) hΩ HΦ H.zero_mem hφ (fun v hv => H.field hΩ hv) hu,
    ← tension_slice hΩ HΦ H.zero_mem hφ hu,
    show Φ ((0 : ℝ), u).1 ((0 : ℝ), u).2 = φ u from H.start u hu,
    tr_fderiv_density hΩ hm hu (smooth_diff hΩ (smooth_fluxVec hm Hφ sV sτ) hu),
    tr_fluxVec hm Hφ sV sτ hu, bitensionOf_eq, map_add, add_apply,
    traceCurv_symm (V := V) (W := tensionOf h g φ) hm Hφ hu,
    map_sub]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- First variation formula of the bienergy (Jiang 1986). -/
theorem first_variation (hΩ : IsOpen Ω) (hU : IsOpen U) (hm : MetricOn h Ω) (hg : MetricOn g U)
    (hφU : MapsTo φ Ω U) (hφ : ContDiffOn ℝ ∞ φ Ω) (H : IsVariation φ Ω U K δ Φ) :
    HasDerivAt (fun t => bienergy h g (Φ t) K)
      (∫ u in K, g (φ u) (deriv (fun t => Φ t u) 0) (bitensionOf h g φ u) * volDensity h u
        ∂(finBasis ℝ E).addHaar) 0 := by
  have HΦ := H.smap hΩ hU hg
  have Hφ : SMap g U φ Ω := ⟨hU, hΩ, hg, hφU, hφ⟩
  have sV := H.field_smooth hΩ
  have sτ := smooth_tension hm Hφ
  have sv := smooth_volDensity hm.smooth hm.nondeg
  have sZ : ContDiffOn ℝ ∞ (fun v => volDensity h v •
      fluxVec h g φ (fun w => deriv (fun t => Φ t w) 0) (tensionOf h g φ) v) Ω :=
    sv.smul (smooth_fluxVec hm Hφ sV sτ)
  have d := hasDerivAt_setIntegral (μ := (finBasis ℝ E).addHaar) H.pos hΩ H.compact H.sub
    (smooth_dens hΩ hm HΦ)
  have e1 : (fun t => bienergy h g (Φ t) K) =ᶠ[𝓝 0] fun t => ∫ u in K,
      dens h g (fun p : ℝ × E => Φ p.1 p.2) (t, u) ∂(finBasis ℝ E).addHaar := by
    filter_upwards [isOpen_Ioo.mem_nhds H.zero_mem] with t ht
    refine setIntegral_congr_fun H.compact.measurableSet fun u hu => ?_
    simp only [dens]
    rw [tension_slice hΩ HΦ ht (fun _ _ => rfl) (H.sub hu)]
  refine (d.congr_of_eventuallyEq e1).congr_deriv ?_
  rw [setIntegral_congr_fun H.compact.measurableSet fun u hu =>
    density_variation hΩ hU hm hg Hφ H (H.sub hu)]
  have c1 : ContinuousOn (fun u => g (φ u) (deriv (fun t => Φ t u) 0) (bitensionOf h g φ u) *
      volDensity h u) K :=
    ((((Hφ.sg.clm_apply sV).clm_apply (smooth_bitension hm Hφ)).mul sv).continuousOn).mono H.sub
  have c2 : ContinuousOn (fun u => tr (fderiv ℝ (fun v => volDensity h v •
      fluxVec h g φ (fun w => deriv (fun t => Φ t w) 0) (tensionOf h g φ) v) u)) K :=
    (trL.continuous.comp_continuousOn (smooth_fderiv hΩ sZ).continuousOn).mono H.sub
  rw [integral_add (c1.integrableOn_compact H.compact) (c2.integrableOn_compact H.compact),
    setIntegral_tr_fderiv hΩ H.compact H.sub (sZ.of_le (by simp)) fun u hu => ?_, add_zero]
  rw [fluxVec_zero H.compact.isClosed hΩ (fun v hv => H.field_zero hv) hu, smul_zero]

/-- The variation `φ + t χ w`. -/
theorem exists_variation (hU : IsOpen U) (hφU : MapsTo φ Ω U) (hφ : ContDiffOn ℝ ∞ φ Ω)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (w : F) :
    ∃ δ, IsVariation φ Ω U (tsupport χ) δ fun t u => φ u + (t * χ u) • w := by
  obtain ⟨ε, hε, hsub⟩ := (hc.isCompact.image_of_continuousOn
    (hφ.continuousOn.mono hs)).exists_thickening_subset_open hU (by
      rintro _ ⟨u, hu, rfl⟩; exact hφU (hs hu))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD : 0 < C * ‖w‖ + 1 := by positivity
  refine ⟨ε / (C * ‖w‖ + 1), div_pos hε hD, hc.isCompact, hs, ?_, ?_, ?_, ?_⟩
  · have s1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => φ p.2)
        (Ioo (-(ε / (C * ‖w‖ + 1))) (ε / (C * ‖w‖ + 1)) ×ˢ Ω) :=
      hφ.comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact s1.add ((contDiff_fst.mul (hχ.comp contDiff_snd)).smul contDiff_const).contDiffOn
  · intro t ht u hu
    by_cases hut : u ∈ tsupport χ
    · refine hsub (Metric.mem_thickening_iff.2 ⟨φ u, mem_image_of_mem _ hut, ?_⟩)
      have h1 : |t| < ε / (C * ‖w‖ + 1) := abs_lt.2 ht
      have h2 : |t| * (C * ‖w‖ + 1) < ε := (lt_div_iff₀ hD).1 h1
      have h3 : ‖χ u‖ * ‖w‖ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (hC u) (norm_nonneg _)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs t, mul_assoc]
      nlinarith [abs_nonneg t]
    · simpa [image_eq_zero_of_notMem_tsupport hut] using hφU hu
  · intro u _; simp
  · intro t _ u hu
    simp [image_eq_zero_of_notMem_tsupport hu.2]

/-- Jiang's theorem in coordinates, for metrics of any signature. -/
theorem criticalBienergy_iff (hΩ : IsOpen Ω) (hU : IsOpen U) (hm : MetricOn h Ω)
    (hg : MetricOn g U) (hφU : MapsTo φ Ω U) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    CriticalBienergy h g U φ Ω ↔ ∀ u ∈ Ω, bitensionOf h g φ u = 0 := by
  have Hφ : SMap g U φ Ω := ⟨hU, hΩ, hg, hφU, hφ⟩
  constructor
  · intro hcrit
    have key : ∀ w : F, ∀ u ∈ Ω, g (φ u) w (bitensionOf h g φ u) * volDensity h u = 0 := by
      intro w
      have cf : ContinuousOn (fun u => g (φ u) w (bitensionOf h g φ u) * volDensity h u) Ω :=
        (((Hφ.sg.clm_apply contDiffOn_const).clm_apply (smooth_bitension hm Hφ)).mul
          (smooth_volDensity hm.smooth hm.nondeg)).continuousOn
      have ae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (μ := (finBasis ℝ E).addHaar) (cf.locallyIntegrableOn hΩ.measurableSet)
        (fun χ hχ hc hs => by
          obtain ⟨δ, H⟩ := exists_variation hU hφU hφ hχ hc hs w
          have h1 := (first_variation hΩ hU hm hg hφU hφ H).unique (hcrit _ _ _ H)
          have h2 : ∀ u, deriv (fun t : ℝ => φ u + (t * χ u) • w) 0 = χ u • w := fun u => by
            have := (((hasDerivAt_id (0 : ℝ)).mul_const (χ u)).smul_const w).const_add (φ u)
            simpa using this.deriv
          rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ)
            fun u hu => by rw [image_eq_zero_of_notMem_tsupport hu, zero_smul]]
          congr 1
          funext u
          rw [h2]
          simp [mul_assoc])
      exact Measure.eqOn_open_of_ae_eq (μ := (finBasis ℝ E).addHaar)
        ((ae_restrict_iff' hΩ.measurableSet).2 ae) hΩ cf continuousOn_const
    intro u hu
    refine hg.nondeg _ (hφU hu) _ fun w => ?_
    rw [hg.symm _ (hφU hu)]
    exact (mul_eq_zero.1 (key w u hu)).resolve_right (volDensity_ne (hm.nondeg u hu))
  · intro hB K δ Φ H
    refine (first_variation hΩ hU hm hg hφU hφ H).congr_deriv ?_
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) H.compact.measurableSet fun u hu => ?_]
    · simp
    · simp [hB u (H.sub hu)]

/-- The first variation criterion for Riemannian metrics in coordinates. -/
theorem jiangFirstVariation (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    JiangFirstVariation E F :=
  fun _ _ _ _ _ hΩ hU hm hg _ _ hφU hφ => criticalBienergy_iff hΩ hU hm hg hφU hφ

end Biharmonic
