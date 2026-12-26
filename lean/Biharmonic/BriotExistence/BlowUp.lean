-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.BriotExistence.Contraction

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace Biharmonic.BBExistence

section Factor

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- Analytic Hadamard factorization `f (x + y) = f x + L y y` with `L` analytic at `0`. -/
lemma exists_factor {f : X → F} {x : X} (hf : AnalyticAt ℂ f x) :
    ∃ L : X → X →L[ℂ] F, AnalyticAt ℂ L 0 ∧ ∀ᶠ y in 𝓝 0, f (x + y) = f x + L y y := by
  obtain ⟨p, r, hp⟩ := hf
  have hrad : 0 < p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]; exact hp.r_pos.trans_le hp.r_le
  refine ⟨p.shift.sum, (p.shift.hasFPowerSeriesOnBall hrad).analyticAt, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : X) hp.r_pos] with y hy
  have h1 := hp.hasSum hy
  have hy' : y ∈ Metric.eball (0 : X) p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]; exact Metric.eball_subset_eball hp.r_le hy
  have h2 := (ContinuousLinearMap.apply ℂ F y).hasSum (p.shift.hasSum hy')
  have h3 : HasSum (fun n => p (n + 1) fun _ => y) (p.shift.sum y y) := by
    refine h2.congr_fun fun n => ?_
    change _ = (p (n + 1)).curryRight (fun _ => y) y
    rw [ContinuousMultilinearMap.curryRight_apply]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have h4 := (hasSum_nat_add_iff' 1).2 h1
  have h5 := h3.unique h4
  rw [h5]
  simp [hp.coeff_zero]

end Factor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The step `u = u₀ + z v`. It changes the linear part from `A` to `A - 1`. -/
theorem solvable_of_sub_one [FiniteDimensional ℂ E] (A : E →L[ℂ] E)
    (hinj : Function.Injective (ContinuousLinearMap.id ℂ E - A))
    (hnext : Solvable (A - ContinuousLinearMap.id ℂ E)) : Solvable A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  intro 𝓕 u₀ h𝓕 h0 hd
  obtain ⟨L, hL, hfac⟩ := exists_factor h𝓕
  rw [h0] at hfac
  simp only [zero_add] at hfac
  -- the linear part in terms of `L`
  have hLA : ∀ w : E, L 0 (0, w) = A w := by
    have hin : HasFDerivAt (fun w : E => ((0 : ℂ), w)) (ContinuousLinearMap.inr ℂ ℂ E) 0 :=
      (ContinuousLinearMap.inr ℂ ℂ E).hasFDerivAt
    have h1 : HasFDerivAt (fun y : ℂ × E => L y y) (L 0) 0 := by
      have h := hL.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : ℂ × E))
      refine h.congr_fderiv ?_
      ext y <;> simp
    have h2 : HasFDerivAt (fun w : E => L (0, w) (0, w))
        ((L 0).comp (ContinuousLinearMap.inr ℂ ℂ E)) 0 :=
      HasFDerivAt.comp (g := fun y : ℂ × E => L y y) (f := fun w : E => ((0 : ℂ), w)) (0 : E) h1 hin
    have h3 : HasFDerivAt (fun w : E => 𝓕 (0, u₀ + w)) (A.comp (ContinuousLinearMap.id ℂ E)) 0 :=
      HasFDerivAt.comp (g := fun u => 𝓕 (0, u)) (0 : E) (by simpa using hd)
        ((hasFDerivAt_id (0 : E)).const_add u₀)
    have hcont : Tendsto (fun w : E => ((0 : ℂ), w)) (𝓝 0) (𝓝 (0 : ℂ × E)) :=
      hin.continuousAt.tendsto
    have h4 : (fun w : E => 𝓕 (0, u₀ + w)) =ᶠ[𝓝 0] fun w => L (0, w) (0, w) := by
      filter_upwards [hcont.eventually hfac] with w hw
      simpa using hw
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique h2
    intro w
    simpa using (congrArg (fun T : E →L[ℂ] E => T w) h5).symm
  -- the new system
  let 𝓖 : ℂ × E → E := fun p => L (p.1, p.1 • p.2) (1, p.2) - p.2
  have hzero : ∀ v : E, 𝓖 (0, v) = L 0 (1, 0) + (A v - v) := by
    intro v
    have h1 : ((1 : ℂ), v) = (1, 0) + (0, v) := by simp
    have h2 : 𝓖 (0, v) = L 0 (1, v) - v := by simp [𝓖, ← Prod.zero_eq_mk]
    rw [h2, h1, map_add, hLA]
    abel
  have hsurj : Function.Surjective (ContinuousLinearMap.id ℂ E - A) :=
    (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.id ℂ E - A : E →L[ℂ] E) : E →ₗ[ℂ] E))).1 hinj
  obtain ⟨v₀, hv₀⟩ := hsurj (L 0 (1, 0))
  have h𝓖0 : 𝓖 (0, v₀) = 0 := by
    rw [hzero, ← hv₀]; simp
  have h𝓖 : AnalyticAt ℂ 𝓖 (0, v₀) := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × E => (p.1, p.1 • p.2)) (0, v₀) :=
      analyticAt_fst.prod (analyticAt_fst.smul analyticAt_snd)
    have h2 : AnalyticAt ℂ (fun p : ℂ × E => L (p.1, p.1 • p.2)) (0, v₀) :=
      AnalyticAt.comp_of_eq hL h1 (by simp)
    have h3 : AnalyticAt ℂ (fun p : ℂ × E => ((1 : ℂ), p.2)) (0, v₀) :=
      analyticAt_const.prod analyticAt_snd
    have h4 : AnalyticAt ℂ (fun p : ℂ × E => L (p.1, p.1 • p.2) (1, p.2)) (0, v₀) :=
      AnalyticAt.comp₂ (h := fun q : ((ℂ × E) →L[ℂ] E) × (ℂ × E) => q.1 q.2)
        ((ContinuousLinearMap.id ℂ ((ℂ × E) →L[ℂ] E)).analyticAt_bilinear _) h2 h3
    exact h4.sub analyticAt_snd
  have h𝓖d : HasFDerivAt (fun v => 𝓖 (0, v)) (A - ContinuousLinearMap.id ℂ E) v₀ := by
    simp only [hzero]
    exact (A.hasFDerivAt.sub (hasFDerivAt_id v₀)).const_add _
  obtain ⟨v, hv, -, hode⟩ := hnext 𝓖 v₀ h𝓖 h𝓖0 h𝓖d
  refine ⟨fun z => u₀ + z • v z, analyticAt_const.add (analyticAt_id.smul hv), by simp, ?_⟩
  have htend : Tendsto (fun z : ℂ => (z, z • v z)) (𝓝 0) (𝓝 (0 : ℂ × E)) := by
    have h1 : ContinuousAt (fun z : ℂ => (z, z • v z)) 0 :=
      continuousAt_id.prodMk (continuousAt_id.smul hv.continuousAt)
    simpa [ContinuousAt, ← Prod.zero_eq_mk] using h1
  filter_upwards [hode, htend.eventually hfac, hv.eventually_analyticAt] with z hz hF hvz
  have hderiv : HasDerivAt (fun z => u₀ + z • v z) (z • deriv v z + (1 : ℂ) • v z) z :=
    ((hasDerivAt_id z).smul hvz.differentiableAt.hasDerivAt).const_add u₀
  have hsplit : ((z, z • v z) : ℂ × E) = z • ((1 : ℂ), v z) := by simp
  have hF' : 𝓕 (z, u₀ + z • v z) = z • L (z, z • v z) (1, v z) := by
    have h1 : 𝓕 (z, u₀ + z • v z) = L (z, z • v z) (z, z • v z) := by simpa using hF
    rw [h1, ← map_smul, ← hsplit]
  rw [hderiv.deriv, hF', hz]
  simp [𝓖]

end Biharmonic.BBExistence
