-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Biharmonic
variable {m : ℕ} {U V : Set ℂ} {k : ℂ → ℂ} {c L : ℂ} {X : Fin m → Triple}

theorem TraceSystem.restrict (h : TraceSystem c k X U) (ho : IsOpen U)
    (hc : IsPreconnected U) (hv : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ U) :
    TraceSystem c k X V := by
  refine ⟨h.holo.mono hs, fun i => ⟨fun _ hw => (h.lin i).dy _ (hs hw),
    fun _ hw => (h.lin i).dt _ (hs hw), fun _ hw => (h.lin i).dn _ (hs hw)⟩,
    ?_, fun _ hw => h.trace _ (hs hw)⟩
  intro i
  obtain ⟨z, hz⟩ := hne
  obtain ⟨w, hw, hn⟩ := h.nonzero i
  have ha : AnalyticOnNhd ℂ (X i).y U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    exact fun u hu => ((h.lin i).dy u hu).differentiableAt.differentiableWithinAt
  by_contra! hzero
  have he : (X i).y =ᶠ[𝓝 z] (0 : ℂ → ℂ) :=
    (hv.eventually_mem hz).mono fun u hu => hzero u hu
  exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hs hz) he hw)

/-- Corollary 3.2 from Lemma 3.1. The bound on discs of radius one is already uniform. -/
theorem entire_constant (est : CurvatureEstimate m) (h : TraceSystem c k X univ)
    (z w : ℂ) : k z = k w := by
  obtain ⟨C, _, hC⟩ := est
  apply (differentiableOn_univ.mp h.holo).apply_eq_apply_of_bounded _ z w
  refine isBounded_iff_forall_norm_le.mpr ⟨C * (1 / 1 + Real.sqrt ‖c‖), ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hC c k X u 1 one_pos (h.restrict isOpen_univ isPreconnected_univ
    isOpen_ball ⟨u, mem_ball_self one_pos⟩ (subset_univ _))

/-- A nonzero solution with one index and nonzero ambient and spectral parameters. -/
theorem nonzero_example : Solves 1 3 10 (fun _ => 1) (fun _ _ => -3)
    (fun _ _ => 0) univ := by
  constructor
  · exact differentiableOn_const _
  · intro i z _
    simpa using hasDerivAt_const z (-3 : ℂ)
  · intro i z _
    simpa using hasDerivAt_const z (0 : ℂ)
  · intro z _
    simp
  · intro z _
    norm_num
    exact hasDerivAt_const z (0 : ℂ)

end Biharmonic
