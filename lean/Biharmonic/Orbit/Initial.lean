-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.OrbitBridge
public import Biharmonic.LinearExistence
@[expose] public section
noncomputable section
open Set Filter Matrix
open scoped Topology
namespace Biharmonic
open Orbit

/-- Lemma 4.2 with an arbitrary initial point. A regular point with nonzero
curvature can be used first. Transport by the fundamental matrix gives an
element of the orbit based at the prescribed point, even if the transverse
components all vanish there. -/
theorem TraceSystem.polynomial_not_identically_zero {m : ℕ} {c : ℂ} (L : ℂ)
    {k : ℂ → ℂ} {X : Fin m → Triple} {U : Set ℂ} (s : TraceSystem c k X U)
    (ho : IsOpen U) (hc : Convex ℝ U) {z : ℂ} (hz : z ∈ U)
    (hk : ∃ w ∈ U, k w ≠ 0) :
    ∃ G, InGroup c G ∧ (∀ i, (G *ᵥ (X i).atPoint z) 0 ≠ 0) ∧
      P c L (fun i => ratioA (G *ᵥ (X i).atPoint z))
        (fun i => ratioL (G *ᵥ (X i).atPoint z)) ≠ 0 := by
  obtain ⟨w, hw, hn⟩ := hk
  have hreg : ∀ᶠ t in 𝓝[≠] w, Regular X t := by
    refine eventually_all.mpr fun i => ?_
    have ha := (s.lin i).analytic_y ho
    rcases (ha w hw).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · obtain ⟨v, hv, hnv⟩ := s.nonzero i
      exact (hnv (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected hw h0 hv)).elim
    · exact hne
  have hev := (ho.eventually_mem hw).and
    ((s.holo.continuousOn.continuousAt (ho.mem_nhds hw)).eventually_ne hn)
  obtain ⟨t, hr, ht, hkt⟩ := (hreg.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hne : ∃ i, (X i).atPoint t 1 ≠ 0 ∨ (X i).atPoint t 2 ≠ 0 := by
    by_contra! h0
    have hz' (i) : (X i).n t = 0 := (h0 i).2
    have h := s.trace t ht hr
    simp [hz'] at h
    exact hkt h
  obtain ⟨G, hG, hy, hP⟩ := exists_P_ne_zero c L (fun i => (X i).atPoint t) hr hne
  obtain ⟨M, -, hM, -, hact⟩ := exists_frame fundamentalBasis ho hc hz c s.holo
  have he (i) : (G * M t) *ᵥ (X i).atPoint z = G *ᵥ (X i).atPoint t := by
    rw [← mulVec_mulVec, hact _ (s.lin i) t ht]
  refine ⟨G * M t, hG.mul (hM t ht), ?_, ?_⟩
  · simp only [he]; exact hy
  · simp only [he]; exact hP

end Biharmonic
