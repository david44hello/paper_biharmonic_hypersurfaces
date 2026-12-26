-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Paper.Statements
public import Biharmonic.Consequences

@[expose] public section
noncomputable section
open Set Module Filter Manifold Metric
open scoped Topology ContDiff
namespace Biharmonic

/-- Corollary 3.2. For the trace system on a connected open set, if a curvature germ extends to
an entire function, that entire function is constant. Only the curvature is
assumed to extend. The initial point can be a zero of a denominator. -/
theorem constant_of_entire_extension {m : ℕ} {c : ℂ} {k g : ℂ → ℂ} {X : Fin m → Triple}
    {U : Set ℂ} {z : ℂ} (s : TraceSystem c k X U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hz : z ∈ U) (hg : Differentiable ℂ g) (he : k =ᶠ[𝓝 z] g) (v w : ℂ) : g v = g w := by
  have hr : ∀ᶠ q in 𝓝[≠] z, Regular X q := by
    refine eventually_all.mpr fun i => ?_
    have ha := (s.lin i).analytic_y ho
    rcases (ha z hz).eventually_eq_zero_or_eventually_ne_zero with h0 | hn
    · obtain ⟨t, ht, hne⟩ := s.nonzero i
      exact (hne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz h0 ht)).elim
    · exact hn
  have hi : ∀ᶠ q in 𝓝 z, k =ᶠ[𝓝 q] g := eventually_eventually_nhds.mpr he
  obtain ⟨q, hq, hq', heq⟩ :=
    (hr.and (((ho.eventually_mem hz).and hi).filter_mono nhdsWithin_le_nhds)).exists
  choose Y hY hXY using fun i => Triple.extend linearContinuation isOpen_univ convex_univ
    (mem_univ q) hg.differentiableOn heq (s.lin i) (ho.mem_nhds hq')
  have hy : ∀ᶠ t in 𝓝 q, ∀ i, (X i).y t = (Y i).y t ∧ (X i).n t = (Y i).n t :=
    eventually_all.mpr fun i => (hXY i).1.and (hXY i).2.2
  have hrY : Regular Y q := fun i => (hy.self_of_nhds i).1 ▸ hq i
  refine entire_trace_constant (c := c) (X := Y)
    ⟨hg.differentiableOn, hY, fun i => ⟨q, mem_univ q, hrY i⟩, ?_⟩ v w
  refine continue_quotients (a := fun t => 3 * g t)
    (fun t _ => analyticAt_const.mul (hg.analyticAt t))
    (fun i => (hY i).analytic_n isOpen_univ) (fun i => (hY i).analytic_y isOpen_univ)
    isPreconnected_univ (mem_univ q) ?_ ?_
  · exact eventually_all.mpr fun i => ((hY i).dy q (mem_univ q)).continuousAt.eventually_ne (hrY i)
  · filter_upwards [ho.eventually_mem hq', s.eventually_regular hq' hq, heq, hy] with t ht ht' he' hy'
    simpa only [he', fun i => (hy' i).1, fun i => (hy' i).2] using s.trace t ht ht'

/-- Proposition 4.1. The full linear system on a disc with both quotient identities gives radial decay of r times the curvature. -/
theorem radial_decay_of_full_system {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (s : FullSystem c L k X (ball (p + e * R) R)) (hr : 0 < R)
    (he : ‖e‖ = 1) : RadialDecay k p e :=
  s.radial_decay fundamentalBasis hr he

/-- Section 5. For a full disc solution with radial decay the curvature k extends holomorphically across the endpoint. -/
theorem extension_from_decay (m : ℕ) : RemovalFromDecay m :=
  removal_from_decay briotBouquetExistence m

section Manifold
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c L : ℝ}

/-- Lemma 2.1 for positive-dimensional immersed hypersurfaces in Riemannian space forms, with chart variations. -/
theorem biharmonic_map_iff_eigen [MeasurableSpace E] [BorelSpace E]
    (H : ImmersedHypersurface (E := E) gN φ) (hn : finrank ℝ E ≠ 0)
    (hN : gN.ConstantCurvature c) (hR : gN.Riemannian) :
    IsBiharmonicMap (E := E) gN φ ↔ MeanEquation (E := E) gN φ (finrank ℝ E * c) :=
  (isBiharmonicMap_iff hR H).trans (H.biharmonic_iff hn hN)

/-- The nonpositive eigenvalue case in the introduction, without a connectedness requirement. -/
theorem minimal_of_nonpositive (H : ImmersedHypersurface (E := E) gN φ)
    (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c)
    (hR : gN.Riemannian) (heq : MeanEquation (E := E) gN φ L) (hL : L ≤ 0) :
    IsMinimal (E := E) gN φ :=
  H.minimal_of_nonpos no_matrix_path hn hN hR heq hL

/-- Biharmonic hypersurfaces of dimension at least two in Riemannian space forms of nonpositive curvature
are minimal. This includes the Euclidean and hyperbolic cases. -/
theorem minimal_of_nonpositive_curvature [MeasurableSpace E] [BorelSpace E]
    (H : ImmersedHypersurface (E := E) gN φ) (hn : 2 ≤ finrank ℝ E)
    (hN : gN.ConstantCurvature c) (hR : gN.Riemannian)
    (hb : IsBiharmonicMap (E := E) gN φ) (hc : c ≤ 0) : IsMinimal (E := E) gN φ :=
  H.minimal_of_biharmonic no_matrix_path hn hN hR ((isBiharmonicMap_iff hR H).1 hb) hc

/-- The Euclidean null 2-type consequence in the abstract. -/
theorem null_two_type_constant [PreconnectedSpace M] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ψ : M → V}
    (hn : 2 ≤ finrank ℝ E) (hdim : finrank ℝ V = finrank ℝ E + 1)
    {hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ ψ}
    {hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) ψ p)}
    (h : IsNullTwoType ψ hψ hinj L) :
    ConstantMeanCurvature (E := E) (flatMetric V) ψ ∧ 0 < L ∧
      ForNormals (E := E) (flatMetric V) ψ fun _ g f ξ u =>
        tr ((shape g f ξ u).comp (shape g f ξ u)) = L :=
  h.constant_mean_curvature no_matrix_path hn hdim

end Manifold
end Biharmonic
