-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Estimate.Growth
public import Biharmonic.Estimate.Limits
public import Biharmonic.Estimate.Rescale

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
open Estimate
variable {m : ℕ}

/-- Compactness step of Lemma 3.1: normalised systems on discs of unbounded radius, with
curvature parameter tending to zero, have a nontrivial limit on the plane with constant k. -/
theorem exists_constant_limit {c : ℕ → ℂ} {k : ℕ → ℂ → ℂ} {Y : ℕ → Fin m → Triple} {R : ℕ → ℝ}
    (hR : ∀ n : ℕ, (n : ℝ) ≤ R n) (hS : ∀ n, TraceSystem (c n) (k n) (Y n) (ball 0 (R n)))
    (hc : ∀ n : ℕ, ‖c n‖ ≤ 1 / (n + 1 : ℝ)) (hk : ∀ n, ∀ s ∈ ball (0 : ℂ) (R n), ‖k n s‖ ≤ 2)
    (hk0 : ∀ n, ‖k n 0‖ = 1) (hY : ∀ n i, ‖vec (Y n i) 0‖ = 1) :
    ∃ (κ : ℂ) (X : Fin m → Triple), ‖κ‖ = 1 ∧ TraceSystem 0 (fun _ => κ) X univ := by
  have h𝓕 : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
    Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hsub : ∀ n : ℕ, ball (0 : ℂ) n ⊆ ball 0 (R n) := fun n => ball_subset_ball (hR n)
  have hc1 : ∀ n, ‖c n‖ ≤ 1 := fun n => (hc n).trans <| by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hclim : Tendsto c (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 0) :=
    (squeeze_zero_norm hc tendsto_one_div_add_atTop_nhds_zero_nat).mono_left h𝓕
  have hv : ∀ (n : ℕ) i, ∀ s ∈ ball (0 : ℂ) n, ‖vec (Y n i) s‖ ≤ Real.exp (3 * ‖s‖) := by
    intro n i s hs
    simpa [hY n i] using growth ((hS n).lin i) (hk n) (hc1 n) (hsub n hs)
  have hexp : Monotone fun r : ℝ => Real.exp (3 * r) := fun a b hab =>
    Real.exp_le_exp.mpr (by linarith)
  have hkd : ∀ n : ℕ, DifferentiableOn ℂ (k n) (ball 0 n) := fun n => (hS n).holo.mono (hsub n)
  -- limits of the coefficient and of the triples
  obtain ⟨K, hK⟩ := montel h𝓕 (fun _ => 2) monotone_const hkd fun n s hs => hk n s (hsub n hs)
  have hy : ∀ i, ∃ f, TendstoLocallyUniformly (fun n => (Y n i).y) f (hyperfilter ℕ) := fun i =>
    montel h𝓕 _ hexp (fun n s hs => (((hS n).lin i).dy s
      (hsub n hs)).differentiableAt.differentiableWithinAt)
      fun n s hs => (norm_y_le _ _).trans (hv n i s hs)
  have ht : ∀ i, ∃ f, TendstoLocallyUniformly (fun n => (Y n i).t) f (hyperfilter ℕ) := fun i =>
    montel h𝓕 _ hexp (fun n s hs => (((hS n).lin i).dt s
      (hsub n hs)).differentiableAt.differentiableWithinAt)
      fun n s hs => (norm_t_le _ _).trans (hv n i s hs)
  have hn : ∀ i, ∃ f, TendstoLocallyUniformly (fun n => (Y n i).n) f (hyperfilter ℕ) := fun i =>
    montel h𝓕 _ hexp (fun n s hs => (((hS n).lin i).dn s
      (hsub n hs)).differentiableAt.differentiableWithinAt)
      fun n s hs => (norm_n_le _ _).trans (hv n i s hs)
  choose y hy using hy
  choose t ht using ht
  choose n hn using hn
  -- Liouville's theorem
  have hK2 : ∀ s, ‖K s‖ ≤ 2 := fun s => by
    refine le_of_tendsto (tendsto_apply hK s).norm ?_
    filter_upwards [eventually_ball h𝓕 (‖s‖ + 1)] with j hj
    exact hk j s (hsub j (hj (by simp)))
  have hKconst : ∀ s, K s = K 0 := fun s =>
    (differentiable_limit h𝓕 hK hkd).apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨2, by rintro _ ⟨u, rfl⟩; exact hK2 u⟩) s 0
  have hK1 : ‖K 0‖ = 1 := tendsto_nhds_unique (tendsto_apply hK 0).norm
    (tendsto_const_nhds.congr fun j => (hk0 j).symm)
  have hKs : ∀ s, Tendsto (fun j => k j s) (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 (K 0)) :=
    fun s => hKconst s ▸ tendsto_apply hK s
  -- the linear equations
  have hlin : ∀ i, (Triple.mk (y i) (t i) (n i)).Linear 0 (fun _ => K 0) univ := by
    intro i
    refine ⟨fun s _ => ?_, fun s _ => ?_, fun s _ => ?_⟩
    · exact hasDerivAt_limit h𝓕 (hy i) (fun j u hu => ((hS j).lin i).dy u (hsub j hu)) s
        (tendsto_apply (ht i) s)
    · exact hasDerivAt_limit h𝓕 (ht i) (fun j u hu => ((hS j).lin i).dt u (hsub j hu)) s
        (((hKs s).mul (tendsto_apply (hn i) s)).sub (hclim.mul (tendsto_apply (hy i) s)))
    · exact hasDerivAt_limit h𝓕 (hn i) (fun j u hu => ((hS j).lin i).dn u (hsub j hu)) s
        ((hKs s).neg.mul (tendsto_apply (ht i) s))
  refine ⟨K 0, fun i => ⟨y i, t i, n i⟩, hK1, differentiableOn_const _, hlin, fun i => ?_,
    fun s _ hr => ?_⟩
  · -- the limits are nontrivial
    by_contra! h0
    have hy0 : ∀ s, y i s = 0 := fun s => h0 s (mem_univ s)
    have ht0 : ∀ s, t i s = 0 := fun s =>
      ((hlin i).dy s (mem_univ s)).unique
        ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (.of_forall hy0))
    have hn0 : n i 0 = 0 := by
      have := ((hlin i).dt 0 (mem_univ 0)).unique
        ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall ht0))
      have hne : K 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hK1]; exact one_ne_zero)
      simpa [hne] using this
    have hlimit : Tendsto (fun j => ‖vec (Y j i) 0‖) (hyperfilter ℕ : Ultrafilter ℕ)
        (𝓝 ‖(y i 0, t i 0, n i 0)‖) :=
      ((tendsto_apply (hy i) 0).prodMk_nhds
        ((tendsto_apply (ht i) 0).prodMk_nhds (tendsto_apply (hn i) 0))).norm
    have := tendsto_nhds_unique hlimit (tendsto_const_nhds.congr fun j => (hY j i).symm)
    simp [hy0, ht0, hn0] at this
  · -- the trace equation where the limiting denominators do not vanish
    have hreg : ∀ᶠ j in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), Regular (Y j) s :=
      eventually_all.mpr fun i => (tendsto_apply (hy i) s).eventually_ne (hr i)
    have hleft := (hKs s).const_mul 3
    have hright := tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_apply (hn i) s).div (tendsto_apply (hy i) s) (hr i)
    refine tendsto_nhds_unique hleft (hright.congr' ?_)
    filter_upwards [hreg, eventually_ball h𝓕 (‖s‖ + 1)] with j hj hb
    exact ((hS j).trace s (hsub j (hb (by simp))) hj).symm

/-- Lemma 3.1, reduced to the exponential computation for constant k at the end of its proof.
The exponential obstruction is used at the given index count m. -/
theorem curvatureEstimate_of_exp
    (H : ∀ (κ : ℂ) (X : Fin m → Triple), ‖κ‖ = 1 → TraceSystem 0 (fun _ => κ) X univ → False) :
    CurvatureEstimate m := by
  by_contra hcon
  have hseq : ∀ j : ℕ, ∃ (c' : ℂ) (k' : ℂ → ℂ) (Y : Fin m → Triple) (R : ℝ), (j : ℝ) ≤ R ∧
      TraceSystem c' k' Y (ball 0 R) ∧ ‖c'‖ ≤ 1 / (j + 1 : ℝ) ∧
      (∀ s ∈ ball (0 : ℂ) R, ‖k' s‖ ≤ 2) ∧ ‖k' 0‖ = 1 ∧ ∀ i, ‖vec (Y i) 0‖ = 1 := by
    intro j
    by_contra hj
    refine hcon ⟨4 * (j + 1), by positivity, fun c k X z r hr h => ?_⟩
    by_contra! hk
    exact hj (exists_normalised j hr h hk)
  choose c k Y R hR hS hc hk hk0 hY using hseq
  obtain ⟨κ, X, hκ, hX⟩ := exists_constant_limit hR hS hc hk hk0 hY
  exact H κ X hκ hX

end Biharmonic
