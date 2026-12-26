-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.GermFrame
public import Biharmonic.Orbit.Check
public import Biharmonic.Scaling
public import Biharmonic.OrbitDim
@[expose] public section
noncomputable section
open Set Filter Metric Matrix MvPolynomial
open scoped Topology

namespace Biharmonic
open Mero Orbit

variable {m : ℕ} {c L : ℂ} {z : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {U : Set ℂ}

theorem Triple.Linear.analytic_y {x : Triple} (s : x.Linear c k U) (ho : IsOpen U) :
    AnalyticOnNhd ℂ x.y U :=
  DifferentiableOn.analyticOnNhd (fun t ht => (s.dy t ht).differentiableAt.differentiableWithinAt) ho

theorem Triple.Linear.analytic_t {x : Triple} (s : x.Linear c k U) (ho : IsOpen U) :
    AnalyticOnNhd ℂ x.t U :=
  DifferentiableOn.analyticOnNhd (fun t ht => (s.dt t ht).differentiableAt.differentiableWithinAt) ho

theorem Triple.Linear.analytic_n {x : Triple} (s : x.Linear c k U) (ho : IsOpen U) :
    AnalyticOnNhd ℂ x.n U :=
  DifferentiableOn.analyticOnNhd (fun t ht => (s.dn t ht).differentiableAt.differentiableWithinAt) ho

theorem Triple.Linear.mero_aux {x : Triple} (s : x.Linear c k U) (ho : IsOpen U) :
    MeromorphicOn x.aux U :=
  fun t ht => (s.analytic_t ho t ht).meromorphicAt.neg.div (s.analytic_y ho t ht).meromorphicAt

theorem Triple.Linear.mero_lam {x : Triple} (s : x.Linear c k U) (ho : IsOpen U) :
    MeromorphicOn x.lam U :=
  fun t ht => (s.analytic_n ho t ht).meromorphicAt.neg.div (s.analytic_y ho t ht).meromorphicAt

theorem TraceSystem.eventually_regular (s : TraceSystem c k X U) (hz : z ∈ U)
    (hr : Regular X z) : ∀ᶠ w in 𝓝 z, Regular X w :=
  eventually_all.mpr fun i => ((s.lin i).dy z hz).continuousAt.eventually_ne (hr i)

theorem FullSystem.local_solution (s : FullSystem c L k X U) (ho : IsOpen U) (hz : z ∈ U)
    (hr : Regular X z) : ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      Solves m c L k (fun i => (X i).lam) (fun i => (X i).aux) V := by
  obtain ⟨V, hV, hVo, hzv⟩ := _root_.mem_nhds_iff.mp
    ((ho.eventually_mem hz).and (s.eventually_regular hz hr))
  have hsub : V ⊆ U := fun _ hw => (hV hw).1
  have h : FullSystem c L k X V :=
    ⟨⟨s.holo.mono hsub, fun i => ⟨fun _ hw => (s.lin i).dy _ (hsub hw),
      fun _ hw => (s.lin i).dt _ (hsub hw), fun _ hw => (s.lin i).dn _ (hsub hw)⟩,
      fun i => ⟨z, hzv, hr i⟩, fun _ hw => s.trace _ (hsub hw)⟩,
      fun _ hw => s.second _ (hsub hw)⟩
  exact ⟨V, hVo, hzv, h.solves hVo (fun _ hw => (hV hw).2)⟩

theorem FullSystem.defect_zero (s : FullSystem c L k X U) (ho : IsOpen U) (hz : z ∈ U)
    (hr : Regular X z) :
    P (algebraMap ℂ (Local z) c) (algebraMap ℂ (Local z) L)
      (fun i => germ _ ((s.lin i).mero_aux ho z hz))
      (fun i => germ _ ((s.lin i).mero_lam ho z hz)) = 0 := by
  let x : Fin m ⊕ Fin m → ℂ → ℂ :=
    Sum.elim (fun i => (X i).aux) (fun i => (X i).lam)
  have hx (i) : MeromorphicAt (x i) z := by
    rcases i with i | i
    · exact (s.lin i).mero_aux ho z hz
    · exact (s.lin i).mero_lam ho z hz
  have he : Sum.elim (fun i => germ _ ((s.lin i).mero_aux ho z hz))
      (fun i => germ _ ((s.lin i).mero_lam ho z hz)) = (fun i => germ (x i) (hx i)) := by
    funext i; cases i <;> rfl
  rw [← aeval_PPoly, he, eval_germs]
  change _ = germ (fun _ => 0) analyticAt_const.meromorphicAt
  apply Mero.eq_iff.mpr
  obtain ⟨V, hVo, hzv, hv⟩ := s.local_solution ho hz hr
  filter_upwards [(hVo.eventually_mem hzv).filter_mono nhdsWithin_le_nhds] with w hw
  have ex : (fun i => x i w) = Sum.elim (fun i => (X i).aux w) (fun i => (X i).lam w) := by
    funext i; cases i <;> rfl
  rw [ex, aeval_PPoly]
  exact P_eq_zero_of_solves hVo hv hw

theorem FullSystem.k_mem (s : FullSystem c L k X U) (ho : IsOpen U) (hz : z ∈ U)
    (hr : Regular X z) :
    germ k (s.holo.analyticOnNhd ho z hz).meromorphicAt ∈
      ratioField (fun i => germ _ ((s.lin i).mero_aux ho z hz))
        (fun i => germ _ ((s.lin i).mero_lam ho z hz)) := by
  let E := ratioField (fun i => germ _ ((s.lin i).mero_aux ho z hz))
    (fun i => germ _ ((s.lin i).mero_lam ho z hz))
  have hm (i) := (s.lin i).mero_lam ho z hz
  have hl (i) : germ _ (hm i) ∈ E :=
    IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i, rfl⟩)
  have hk := (s.holo.analyticOnNhd ho z hz).meromorphicAt
  have he : germ _ hk =
      algebraMap ℂ (Local z) (-(3 : ℂ)⁻¹) * (∑ i, germ _ (hm i)) := by
    rw [Mero.sum]
    have hs := MeromorphicAt.fun_sum (s := Finset.univ) (G := fun i => (X i).lam)
      (fun i _ => hm i)
    change _ = germ _ ((analyticAt_const (v := -(3 : ℂ)⁻¹)).meromorphicAt.mul hs)
    apply Mero.eq_iff.mpr
    obtain ⟨V, hVo, hzv, hv⟩ := s.local_solution ho hz hr
    filter_upwards [(hVo.eventually_mem hzv).filter_mono nhdsWithin_le_nhds] with w hw
    simp only [Pi.mul_apply, hv.trace w hw]
    ring
  rw [he]
  exact E.mul_mem (E.algebraMap_mem _) (E.sum_mem (fun i _ => hl i))

/-- Orbit data of the solution in the field of meromorphic germs at a regular
base point where k is nonzero. -/
theorem FullSystem.germ_orbit (s : FullSystem c L k X U)
    (basis : Inputs.FundamentalBasis) (ho : IsOpen U) (hc : Convex ℝ U)
    (hz : z ∈ U) (hr : Regular X z) (hn : k z ≠ 0) :
    ∃ (v : Fin m → Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) (Local z)),
      (∀ i, v i 0 ≠ 0) ∧ (∃ i, v i 1 ≠ 0 ∨ v i 2 ≠ 0) ∧
      InGroup (algebraMap ℂ (Local z) c) M ∧
      (∀ i, (M *ᵥ (fun j => algebraMap ℂ (Local z) (v i j))) 0 ≠ 0) ∧
      (fun i => ratioA (M *ᵥ (fun j => algebraMap ℂ (Local z) (v i j)))) =
        (fun i => germ _ ((s.lin i).mero_aux ho z hz)) ∧
      (fun i => ratioL (M *ᵥ (fun j => algebraMap ℂ (Local z) (v i j)))) =
        (fun i => germ _ ((s.lin i).mero_lam ho z hz)) := by
  obtain ⟨G, _, hG, hg, hact⟩ := exists_frame basis ho hc hz c s.holo
  have hm (i j) := ((hg i j).analyticOnNhd ho z hz).meromorphicAt
  let M := germMatrix G hm
  let v := fun i => (X i).atPoint z
  let W := fun i => M *ᵥ (fun j => algebraMap ℂ (Local z) (v i j))
  have hy (i) := ((s.lin i).analytic_y ho z hz).meromorphicAt
  have ht (i) := ((s.lin i).analytic_t ho z hz).meromorphicAt
  have hv (i) := ((s.lin i).analytic_n ho z hz).meromorphicAt
  have hvec (i j) : ∀ᶠ t in 𝓝 z, (G t *ᵥ v i) j = (X i).atPoint t j :=
    (ho.eventually_mem hz).mono fun t h => congrFun (hact _ (s.lin i) t h) j
  have hy0 (i) : W i 0 = germ _ (hy i) :=
    germMatrix_action hm (v i) (i := 0) (hy i) (hvec i 0)
  have ht1 (i) : W i 1 = germ _ (ht i) :=
    germMatrix_action hm (v i) (i := 1) (ht i) (hvec i 1)
  have hn2 (i) : W i 2 = germ _ (hv i) :=
    germMatrix_action hm (v i) (i := 2) (hv i) (hvec i 2)
  have hcy (i) := ((s.lin i).dy z hz).continuousAt
  have hne (i) := ((hcy i).eventually_ne (hr i)).filter_mono
    (nhdsWithin_le_nhds (s := ({z}ᶜ : Set ℂ)))
  refine ⟨v, M, hr, ?_, germMatrix_group hm ((ho.eventually_mem hz).mono hG), ?_, ?_, ?_⟩
  · by_contra! h0
    have hzero (i) : (X i).n z = 0 := (h0 i).2
    have he := s.trace z hz hr
    simp [hzero, hn] at he
  · intro i
    change W i 0 ≠ 0
    rw [hy0]
    exact germ_ne_zero (hy i) (hcy i) (hr i)
  · funext i
    change -(W i 1) / W i 0 = _
    rw [ht1, hy0]
    exact (Mero.div_eq (ht i).neg (hy i) (hne i)).symm
  · funext i
    change -(W i 2) / W i 0 = _
    rw [hn2, hy0]
    exact (Mero.div_eq (hv i).neg (hy i) (hne i)).symm

/-- Dimension bound in Section 4.1 at a regular point where k does not vanish. -/
theorem FullSystem.degree_le_two (s : FullSystem c L k X U)
    (basis : Inputs.FundamentalBasis) (ho : IsOpen U) (hc : Convex ℝ U)
    (hz : z ∈ U) (hr : Regular X z) (hn : k z ≠ 0) :
    Algebra.trdeg ℂ (ratioField (fun i => germ _ ((s.lin i).mero_aux ho z hz))
        (fun i => germ _ ((s.lin i).mero_lam ho z hz))) ≤ 2 := by
  obtain ⟨v, M, hv, hv', hM, hden, he, he'⟩ := s.germ_orbit basis ho hc hz hr hn
  rw [← he, ← he']
  apply orbit_trdeg c L v hv hv' M hM hden
  rw [he, he']
  exact s.defect_zero ho hz hr

/-- All the algebraic steps of Proposition 4.1 for a local limit with nonzero curvature. -/
theorem FullSystem.exclude_limit (s : FullSystem c L k X U)
    (basis : Inputs.FundamentalBasis)
    (ho : IsOpen U) (hc : Convex ℝ U)
    (hz : z ∈ U) (hr : Regular X z) (hn : k z ≠ 0)
    {V : Set ℂ} {w : ℂ} {K : ℂ → ℂ} {A B : Fin m → ℂ → ℂ}
    (hV : IsOpen V) (hw : w ∈ V) (hK : K w ≠ 0) (lim : Solves m 0 0 K B A V)
    (hs : ∀ᶠ t in 𝓝 w, SampleLimit U k (fun i => (X i).aux) (fun i => (X i).lam)
      (K t) (fun i => A i t) (fun i => B i t)) : False :=
  no_scaled_limit hc.isPreconnected hz (s.holo.analyticOnNhd ho) hn
    (fun i => (s.lin i).mero_aux ho) (fun i => (s.lin i).mero_lam ho)
    (s.k_mem ho hz hr) (s.degree_le_two basis ho hc hz hr hn) lim hV hw hK hs

end Biharmonic
