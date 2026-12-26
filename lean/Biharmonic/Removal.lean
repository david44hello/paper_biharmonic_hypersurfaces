-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Removal.Inputs
public import Biharmonic.Removal.Euler
public import Biharmonic.Removal.BriotBouquet

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace Biharmonic

/-- Identity Theorem bridge: if `k` is holomorphic on `U = Metric.ball (p + e * R) R` (`‖e‖ = 1`,
`0 < R`) and `e * k (p + e * r)` agrees for `r ∈ (0, r₀]` with a function `g` analytic at `0`,
then `ExtendsAt k U p`. -/
lemma extendsAt_of_radial_analytic_eq
    {k : ℂ → ℂ} {p e : ℂ} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (hk : DifferentiableOn ℂ k (Metric.ball (p + e * (R : ℂ)) R))
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (heq : ∀ r ∈ Ioc (0 : ℝ) r₀, e * k (p + e * (r : ℂ)) = g (r : ℂ)) :
    ExtendsAt k (Metric.ball (p + e * (R : ℂ)) R) p := by
  have he_ne : e ≠ 0 := fun h0 => by simp [h0] at he
  let φ : ℂ → ℂ := fun z => e⁻¹ * (z - p)
  let f : ℂ → ℂ := fun z => e⁻¹ * g (φ z)
  have hφ_ana : ∀ z : ℂ, AnalyticAt ℂ φ z := fun z =>
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hφ_p : φ p = 0 := by simp [φ]
  have hf_ana : AnalyticAt ℂ f p := by
    have hg_p : AnalyticAt ℂ g (φ p) := by rwa [hφ_p]
    exact analyticAt_const.mul (hg_p.comp (hφ_ana p))
  obtain ⟨δ, hδ, hf_ball⟩ := hf_ana.exists_ball_analyticOnNhd
  let U : Set ℂ := Metric.ball (p + e * (R : ℂ)) R
  let V : Set ℂ := U ∩ Metric.ball p δ
  have hV_pre : IsPreconnected V :=
    ((convex_ball (p + e * (R : ℂ)) R).inter (convex_ball p δ)).isPreconnected
  have hk_V : AnalyticOnNhd ℂ k V :=
    (hk.analyticOnNhd Metric.isOpen_ball).mono Set.inter_subset_left
  have hf_V : AnalyticOnNhd ℂ f V :=
    hf_ball.mono Set.inter_subset_right
  let r₂ : ℝ := min (r₀ / 2) (min (δ / 2) R)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hr₀) (lt_min (half_pos hδ) hR)
  have hr₂_lt_r₀ : r₂ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr₂_lt_δ : r₂ < δ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hr₂_le_R : r₂ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  let z₀ : ℂ := p + e * (r₂ : ℂ)
  have hz₀_U : z₀ ∈ U := radial_mem_disc he ⟨hr₂_pos, by linarith⟩
  have hz₀_B : z₀ ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₀ - p = e * (r₂ : ℂ) := by dsimp [z₀]; ring
    rw [hsub, norm_mul, he, one_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
    exact hr₂_lt_δ
  have hz₀_V : z₀ ∈ V := ⟨hz₀_U, hz₀_B⟩
  have hf_rad : ∀ r ∈ Ioc (0 : ℝ) r₀, f (p + e * (r : ℂ)) = k (p + e * (r : ℂ)) := by
    intro r hr
    have hφ_r : φ (p + e * (r : ℂ)) = (r : ℂ) := by
      dsimp [φ]
      have hsub : p + e * (r : ℂ) - p = e * (r : ℂ) := by ring
      rw [hsub]
      field_simp [he_ne]
    dsimp [f]
    rw [hφ_r, ← heq r hr]
    field_simp [he_ne]
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = k z := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [mem_nhdsWithin_iff] at hS
    obtain ⟨ε, hε, hε_sub⟩ := hS
    let η : ℝ := min (ε / 2) (r₂ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hr₂_pos)
    have hη_le_ε2 : η ≤ ε / 2 := min_le_left _ _
    have hη_le_r₂2 : η ≤ r₂ / 2 := min_le_right _ _
    let s : ℝ := r₂ - η
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_lt_r₂ : s < r₂ := by dsimp [s]; linarith
    have hs_mem : s ∈ Ioc (0 : ℝ) r₀ := ⟨hs_pos, (hs_lt_r₂.trans hr₂_lt_r₀).le⟩
    let z' : ℂ := p + e * (s : ℂ)
    refine ⟨z', hε_sub ⟨?_, ?_⟩, hf_rad s hs_mem⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z₀ = e * ((s - r₂ : ℝ) : ℂ) := by
        dsimp [z', z₀]; push_cast; ring
      rw [hsub, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |s - r₂| = η := by
        have hsr : s - r₂ = -η := by dsimp [s]; ring
        rw [hsr, abs_neg, abs_of_pos hη_pos]
      rw [habs]
      linarith
    · rw [Set.mem_compl_singleton_iff]
      intro hEq
      have hmul : e * (s : ℂ) = e * (r₂ : ℂ) := add_left_cancel hEq
      have hcast : (s : ℂ) = (r₂ : ℂ) := mul_left_cancel₀ he_ne hmul
      have hs_eq : s = r₂ := Complex.ofReal_injective hcast
      linarith
  have hEqOn : EqOn f k V :=
    hf_V.eqOn_of_preconnected_of_frequently_eq hk_V hV_pre hz₀_V hfreq
  have hV_mem : V ∈ 𝓝[U] p :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ))
  refine ⟨f, hf_ana, ?_⟩
  filter_upwards [hV_mem] with z hz
  exact hEqOn hz

/-- Algebraic verification that a regular radial state satisfies `(r_c) • U' = bbField c' L' y₀ (r_c, U)`
whenever the rescaled Euler identity (5.6) holds. -/
lemma bbField_radial_trajectory
    {m : ℕ} (c' L' r_c κ κ' κ'' : ℂ) (hr_c : r_c ≠ 0)
    (y₀ y τ ν : Fin m → ℂ) (hy : ∀ i : Fin m, y i ≠ 0)
    (heuler :
      let w : Fin m → ℂ := fun i => r_c * τ i / y i
      let S : ℂ := ∑ i, w i
      let S₂ : ℂ := ∑ i, w i ^ 2
      2 * r_c ^ 2 * κ'' + (S + 6) * r_c * κ' +
        (3 + 2 * S - S₂ + r_c ^ 2 * κ ^ 2 -
          (((m : ℂ) + 3) * c' - L') / 2 * r_c ^ 2) * κ =
      ∑ i, (w i - 1) ^ 2 * (ν i / y i)) :
    let F : Fin m → ℂ := fun i => (τ i - (y i - y₀ i) / r_c) / r_c
    let U : BBState m := (τ, ν, F, κ, r_c * κ')
    let U' : BBState m :=
      (fun i => κ * ν i - c' * y i,
       fun i => -κ * τ i,
       fun i => (-2 * F i + κ * ν i - c' * y i) / r_c,
       κ',
       κ' + r_c * κ'')
    r_c • U' = bbField c' L' y₀ (r_c, U) := by
  intro F U U'
  have hY_eq : ∀ i : Fin m, bbY y₀ i (r_c, U) = y i := by
    intro i
    dsimp [bbY, U, F]
    field_simp [hr_c]
    ring
  have hTF_eq : ∀ i : Fin m, y₀ i = 0 → τ i - r_c * F i = y i / r_c := by
    intro i hy0
    dsimp [F]
    rw [hy0, sub_zero]
    field_simp [hr_c]
    ring
  let w : Fin m → ℂ := fun i => r_c * τ i / y i
  have hW_eq : ∀ i : Fin m, bbW y₀ i (r_c, U) = w i := by
    intro i
    unfold bbW
    split_ifs with hy0
    · have hden : bbProjTi m i (r_c, U).2 - r_c * bbProjFi m i (r_c, U).2 = y i / r_c :=
        hTF_eq i hy0
      rw [hden]
      dsimp [U, F, w]
      rw [hy0, sub_zero]
      have hyi := hy i
      field_simp [hr_c, hyi]
      ring
    · rw [hY_eq i]
      rfl
  have hRhs_eq : ∀ i : Fin m, bbRhs y₀ i (r_c, U) = (w i - 1) ^ 2 * (ν i / y i) := by
    intro i
    unfold bbRhs
    split_ifs with hy0
    · have hden : bbProjTi m i (r_c, U).2 - r_c * bbProjFi m i (r_c, U).2 = y i / r_c :=
        hTF_eq i hy0
      rw [hden]
      dsimp [U, F, w]
      rw [hy0, sub_zero]
      have hyi := hy i
      field_simp [hr_c, hyi]
    · rw [hW_eq i, hY_eq i]
      rfl
  have heul' : 2 * r_c ^ 2 * κ'' + ((∑ i, w i) + 6) * r_c * κ' +
      (3 + 2 * (∑ i, w i) - (∑ i, w i ^ 2) + r_c ^ 2 * κ ^ 2 -
        (((m : ℂ) + 3) * c' - L') / 2 * r_c ^ 2) * κ =
      ∑ i, (w i - 1) ^ 2 * (ν i / y i) := heuler
  unfold bbField
  dsimp only
  simp_rw [hW_eq, hRhs_eq, hY_eq]
  ext : 1
  · ext i; dsimp [U, U']
  · ext : 1
    · ext i; dsimp [U, U']; ring
    · ext : 1
      · ext i; dsimp only [U, U']; exact mul_div_cancel₀ _ hr_c
      · ext : 1
        · dsimp [U, U']
        · dsimp [U, U']
          linear_combination (1 / 2 : ℂ) * heul'

/-- Extraction of a radial solution `U(r) = U_* + O(r)` on `(0, δ]` from an analytic Briot–Bouquet solution
at `0 ∈ ℂ`. -/
lemma analytic_bb_radial_solution
    (hBB : BriotBouquetExistence)
    {m : ℕ} (c' L' : ℂ) (y₀ τ₀ ν₀ : Fin m → ℂ)
    (hτ_ne : ∀ i : Fin m, y₀ i = 0 → τ₀ i ≠ 0) :
    ∃ (U_hol : ℂ → BBState m) (δ : ℝ) (M : ℝ),
      0 < δ ∧ 0 ≤ M ∧
      AnalyticAt ℂ U_hol 0 ∧
      U_hol 0 = bbBase c' y₀ τ₀ ν₀ ∧
      (∀ r ∈ Ioc (0 : ℝ) δ,
        HasDerivAt (fun t : ℝ => U_hol (t : ℂ)) (deriv U_hol (r : ℂ)) r ∧
        (r : ℂ) • deriv U_hol (r : ℂ) = bbField c' L' y₀ ((r : ℂ), U_hol (r : ℂ)) ∧
        ‖U_hol (r : ℂ) - bbBase c' y₀ τ₀ ν₀‖ ≤ M * r) := by
  obtain ⟨U_hol, hU_ana, hU_zero, hU_ode⟩ :=
    hBB (BBState m) (bbField c' L' y₀) (bbBase c' y₀ τ₀ ν₀)
      (analyticAt_bbField c' L' y₀ τ₀ ν₀ hτ_ne)
      (bbField_at_base c' L' y₀ τ₀ ν₀)
      (bbLinear_no_pos_nat_eigenvalue c' L' y₀ τ₀ ν₀)
  obtain ⟨δ₁, hδ₁, hU_ball⟩ := hU_ana.exists_ball_analyticOnNhd
  obtain ⟨δ₂, hδ₂, hode_ball⟩ := Metric.eventually_nhds_iff.mp hU_ode
  have hd_cont : ContinuousAt (deriv U_hol) 0 :=
    (hU_ball.deriv 0 (Metric.mem_ball_self hδ₁)).continuousAt
  have hbound_ev : ∀ᶠ z : ℂ in 𝓝 0, ‖deriv U_hol z‖ ≤ ‖deriv U_hol 0‖ + 1 := by
    have hlt : ∀ᶠ z : ℂ in 𝓝 0, ‖deriv U_hol z - deriv U_hol 0‖ < 1 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hd_cont.tendsto 1 one_pos
    filter_upwards [hlt] with z hz
    have htri : ‖deriv U_hol z‖ - ‖deriv U_hol 0‖ ≤ ‖deriv U_hol z - deriv U_hol 0‖ :=
      norm_sub_norm_le _ _
    linarith
  obtain ⟨δ₃, hδ₃, hδ₃_bdd⟩ := Metric.eventually_nhds_iff.mp hbound_ev
  let ρ : ℝ := min δ₁ (min δ₂ δ₃)
  have hρ : 0 < ρ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  let M : ℝ := ‖deriv U_hol 0‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨U_hol, δ, M, hδ, hM, hU_ana, hU_zero, ?_⟩
  intro r hr
  have hr_lt_ρ : r < ρ := hr.2.trans_lt (half_lt_self hρ)
  have hzr_dist : dist (r : ℂ) 0 < ρ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr_lt_ρ
  have hzr_ball1 : (r : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ :=
    Metric.mem_ball.mpr (hzr_dist.trans_le (min_le_left _ _))
  have hd_at : HasDerivAt U_hol (deriv U_hol (r : ℂ)) (r : ℂ) :=
    (hU_ball (r : ℂ) hzr_ball1).differentiableAt.hasDerivAt
  have hd_real : HasDerivAt (fun t : ℝ => U_hol (t : ℂ)) (deriv U_hol (r : ℂ)) r := by
    have hcomp := hd_at.scomp r (hasDerivAt_id r).ofReal_comp
    have hone : ((1 : ℝ) : ℂ) • deriv U_hol (r : ℂ) = deriv U_hol (r : ℂ) := by
      push_cast
      exact one_smul ℂ _
    rw [hone] at hcomp
    exact hcomp
  have hode_r : (r : ℂ) • deriv U_hol (r : ℂ) = bbField c' L' y₀ ((r : ℂ), U_hol (r : ℂ)) :=
    hode_ball (hzr_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hlip_r : ‖U_hol (r : ℂ) - bbBase c' y₀ τ₀ ν₀‖ ≤ M * r := by
    rw [← hU_zero]
    let B : Set ℂ := Metric.ball (0 : ℂ) ρ
    have hB_diff : ∀ z ∈ B, DifferentiableAt ℂ U_hol z := fun z hz =>
      (hU_ball z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
    have hB_bdd : ∀ z ∈ B, ‖deriv U_hol z‖ ≤ M := fun z hz =>
      hδ₃_bdd ((Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hmvt := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
      hB_diff hB_bdd (Metric.mem_ball_self hρ) (Metric.mem_ball.mpr hzr_dist)
    simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hmvt
  exact ⟨hd_real, hode_r, hlip_r⟩

/-- Second half of the radial asymptotics: given the rescaled 1D functions `(κ_r, y_r, τ_r, ν_r)`
on `(0, r₁]` satisfying the linear ODEs, `O(r)` triple estimates, boundedness of `r κ_r'`, and
the rescaled Euler identity (5.6), construct the Briot–Bouquet trajectory `U_rad(r) = U_* + O(r)` on
`(0, r₁]`. -/
lemma exists_bb_trajectory_of_rescaled_euler
    {m : ℕ} (c' L' : ℂ) {r₁ M_k M_ξ : ℝ} (hr₁_pos : 0 < r₁) (hM_k_pos : 0 < M_k)
    (hM_ξ_nn : 0 ≤ M_ξ)
    (y₀ τ₀ ν₀ : Fin m → ℂ)
    (M_Y C_τ δ_denom C_w C_term : Fin m → ℝ)
    (hMY_pos : ∀ i, 0 < M_Y i) (hC_τ_nn : ∀ i, 0 ≤ C_τ i)
    (hδ_denom_pos : ∀ i, 0 < δ_denom i) (hCw_nn : ∀ i, 0 ≤ C_w i)
    (hC_term_nn : ∀ i, 0 ≤ C_term i)
    (hδ_eq_not_zero : ∀ i, y₀ i ≠ 0 → δ_denom i = ‖y₀ i‖ / 2)
    (κ_r κ_r' κ_r'' : ℝ → ℂ)
    (y_r τ_r ν_r : Fin m → ℝ → ℂ)
    (hd_κ : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt κ_r (κ_r' r) r)
    (hd_κ' : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt κ_r' (κ_r'' r) r)
    (hd_τ : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      HasDerivAt (τ_r i) (κ_r r * ν_r i r - c' * y_r i r) r)
    (hd_ν : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      HasDerivAt (ν_r i) (-κ_r r * τ_r i r) r)
    (hd_F : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      let F_i := fun t : ℝ => (τ_r i t - (y_r i t - y₀ i) / (t : ℂ)) / (t : ℂ)
      HasDerivAt F_i ((-2 * F_i r + κ_r r * ν_r i r - c' * y_r i r) / (r : ℂ)) r)
    (hy_ne : ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ i : Fin m, y_r i r ≠ 0)
    (hκ_bdd : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖κ_r r‖ ≤ M_k)
    (hν_bdd : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁, ‖ν_r i r‖ ≤ M_Y i)
    (hy_low_nz : ∀ (i : Fin m), y₀ i ≠ 0 → ∀ r ∈ Ioc (0 : ℝ) r₁, δ_denom i ≤ ‖y_r i r‖)
    (hy_Or : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁, ‖y_r i r - y₀ i‖ ≤ M_Y i * r)
    (hτ_Or : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁, ‖τ_r i r - τ₀ i‖ ≤ C_τ i * r)
    (hν_Or : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁, ‖ν_r i r - ν₀ i‖ ≤ (M_k * M_Y i) * r)
    (hF_bdd : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖(τ_r i r - (y_r i r - y₀ i) / (r : ℂ)) / (r : ℂ)‖ ≤ C_τ i)
    (hw_Or : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖(r : ℂ) * τ_r i r / y_r i r - (if y₀ i = 0 then (1 : ℂ) else 0)‖ ≤ C_w i * r)
    (hw_bdd : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖(r : ℂ) * τ_r i r / y_r i r‖ ≤ 1 + C_w i * r₁)
    (hterm_i_est : ∀ (i : Fin m), ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖((r : ℂ) * τ_r i r / y_r i r - 1) * (ν_r i r / y_r i r)‖ ≤ C_term i)
    (hξ_bdd : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖(r : ℂ) * κ_r' r‖ ≤ M_ξ)
    (heuler_scaled : ∀ r ∈ Ioc (0 : ℝ) r₁,
      let w := fun i : Fin m => (r : ℂ) * τ_r i r / y_r i r
      2 * (r : ℂ) ^ 2 * κ_r'' r + ((∑ i, w i) + 6) * (r : ℂ) * κ_r' r +
        (3 + 2 * (∑ i, w i) - (∑ i, w i ^ 2) + (r : ℂ) ^ 2 * κ_r r ^ 2 -
          (((m : ℂ) + 3) * c' - L') / 2 * (r : ℂ) ^ 2) * κ_r r =
      ∑ i, (w i - 1) ^ 2 * (ν_r i r / y_r i r)) :
    ∃ (U_rad U_rad' : ℝ → BBState m) (M_rad : ℝ),
      0 ≤ M_rad ∧
      (∀ r ∈ Ioc (0 : ℝ) r₁, bbProjK m (U_rad r) = κ_r r) ∧
      (∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt U_rad (U_rad' r) r) ∧
      (∀ r ∈ Ioc (0 : ℝ) r₁, (r : ℂ) • U_rad' r = bbField c' L' y₀ ((r : ℂ), U_rad r)) ∧
      (∀ r ∈ Ioc (0 : ℝ) r₁, ‖U_rad r - bbBase c' y₀ τ₀ ν₀‖ ≤ M_rad * r) := by
  let F_r : Fin m → ℝ → ℂ := fun i r => (τ_r i r - (y_r i r - y₀ i) / (r : ℂ)) / (r : ℂ)
  let w_r : Fin m → ℝ → ℂ := fun i r => (r : ℂ) * τ_r i r / y_r i r
  let w₀ : Fin m → ℂ := fun i => if y₀ i = 0 then 1 else 0
  let κ_star : ℂ := bbKStar y₀ ν₀
  let m_J : ℕ := bbCardJ y₀
  let α_c : ℂ := (((m : ℂ) + 3) * c' - L') / 2
  let lim_q : Fin m → ℂ := fun i => if y₀ i = 0 then (0 : ℂ) else ν₀ i / y₀ i
  have hmJ_sum : (∑ i : Fin m, w₀ i) = (m_J : ℂ) := by
    dsimp [w₀, m_J, bbCardJ]
    simp
  have hκ_star_eq : ((m_J : ℂ) + 3) * κ_star = ∑ i : Fin m, lim_q i := by
    dsimp [κ_star, bbKStar, m_J, lim_q]
    have hne := bbCardJ_add_three_ne_zero y₀
    field_simp [hne]
  let C_rhs : Fin m → ℝ := fun i =>
    C_w i * C_term i +
      C_w i * (3 + C_w i * r₁) * (M_Y i / δ_denom i) +
      (M_k * M_Y i + ‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i
  have hCrhs_nn : ∀ i, 0 ≤ C_rhs i := by
    intro i
    dsimp [C_rhs]
    have h1 : 0 ≤ C_w i * C_term i := mul_nonneg (hCw_nn i) (hC_term_nn i)
    have h2 : 0 ≤ C_w i * (3 + C_w i * r₁) * (M_Y i / δ_denom i) :=
      mul_nonneg
        (mul_nonneg (hCw_nn i) (by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le]))
        (div_nonneg (hMY_pos i).le (hδ_denom_pos i).le)
    have h3 : 0 ≤ (M_k * M_Y i + ‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i :=
      div_nonneg
        (add_nonneg (mul_nonneg hM_k_pos.le (hMY_pos i).le)
          (div_nonneg (mul_nonneg (norm_nonneg _) (hMY_pos i).le)
            (mul_nonneg zero_le_two (hδ_denom_pos i).le)))
        (hδ_denom_pos i).le
    linarith
  have hrhs_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖(w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - lim_q i‖ ≤ C_rhs i * r := by
    intro i r hr
    dsimp [lim_q]
    split_ifs with hy0
    · rw [sub_zero]
      have hsplit : (w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) =
          (w_r i r - 1) * ((w_r i r - 1) * (ν_r i r / y_r i r)) := by ring
      rw [hsplit, norm_mul]
      have hw1 : ‖w_r i r - 1‖ ≤ C_w i * r := by
        simpa [hy0] using hw_Or i r hr
      have h1 : ‖w_r i r - 1‖ * ‖(w_r i r - 1) * (ν_r i r / y_r i r)‖ ≤
          (C_w i * r) * C_term i :=
        mul_le_mul hw1 (hterm_i_est i r hr) (norm_nonneg _)
          (mul_nonneg (hCw_nn i) hr.1.le)
      have h2 : C_w i * C_term i ≤ C_rhs i := by
        dsimp [C_rhs]
        have ha : 0 ≤ C_w i * (3 + C_w i * r₁) * (M_Y i / δ_denom i) :=
          mul_nonneg
            (mul_nonneg (hCw_nn i) (by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le]))
            (div_nonneg (hMY_pos i).le (hδ_denom_pos i).le)
        have hb : 0 ≤ (M_k * M_Y i + ‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i :=
          div_nonneg
            (add_nonneg (mul_nonneg hM_k_pos.le (hMY_pos i).le)
              (div_nonneg (mul_nonneg (norm_nonneg _) (hMY_pos i).le)
                (mul_nonneg zero_le_two (hδ_denom_pos i).le)))
            (hδ_denom_pos i).le
        linarith
      calc ‖w_r i r - 1‖ * ‖(w_r i r - 1) * (ν_r i r / y_r i r)‖
          ≤ (C_w i * C_term i) * r := by linarith
        _ ≤ C_rhs i * r := mul_le_mul_of_nonneg_right h2 hr.1.le
    · have hy_low := hy_low_nz i hy0 r hr
      have hδ_eq := hδ_eq_not_zero i hy0
      have hy0_eq2 : ‖y₀ i‖ = 2 * δ_denom i := by linarith
      have hdecomp : (w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - ν₀ i / y₀ i =
          (w_r i r * (w_r i r - 2)) * (ν_r i r / y_r i r) +
            (ν_r i r / y_r i r - ν₀ i / y₀ i) := by ring
      rw [hdecomp]
      have hw_le : ‖w_r i r‖ ≤ C_w i * r := by
        simpa [w_r, hy0] using hw_Or i r hr
      have hw2_le : ‖w_r i r - 2‖ ≤ 3 + C_w i * r₁ := by
        have htri : ‖w_r i r - 2‖ ≤ ‖w_r i r‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        have h2c : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
        linarith [hw_bdd i r hr]
      have hq_le : ‖ν_r i r / y_r i r‖ ≤ M_Y i / δ_denom i := by
        rw [norm_div]
        exact div_le_div₀ (hMY_pos i).le (hν_bdd i r hr) (hδ_denom_pos i) hy_low
      have hpart1 : ‖(w_r i r * (w_r i r - 2)) * (ν_r i r / y_r i r)‖ ≤
          (C_w i * (3 + C_w i * r₁) * (M_Y i / δ_denom i)) * r := by
        rw [norm_mul, norm_mul]
        have h1 : ‖w_r i r‖ * ‖w_r i r - 2‖ ≤ (C_w i * r) * (3 + C_w i * r₁) :=
          mul_le_mul hw_le hw2_le (norm_nonneg _) (mul_nonneg (hCw_nn i) hr.1.le)
        have h2 := mul_le_mul h1 hq_le (norm_nonneg _)
          (mul_nonneg (mul_nonneg (hCw_nn i) hr.1.le)
            (by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le]))
        linarith
      have hq_diff_eq : ν_r i r / y_r i r - ν₀ i / y₀ i =
          (ν_r i r - ν₀ i) / y_r i r + (ν₀ i / y₀ i) * ((y₀ i - y_r i r) / y_r i r) := by
        have hyr_ne : y_r i r ≠ 0 := hy_ne r hr i
        field_simp [hyr_ne, hy0]
        ring
      have hpart2 : ‖ν_r i r / y_r i r - ν₀ i / y₀ i‖ ≤
          ((M_k * M_Y i + ‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i) * r := by
        rw [hq_diff_eq]
        have htri := norm_add_le ((ν_r i r - ν₀ i) / y_r i r)
          ((ν₀ i / y₀ i) * ((y₀ i - y_r i r) / y_r i r))
        have ha : ‖(ν_r i r - ν₀ i) / y_r i r‖ ≤ (M_k * M_Y i / δ_denom i) * r := by
          rw [norm_div]
          have h1 := div_le_div₀ (mul_nonneg (mul_nonneg hM_k_pos.le (hMY_pos i).le) hr.1.le)
            (hν_Or i r hr) (hδ_denom_pos i) hy_low
          simpa [mul_div_right_comm] using h1
        have hb : ‖(ν₀ i / y₀ i) * ((y₀ i - y_r i r) / y_r i r)‖ ≤
            ((‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i) * r := by
          rw [norm_mul, norm_div, norm_div, norm_sub_rev, hy0_eq2]
          have h1 : ‖y_r i r - y₀ i‖ / ‖y_r i r‖ ≤ (M_Y i * r) / δ_denom i :=
            div_le_div₀ (mul_nonneg (hMY_pos i).le hr.1.le) (hy_Or i r hr)
              (hδ_denom_pos i) hy_low
          have h2 := mul_le_mul_of_nonneg_left h1
            (div_nonneg (norm_nonneg (ν₀ i)) (mul_nonneg zero_le_two (hδ_denom_pos i).le))
          have hrew : (‖ν₀ i‖ / (2 * δ_denom i)) * ((M_Y i * r) / δ_denom i) =
              ((‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i) * r := by ring
          exact h2.trans_eq hrew
        have hsum_ab : (M_k * M_Y i / δ_denom i) * r +
            ((‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i) * r =
            ((M_k * M_Y i + ‖ν₀ i‖ * M_Y i / (2 * δ_denom i)) / δ_denom i) * r := by
          rw [← add_mul, add_div]
        exact (htri.trans (add_le_add ha hb)).trans_eq hsum_ab
      have htri_tot := norm_add_le
        ((w_r i r * (w_r i r - 2)) * (ν_r i r / y_r i r))
        (ν_r i r / y_r i r - ν₀ i / y₀ i)
      have h0_nn : 0 ≤ (C_w i * C_term i) * r :=
        mul_nonneg (mul_nonneg (hCw_nn i) (hC_term_nn i)) hr.1.le
      dsimp [C_rhs]
      linarith
  let C_euler : ℝ :=
    (∑ i : Fin m, C_w i) * M_ξ +
      ((∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁)) + (M_k ^ 2 + ‖α_c‖) * r₁) * M_k +
      (∑ i : Fin m, C_rhs i)
  have hC_euler_nn : 0 ≤ C_euler := by
    dsimp [C_euler]
    have h1 : 0 ≤ (∑ i : Fin m, C_w i) * M_ξ :=
      mul_nonneg (Finset.sum_nonneg fun i _ => hCw_nn i) hM_ξ_nn
    have h2 : 0 ≤ ∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁) :=
      Finset.sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg zero_le_two (hCw_nn i))
          (mul_nonneg (sq_nonneg _) hr₁_pos.le)
    have h3 : 0 ≤ (M_k ^ 2 + ‖α_c‖) * r₁ :=
      mul_nonneg (add_nonneg (sq_nonneg _) (norm_nonneg _)) hr₁_pos.le
    have h4 : 0 ≤ ∑ i : Fin m, C_rhs i := Finset.sum_nonneg fun i _ => hCrhs_nn i
    exact add_nonneg (add_nonneg h1 (mul_nonneg (add_nonneg h2 h3) hM_k_pos.le)) h4
  let u_κ : ℝ → ℂ := fun r => κ_r r - κ_star
  have hdu_κ : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt u_κ (κ_r' r) r := fun r hr => by
    have h1 : HasDerivAt u_κ (κ_r' r - 0) r :=
      (hd_κ r hr).sub (hasDerivAt_const r κ_star)
    rwa [sub_zero] at h1
  have hu_κ_bdd : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖u_κ r‖ ≤ M_k + ‖κ_star‖ := fun r hr =>
    (norm_sub_le _ _).trans (add_le_add (hκ_bdd r hr) le_rfl)
  have hu_κ_ode : ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖2 * (r : ℂ) ^ 2 * κ_r'' r + ((m_J : ℂ) + 6) * (r : ℂ) * κ_r' r +
        ((m_J : ℂ) + 3) * u_κ r‖ ≤ C_euler * r := by
    intro r hr
    have heul := heuler_scaled r hr
    have hident : 2 * (r : ℂ) ^ 2 * κ_r'' r + ((m_J : ℂ) + 6) * (r : ℂ) * κ_r' r +
        ((m_J : ℂ) + 3) * u_κ r =
        (∑ i : Fin m, (w₀ i - w_r i r)) * ((r : ℂ) * κ_r' r) +
          ((∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
            (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2) * κ_r r +
          ∑ i : Fin m, ((w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - lim_q i) := by
      have hsum1 : ∑ i : Fin m, (w₀ i - w_r i r) = (m_J : ℂ) - ∑ i, w_r i r := by
        rw [Finset.sum_sub_distrib, hmJ_sum]
      have hsum2 : ∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2) =
          (m_J : ℂ) - 2 * (∑ i, w_r i r) + ∑ i, w_r i r ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmJ_sum]
      have hsum3 : ∑ i : Fin m, ((w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - lim_q i) =
          (∑ i, (w_r i r - 1) ^ 2 * (ν_r i r / y_r i r)) - ((m_J : ℂ) + 3) * κ_star := by
        rw [Finset.sum_sub_distrib, hκ_star_eq]
      rw [hsum1, hsum2, hsum3]
      dsimp [u_κ, α_c, w_r] at heul ⊢
      linear_combination heul
    rw [hident]
    have hp1 : ‖(∑ i : Fin m, (w₀ i - w_r i r)) * ((r : ℂ) * κ_r' r)‖ ≤
        ((∑ i : Fin m, C_w i) * M_ξ) * r := by
      rw [norm_mul]
      have hs : ‖∑ i : Fin m, (w₀ i - w_r i r)‖ ≤ (∑ i : Fin m, C_w i) * r := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_sub_rev]
        exact hw_Or i r hr
      have hm := mul_le_mul hs (hξ_bdd r hr) (norm_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun i _ => hCw_nn i) hr.1.le)
      linarith
    have hp2 : ‖((∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
        (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2) * κ_r r‖ ≤
        (((∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁)) + (M_k ^ 2 + ‖α_c‖) * r₁) * M_k) * r := by
      rw [norm_mul]
      have hquad_sum : ‖∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)‖ ≤
          (∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁)) * r := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have hw0_sq : w₀ i ^ 2 = w₀ i := by dsimp [w₀]; split_ifs <;> norm_num
        have hrew : w₀ i - 2 * w_r i r + w_r i r ^ 2 =
            (2 * w₀ i - 2) * (w_r i r - w₀ i) + (w_r i r - w₀ i) ^ 2 := by
          linear_combination hw0_sq
        rw [hrew]
        have h2w0 : ‖2 * w₀ i - 2‖ ≤ 2 := by dsimp [w₀]; split_ifs <;> norm_num
        have hd_le : ‖w_r i r - w₀ i‖ ≤ C_w i * r := hw_Or i r hr
        have hd_r₁ : ‖w_r i r - w₀ i‖ ≤ C_w i * r₁ :=
          hd_le.trans (mul_le_mul_of_nonneg_left hr.2 (hCw_nn i))
        have ha : ‖(2 * w₀ i - 2) * (w_r i r - w₀ i)‖ ≤ 2 * (C_w i * r) := by
          rw [norm_mul]
          exact mul_le_mul h2w0 hd_le (norm_nonneg _) zero_le_two
        have hb : ‖(w_r i r - w₀ i) ^ 2‖ ≤ (C_w i * r₁) * (C_w i * r) := by
          rw [norm_pow, sq]
          exact mul_le_mul hd_r₁ hd_le (norm_nonneg _) (mul_nonneg (hCw_nn i) hr₁_pos.le)
        calc ‖(2 * w₀ i - 2) * (w_r i r - w₀ i) + (w_r i r - w₀ i) ^ 2‖
            ≤ 2 * (C_w i * r) + (C_w i * r₁) * (C_w i * r) :=
              (norm_add_le _ _).trans (add_le_add ha hb)
          _ = (2 * C_w i + C_w i ^ 2 * r₁) * r := by ring
      have hr2_part : ‖-(r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2‖ ≤
          ((M_k ^ 2 + ‖α_c‖) * r₁) * r := by
        have htri := norm_add_le (-(r : ℂ) ^ 2 * κ_r r ^ 2) (α_c * (r : ℂ) ^ 2)
        have hnorm_r2 : ‖(r : ℂ) ^ 2‖ = r ^ 2 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        have hr2_le : r ^ 2 ≤ r₁ * r := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hr.2 hr.1.le
        have ha : ‖-(r : ℂ) ^ 2 * κ_r r ^ 2‖ ≤ M_k ^ 2 * (r₁ * r) := by
          rw [norm_mul, norm_neg, hnorm_r2, norm_pow]
          have hk2 : ‖κ_r r‖ ^ 2 ≤ M_k ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (κ_r r), hM_k_pos]) (hκ_bdd r hr)
          have hm := mul_le_mul hr2_le hk2 (sq_nonneg _) (mul_nonneg hr₁_pos.le hr.1.le)
          linarith
        have hb : ‖α_c * (r : ℂ) ^ 2‖ ≤ ‖α_c‖ * (r₁ * r) := by
          rw [norm_mul, hnorm_r2]
          exact mul_le_mul_of_nonneg_left hr2_le (norm_nonneg _)
        calc ‖-(r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2‖
            ≤ M_k ^ 2 * (r₁ * r) + ‖α_c‖ * (r₁ * r) := htri.trans (add_le_add ha hb)
          _ = ((M_k ^ 2 + ‖α_c‖) * r₁) * r := by ring
      have hbrack : ‖(∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
          (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2‖ ≤
          ((∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁)) + (M_k ^ 2 + ‖α_c‖) * r₁) * r := by
        have hrew : (∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
            (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2 =
            (∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) +
              (-(r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2) := by ring
        rw [hrew]
        exact (norm_add_le _ _).trans ((add_le_add hquad_sum hr2_part).trans_eq (by ring))
      have h2nn : 0 ≤ (∑ i : Fin m, (2 * C_w i + C_w i ^ 2 * r₁)) + (M_k ^ 2 + ‖α_c‖) * r₁ :=
        add_nonneg
          (Finset.sum_nonneg fun i _ =>
            add_nonneg (mul_nonneg zero_le_two (hCw_nn i))
              (mul_nonneg (sq_nonneg _) hr₁_pos.le))
          (mul_nonneg (add_nonneg (sq_nonneg _) (norm_nonneg _)) hr₁_pos.le)
      have hm := mul_le_mul hbrack (hκ_bdd r hr) (norm_nonneg _) (mul_nonneg h2nn hr.1.le)
      linarith
    have hp3 : ‖∑ i : Fin m, ((w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - lim_q i)‖ ≤
        (∑ i : Fin m, C_rhs i) * r := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hrhs_Or i r hr)
    have htri1 := norm_add_le
      ((∑ i : Fin m, (w₀ i - w_r i r)) * ((r : ℂ) * κ_r' r) +
        ((∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
          (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2) * κ_r r)
      (∑ i : Fin m, ((w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) - lim_q i))
    have htri2 := norm_add_le
      ((∑ i : Fin m, (w₀ i - w_r i r)) * ((r : ℂ) * κ_r' r))
      (((∑ i : Fin m, (w₀ i - 2 * w_r i r + w_r i r ^ 2)) -
        (r : ℂ) ^ 2 * κ_r r ^ 2 + α_c * (r : ℂ) ^ 2) * κ_r r)
    dsimp [C_euler]
    linarith
  obtain ⟨K_κ, hK_κ_nn, hK_κ_est⟩ :=
    norm_le_mul_of_euler_second_order m_J hC_euler_nn hdu_κ hd_κ'
      hu_κ_bdd hξ_bdd hu_κ_ode
  let F₀ : Fin m → ℂ := bbFStar c' y₀ ν₀
  let C_F_ode : Fin m → ℝ := fun i => K_κ * M_Y i + ‖κ_star‖ * (M_k * M_Y i) + ‖c'‖ * M_Y i
  have hCF_ode_nn : ∀ i, 0 ≤ C_F_ode i := fun i => by
    dsimp [C_F_ode]
    exact add_nonneg
      (add_nonneg (mul_nonneg hK_κ_nn (hMY_pos i).le)
        (mul_nonneg (norm_nonneg _) (mul_nonneg hM_k_pos.le (hMY_pos i).le)))
      (mul_nonneg (norm_nonneg _) (hMY_pos i).le)
  have hF_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖F_r i r - F₀ i‖ ≤ (C_F_ode i / 3) * r := by
    intro i
    let f_i : ℝ → ℂ := fun t => F_r i t - F₀ i
    let f_i' : ℝ → ℂ := fun t => (-2 * F_r i t + κ_r t * ν_r i t - c' * y_r i t) / (t : ℂ)
    have hdf_i : ∀ t ∈ Ioc (0 : ℝ) r₁, HasDerivAt f_i (f_i' t) t := fun t ht => by
      have h1 : HasDerivAt f_i (f_i' t - 0) t :=
        (hd_F i t ht).sub (hasDerivAt_const t (F₀ i))
      rwa [sub_zero] at h1
    have hf_i_bdd : ∀ t ∈ Ioc (0 : ℝ) r₁, ‖f_i t‖ ≤ C_τ i + ‖F₀ i‖ := fun t ht =>
      (norm_sub_le _ _).trans (add_le_add (hF_bdd i t ht) le_rfl)
    have hf_i_ode : ∀ t ∈ Ioc (0 : ℝ) r₁,
        ‖(t : ℂ) * f_i' t - (-2 : ℂ) * f_i t‖ ≤ C_F_ode i * t := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hident : (t : ℂ) * f_i' t - (-2 : ℂ) * f_i t =
          (κ_r t - κ_star) * ν_r i t + κ_star * (ν_r i t - ν₀ i) - c' * (y_r i t - y₀ i) := by
        dsimp only [f_i, f_i']
        rw [mul_div_cancel₀ _ ht0]
        have hF0_eq : (-2 : ℂ) * (F_r i t - F₀ i) =
            -2 * F_r i t + (κ_star * ν₀ i - c' * y₀ i) := by
          dsimp only [F₀, bbFStar, κ_star]
          ring
        rw [hF0_eq]
        ring
      rw [hident]
      have htri1 := norm_sub_le
        ((κ_r t - κ_star) * ν_r i t + κ_star * (ν_r i t - ν₀ i))
        (c' * (y_r i t - y₀ i))
      have htri2 := norm_add_le
        ((κ_r t - κ_star) * ν_r i t)
        (κ_star * (ν_r i t - ν₀ i))
      have ha : ‖(κ_r t - κ_star) * ν_r i t‖ ≤ (K_κ * M_Y i) * t := by
        rw [norm_mul]
        have hm := mul_le_mul (hK_κ_est t ht).1 (hν_bdd i t ht)
          (norm_nonneg _) (mul_nonneg hK_κ_nn ht.1.le)
        linarith
      have hb : ‖κ_star * (ν_r i t - ν₀ i)‖ ≤ (‖κ_star‖ * (M_k * M_Y i)) * t := by
        rw [norm_mul]
        have hm := mul_le_mul_of_nonneg_left (hν_Or i t ht) (norm_nonneg κ_star)
        linarith
      have hc : ‖c' * (y_r i t - y₀ i)‖ ≤ (‖c'‖ * M_Y i) * t := by
        rw [norm_mul]
        have hm := mul_le_mul_of_nonneg_left (hy_Or i t ht) (norm_nonneg c')
        linarith
      dsimp [C_F_ode]
      linarith
    have hσ_neg : ((-2 : ℂ).re) < 0 := by norm_num
    have h1m : 1 - (-2 : ℂ).re = 3 := by norm_num
    intro r hr
    have hest := norm_le_mul_of_euler_first_order hσ_neg hdf_i hf_i_bdd hf_i_ode r hr
    rwa [h1m] at hest
  let U_rad : ℝ → BBState m := fun r =>
    (fun i => τ_r i r, fun i => ν_r i r, fun i => F_r i r, κ_r r, (r : ℂ) * κ_r' r)
  let U_rad' : ℝ → BBState m := fun r =>
    (fun i => κ_r r * ν_r i r - c' * y_r i r,
     fun i => -κ_r r * τ_r i r,
     fun i => (-2 * F_r i r + κ_r r * ν_r i r - c' * y_r i r) / (r : ℂ),
     κ_r' r,
     κ_r' r + (r : ℂ) * κ_r'' r)
  have hd_U_rad : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt U_rad (U_rad' r) r := by
    intro r hr
    have hdT : HasDerivAt (fun t => fun i => τ_r i t)
        (fun i => κ_r r * ν_r i r - c' * y_r i r) r :=
      hasDerivAt_pi.mpr fun i => hd_τ i r hr
    have hdN : HasDerivAt (fun t => fun i => ν_r i t)
        (fun i => -κ_r r * τ_r i r) r :=
      hasDerivAt_pi.mpr fun i => hd_ν i r hr
    have hdF : HasDerivAt (fun t => fun i => F_r i t)
        (fun i => (-2 * F_r i r + κ_r r * ν_r i r - c' * y_r i r) / (r : ℂ)) r :=
      hasDerivAt_pi.mpr fun i => hd_F i r hr
    have hdK := hd_κ r hr
    have hdXi : HasDerivAt (fun t : ℝ => (t : ℂ) * κ_r' t)
        (κ_r' r + (r : ℂ) * κ_r'' r) r := by
      have hd_id : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      have hm : HasDerivAt (fun t : ℝ => (t : ℂ) * κ_r' t)
          ((1 : ℂ) * κ_r' r + (r : ℂ) * κ_r'' r) r := hd_id.mul (hd_κ' r hr)
      rwa [one_mul] at hm
    exact hdT.prodMk (hdN.prodMk (hdF.prodMk (hdK.prodMk hdXi)))
  have hode_U_rad : ∀ r ∈ Ioc (0 : ℝ) r₁,
      (r : ℂ) • U_rad' r = bbField c' L' y₀ ((r : ℂ), U_rad r) := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    exact bbField_radial_trajectory c' L' (r : ℂ) (κ_r r) (κ_r' r) (κ_r'' r) hr0
      y₀ (fun i => y_r i r) (fun i => τ_r i r) (fun i => ν_r i r)
      (hy_ne r hr) (heuler_scaled r hr)
  let M_rad : ℝ :=
    K_κ + ∑ i : Fin m, (C_τ i + M_k * M_Y i + C_F_ode i / 3)
  have hM_rad_nn : 0 ≤ M_rad := by
    dsimp [M_rad]
    refine add_nonneg hK_κ_nn (Finset.sum_nonneg fun i _ => ?_)
    exact add_nonneg
      (add_nonneg (hC_τ_nn i) (mul_nonneg hM_k_pos.le (hMY_pos i).le))
      (div_nonneg (hCF_ode_nn i) (by norm_num))
  have hbdd_U_rad : ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖U_rad r - bbBase c' y₀ τ₀ ν₀‖ ≤ M_rad * r := by
    intro r hr
    rw [norm_bbState_le_iff m (mul_nonneg hM_rad_nn hr.1.le)]
    have hi_le_M : ∀ i : Fin m,
        C_τ i + M_k * M_Y i + C_F_ode i / 3 ≤ M_rad := fun i => by
      have hs : C_τ i + M_k * M_Y i + C_F_ode i / 3 ≤
          ∑ j : Fin m, (C_τ j + M_k * M_Y j + C_F_ode j / 3) :=
        Finset.single_le_sum
          (fun j _ => add_nonneg
            (add_nonneg (hC_τ_nn j) (mul_nonneg hM_k_pos.le (hMY_pos j).le))
            (div_nonneg (hCF_ode_nn j) (by norm_num)))
          (Finset.mem_univ i)
      dsimp [M_rad]
      linarith
    have hK_le_M : K_κ ≤ M_rad := by
      have hs : 0 ≤ ∑ j : Fin m, (C_τ j + M_k * M_Y j + C_F_ode j / 3) :=
        Finset.sum_nonneg fun j _ => add_nonneg
          (add_nonneg (hC_τ_nn j) (mul_nonneg hM_k_pos.le (hMY_pos j).le))
          (div_nonneg (hCF_ode_nn j) (by norm_num))
      dsimp [M_rad]
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1 : C_τ i ≤ M_rad := by
        have := hi_le_M i
        have hnn1 : 0 ≤ M_k * M_Y i := mul_nonneg hM_k_pos.le (hMY_pos i).le
        have hnn2 : 0 ≤ C_F_ode i / 3 := div_nonneg (hCF_ode_nn i) (by norm_num)
        linarith
      exact (hτ_Or i r hr).trans (mul_le_mul_of_nonneg_right h1 hr.1.le)
    · intro i
      have h1 : M_k * M_Y i ≤ M_rad := by
        have := hi_le_M i
        have hnn1 : 0 ≤ C_τ i := hC_τ_nn i
        have hnn2 : 0 ≤ C_F_ode i / 3 := div_nonneg (hCF_ode_nn i) (by norm_num)
        linarith
      exact (hν_Or i r hr).trans (mul_le_mul_of_nonneg_right h1 hr.1.le)
    · intro i
      have h1 : C_F_ode i / 3 ≤ M_rad := by
        have := hi_le_M i
        have hnn1 : 0 ≤ C_τ i := hC_τ_nn i
        have hnn2 : 0 ≤ M_k * M_Y i := mul_nonneg hM_k_pos.le (hMY_pos i).le
        linarith
      exact (hF_Or i r hr).trans (mul_le_mul_of_nonneg_right h1 hr.1.le)
    · exact (hK_κ_est r hr).1.trans (mul_le_mul_of_nonneg_right hK_le_M hr.1.le)
    · change ‖(r : ℂ) * κ_r' r - 0‖ ≤ M_rad * r
      rw [sub_zero]
      exact (hK_κ_est r hr).2.trans (mul_le_mul_of_nonneg_right hK_le_M hr.1.le)
  exact ⟨U_rad, U_rad', M_rad, hM_rad_nn, fun _ _ => rfl, hd_U_rad, hode_U_rad, hbdd_U_rad⟩

/-- Section 5.4 holomorphic extension from radial boundedness, limiting triples with
`y_star i = 0 → t_star i ≠ 0`, and the exact radial Euler identity (5.6). -/
theorem extendsAt_of_radial_bounded_of_euler
    (hBB : BriotBouquetExistence)
    {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (htrace : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (heuler : RadialEulerIdentity c L k X p e R)
    (hk_bdd : ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖k (p + e * (r : ℂ))‖ ≤ M)
    (y_star t_star n_star : Fin m → ℂ)
    (hy : ∀ i, Tendsto (fun r : ℝ => (X i).y (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (y_star i)))
    (ht : ∀ i, Tendsto (fun r : ℝ => (X i).t (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (t_star i)))
    (hn : ∀ i, Tendsto (fun r : ℝ => (X i).n (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (n_star i)))
    (ht_ne : ∀ i, y_star i = 0 → t_star i ≠ 0) :
    ExtendsAt k (Metric.ball (p + e * (R : ℂ)) R) p := by
  have he_ne : e ≠ 0 := fun h0 => by simp [h0] at he
  let U : Set ℂ := Metric.ball (p + e * (R : ℂ)) R
  let z_r : ℝ → ℂ := fun r => p + e * (r : ℂ)
  let c' : ℂ := e ^ 2 * c
  let L' : ℂ := e ^ 2 * L
  let y₀ : Fin m → ℂ := y_star
  let τ₀ : Fin m → ℂ := fun i => e * t_star i
  let ν₀ : Fin m → ℂ := fun i => e * n_star i
  have hτ₀_ne : ∀ i : Fin m, y₀ i = 0 → τ₀ i ≠ 0 := fun i hi =>
    mul_ne_zero he_ne (ht_ne i hi)
  let κ_r : ℝ → ℂ := fun r => e * k (z_r r)
  let κ_r' : ℝ → ℂ := fun r => e ^ 2 * deriv k (z_r r)
  let κ_r'' : ℝ → ℂ := fun r => e ^ 3 * deriv (deriv k) (z_r r)
  let y_r : Fin m → ℝ → ℂ := fun i r => (X i).y (z_r r)
  let τ_r : Fin m → ℝ → ℂ := fun i r => e * (X i).t (z_r r)
  let ν_r : Fin m → ℝ → ℂ := fun i r => e * (X i).n (z_r r)
  let F_r : Fin m → ℝ → ℂ := fun i r => (τ_r i r - (y_r i r - y₀ i) / (r : ℂ)) / (r : ℂ)
  -- Limits along r → 0+
  have hy_lim : ∀ i, Tendsto (y_r i) (𝓝[>] (0 : ℝ)) (𝓝 (y₀ i)) := hy
  have hτ_lim : ∀ i, Tendsto (τ_r i) (𝓝[>] (0 : ℝ)) (𝓝 (τ₀ i)) := fun i =>
    tendsto_const_nhds.mul (ht i)
  have hν_lim : ∀ i, Tendsto (ν_r i) (𝓝[>] (0 : ℝ)) (𝓝 (ν₀ i)) := fun i =>
    tendsto_const_nhds.mul (hn i)
  -- Derivatives along r ∈ (0, 2 * R)
  have hk_ana : AnalyticOnNhd ℂ k U := htrace.holo.analyticOnNhd Metric.isOpen_ball
  have hdk_ana : AnalyticOnNhd ℂ (deriv k) U := hk_ana.deriv
  have hz_deriv : ∀ r : ℝ, HasDerivAt z_r e r := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => e * (t : ℂ)) (e * (1 : ℂ)) r :=
      ((hasDerivAt_id r).ofReal_comp).const_mul e
    have h2 : HasDerivAt z_r (0 + e * (1 : ℂ)) r :=
      (hasDerivAt_const r p).add h1
    convert h2 using 1
    ring
  have hd_κ : ∀ r ∈ Ioo (0 : ℝ) (2 * R), HasDerivAt κ_r (κ_r' r) r := by
    intro r hr
    have hzU : z_r r ∈ U := radial_mem_disc he hr
    have h1 := ((hk_ana (z_r r) hzU).differentiableAt.hasDerivAt.scomp r (hz_deriv r)).const_mul e
    convert h1 using 1
    dsimp [κ_r']; ring
  have hd_κ' : ∀ r ∈ Ioo (0 : ℝ) (2 * R), HasDerivAt κ_r' (κ_r'' r) r := by
    intro r hr
    have hzU : z_r r ∈ U := radial_mem_disc he hr
    have h1 := ((hdk_ana (z_r r) hzU).differentiableAt.hasDerivAt.scomp r
      (hz_deriv r)).const_mul (e ^ 2)
    convert h1 using 1
    dsimp [κ_r'']; ring
  have hd_y : ∀ (i : Fin m) (r : ℝ), r ∈ Ioo (0 : ℝ) (2 * R) →
      HasDerivAt (y_r i) (τ_r i r) r := by
    intro i r hr
    have hzU : z_r r ∈ U := radial_mem_disc he hr
    exact ((htrace.lin i).dy (z_r r) hzU).scomp r (hz_deriv r)
  have hd_τ : ∀ (i : Fin m) (r : ℝ), r ∈ Ioo (0 : ℝ) (2 * R) →
      HasDerivAt (τ_r i) (κ_r r * ν_r i r - c' * y_r i r) r := by
    intro i r hr
    have hzU : z_r r ∈ U := radial_mem_disc he hr
    have h1 := (((htrace.lin i).dt (z_r r) hzU).scomp r (hz_deriv r)).const_mul e
    convert h1 using 1
    dsimp [κ_r, ν_r, y_r, c']; ring
  have hd_ν : ∀ (i : Fin m) (r : ℝ), r ∈ Ioo (0 : ℝ) (2 * R) →
      HasDerivAt (ν_r i) (-κ_r r * τ_r i r) r := by
    intro i r hr
    have hzU : z_r r ∈ U := radial_mem_disc he hr
    have h1 := (((htrace.lin i).dn (z_r r) hzU).scomp r (hz_deriv r)).const_mul e
    convert h1 using 1
    dsimp [κ_r, τ_r]; ring
  have hd_F : ∀ (i : Fin m) (r : ℝ), r ∈ Ioo (0 : ℝ) (2 * R) →
      HasDerivAt (F_r i) ((-2 * F_r i r + κ_r r * ν_r i r - c' * y_r i r) / (r : ℂ)) r := by
    intro i r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    let H : ℝ → ℂ := fun t => (t : ℂ) * τ_r i t - (y_r i t - y₀ i)
    have hF_eq : (fun t => H t / ((t : ℂ) ^ 2)) =ᶠ[𝓝 r] F_r i := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      dsimp [H, F_r]
      field_simp [ht0]
    have hd_id : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hd_H : HasDerivAt H ((r : ℂ) * (κ_r r * ν_r i r - c' * y_r i r)) r := by
      have h1 := (hd_id.mul (hd_τ i r hr)).sub ((hd_y i r hr).sub (hasDerivAt_const r (y₀ i)))
      convert h1 using 1
      ring
    have hd_r2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      have h1 := hd_id.pow 2
      convert h1 using 1
      ring
    have hd_div := hd_H.div hd_r2 (pow_ne_zero 2 hr0)
    have hd_F0 : HasDerivAt (F_r i)
        (((r : ℂ) * (κ_r r * ν_r i r - c' * y_r i r) * (r : ℂ) ^ 2 -
          H r * (2 * (r : ℂ))) / ((r : ℂ) ^ 2) ^ 2) r :=
      hF_eq.hasDerivAt_iff.mp hd_div
    convert hd_F0 using 1
    dsimp [H, F_r]
    field_simp [hr0]
    ring
  -- Eventual uniform bounds near 0+
  obtain ⟨M₀, hM₀_ev⟩ := hk_bdd
  let M_k : ℝ := max M₀ 0 + 1
  have hM_k_pos : 0 < M_k := by dsimp [M_k]; positivity
  have hκ_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖κ_r r‖ ≤ M_k := by
    filter_upwards [hM₀_ev] with r hr
    dsimp [κ_r, z_r]
    rw [norm_mul, he, one_mul]
    have : M₀ ≤ max M₀ 0 := le_max_left _ _
    linarith
  let M_Y : Fin m → ℝ := fun i => ‖y₀ i‖ + ‖τ₀ i‖ + ‖ν₀ i‖ + 3
  have hMY_pos : ∀ i, 0 < M_Y i := fun i => by dsimp [M_Y]; positivity
  have hy_bdd_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin m, ‖y_r i r‖ ≤ M_Y i := by
    rw [eventually_all]
    intro i
    have hlt := Metric.tendsto_nhds.mp (hy_lim i) 1 one_pos
    filter_upwards [hlt] with r hr
    rw [dist_eq_norm] at hr
    have htri : ‖y_r i r‖ - ‖y₀ i‖ ≤ ‖y_r i r - y₀ i‖ := norm_sub_norm_le _ _
    have hnn : 0 ≤ ‖τ₀ i‖ + ‖ν₀ i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [M_Y]; linarith
  have hτ_bdd_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin m, ‖τ_r i r‖ ≤ M_Y i := by
    rw [eventually_all]
    intro i
    have hlt := Metric.tendsto_nhds.mp (hτ_lim i) 1 one_pos
    filter_upwards [hlt] with r hr
    rw [dist_eq_norm] at hr
    have htri : ‖τ_r i r‖ - ‖τ₀ i‖ ≤ ‖τ_r i r - τ₀ i‖ := norm_sub_norm_le _ _
    have hnn : 0 ≤ ‖y₀ i‖ + ‖ν₀ i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [M_Y]; linarith
  have hν_bdd_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin m, ‖ν_r i r‖ ≤ M_Y i := by
    rw [eventually_all]
    intro i
    have hlt := Metric.tendsto_nhds.mp (hν_lim i) 1 one_pos
    filter_upwards [hlt] with r hr
    rw [dist_eq_norm] at hr
    have htri : ‖ν_r i r‖ - ‖ν₀ i‖ ≤ ‖ν_r i r - ν₀ i‖ := norm_sub_norm_le _ _
    have hnn : 0 ≤ ‖y₀ i‖ + ‖τ₀ i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    dsimp [M_Y]; linarith
  have hy_low_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin m,
      (y₀ i ≠ 0 → ‖y₀ i‖ / 2 ≤ ‖y_r i r‖) ∧
      (y₀ i = 0 → ‖τ_r i r - τ₀ i‖ ≤ ‖τ₀ i‖ / 2) := by
    rw [eventually_all]
    intro i
    by_cases hy0 : y₀ i = 0
    · have hτ0_pos : 0 < ‖τ₀ i‖ / 2 := half_pos (norm_pos_iff.mpr (hτ₀_ne i hy0))
      have hlt := Metric.tendsto_nhds.mp (hτ_lim i) (‖τ₀ i‖ / 2) hτ0_pos
      filter_upwards [hlt] with r hr
      rw [dist_eq_norm] at hr
      exact ⟨fun hne => (hne hy0).elim, fun _ => hr.le⟩
    · have hy0_pos : 0 < ‖y₀ i‖ / 2 := half_pos (norm_pos_iff.mpr hy0)
      have hlt := Metric.tendsto_nhds.mp (hy_lim i) (‖y₀ i‖ / 2) hy0_pos
      filter_upwards [hlt] with r hr
      rw [dist_eq_norm] at hr
      have htri : ‖y₀ i‖ - ‖y_r i r‖ ≤ ‖y_r i r - y₀ i‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (y₀ i) (y_r i r)
      exact ⟨fun _ => by linarith, fun h0 => (hy0 h0).elim⟩
  -- Extract radius r₁ ∈ (0, R] where all eventual bounds hold on (0, r₁]
  have hall_ev := hκ_ev.and (hy_bdd_ev.and (hτ_bdd_ev.and (hν_bdd_ev.and hy_low_ev)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall_ev
  obtain ⟨δ₀, hδ₀, hδ₀_all⟩ := hall_ev
  let r₁ : ℝ := min R (δ₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min hR (half_pos hδ₀)
  have hr₁_le_R : r₁ ≤ R := min_le_left _ _
  have hr₁_sub_Ioo : ∀ r ∈ Ioc (0 : ℝ) r₁, r ∈ Ioo (0 : ℝ) (2 * R) := fun r hr =>
    ⟨hr.1, by linarith [hr.2]⟩
  have h_on_r₁ : ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖κ_r r‖ ≤ M_k ∧
      (∀ i, ‖y_r i r‖ ≤ M_Y i) ∧
      (∀ i, ‖τ_r i r‖ ≤ M_Y i) ∧
      (∀ i, ‖ν_r i r‖ ≤ M_Y i) ∧
      (∀ i, (y₀ i ≠ 0 → ‖y₀ i‖ / 2 ≤ ‖y_r i r‖) ∧
            (y₀ i = 0 → ‖τ_r i r - τ₀ i‖ ≤ ‖τ₀ i‖ / 2)) := by
    intro r hr
    have hdist : dist r 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact (hr.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
    exact hδ₀_all hdist hr.1
  -- Lower bound ‖y_r i r‖ ≥ (‖τ₀ i‖ / 2) * r for y₀ i = 0, hence Regular X (z_r r) on (0, r₁]
  have hy_zero_low : ∀ (i : Fin m), y₀ i = 0 →
      ∀ r ∈ Ioc (0 : ℝ) r₁, (‖τ₀ i‖ / 2) * r ≤ ‖y_r i r‖ := by
    intro i hy0 r hr
    let g : ℝ → ℂ := fun t => y_r i t - τ₀ i * (t : ℂ)
    let g' : ℝ → ℂ := fun t => τ_r i t - τ₀ i
    have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hid0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        have hcont : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
      have h1 := (hy_lim i).sub ((tendsto_const_nhds (x := τ₀ i)).mul hid0)
      simpa [g, hy0] using h1
    have hg_deriv : ∀ t ∈ Ioc (0 : ℝ) r₁, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt g (τ_r i t - τ₀ i * ((1 : ℝ) : ℂ)) t :=
        (hd_y i t (hr₁_sub_Ioo t ht)).sub
          (((hasDerivAt_id t).ofReal_comp).const_mul (τ₀ i))
      convert h1 using 1
      dsimp [g']; ring
    have hg_bdd : ∀ t ∈ Ioc (0 : ℝ) r₁, ‖g' t‖ ≤ ‖τ₀ i‖ / 2 :=
      fun t ht => ((h_on_r₁ t ht).2.2.2.2 i).2 hy0
    have hmvt := norm_sub_le_mul_of_tendsto_zero_right hg_lim hg_deriv hg_bdd r hr
    rw [sub_zero] at hmvt
    have htri : ‖τ₀ i * (r : ℂ)‖ - ‖y_r i r‖ ≤ ‖y_r i r - τ₀ i * (r : ℂ)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (τ₀ i * (r : ℂ)) (y_r i r)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at htri
    dsimp [g] at hmvt
    linarith
  have hreg_r₁ : ∀ r ∈ Ioc (0 : ℝ) r₁, Regular X (z_r r) := by
    intro r hr i
    change y_r i r ≠ 0
    by_cases hy0 : y₀ i = 0
    · have hpos : 0 < (‖τ₀ i‖ / 2) * r :=
        mul_pos (half_pos (norm_pos_iff.mpr (hτ₀_ne i hy0))) hr.1
      have hle := hy_zero_low i hy0 r hr
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
    · have hpos : 0 < ‖y₀ i‖ / 2 := half_pos (norm_pos_iff.mpr hy0)
      have hle := ((h_on_r₁ r hr).2.2.2.2 i).1 hy0
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
  -- O(r) bounds on y_r - y₀, τ_r - τ₀, ν_r - ν₀, and O(1) bound on F_r
  let C_τ : Fin m → ℝ := fun i => (M_k + ‖c'‖) * M_Y i
  have hC_τ_nn : ∀ i, 0 ≤ C_τ i := fun i => by dsimp [C_τ]; positivity
  have hy_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖y_r i r - y₀ i‖ ≤ M_Y i * r := fun i =>
    norm_sub_le_mul_of_tendsto_zero_right (hy_lim i)
      (fun t ht => hd_y i t (hr₁_sub_Ioo t ht))
      (fun t ht => (h_on_r₁ t ht).2.2.1 i)
  have hτ'_bdd : ∀ (i : Fin m) (t : ℝ), t ∈ Ioc (0 : ℝ) r₁ →
      ‖κ_r t * ν_r i t - c' * y_r i t‖ ≤ C_τ i := by
    intro i t ht
    obtain ⟨hk_t, hy_t, _, hν_t, _⟩ := h_on_r₁ t ht
    calc ‖κ_r t * ν_r i t - c' * y_r i t‖
        ≤ ‖κ_r t * ν_r i t‖ + ‖c' * y_r i t‖ := norm_sub_le _ _
      _ = ‖κ_r t‖ * ‖ν_r i t‖ + ‖c'‖ * ‖y_r i t‖ := by
          rw [norm_mul (κ_r t) (ν_r i t), norm_mul c' (y_r i t)]
      _ ≤ M_k * M_Y i + ‖c'‖ * M_Y i :=
          add_le_add (mul_le_mul hk_t (hν_t i) (norm_nonneg _) hM_k_pos.le)
            (mul_le_mul_of_nonneg_left (hy_t i) (norm_nonneg _))
      _ = C_τ i := by dsimp [C_τ]; ring
  have hτ_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖τ_r i r - τ₀ i‖ ≤ C_τ i * r := fun i =>
    norm_sub_le_mul_of_tendsto_zero_right (hτ_lim i)
      (fun t ht => hd_τ i t (hr₁_sub_Ioo t ht)) (hτ'_bdd i)
  have hν_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖ν_r i r - ν₀ i‖ ≤ (M_k * M_Y i) * r := fun i =>
    norm_sub_le_mul_of_tendsto_zero_right (hν_lim i)
      (fun t ht => hd_ν i t (hr₁_sub_Ioo t ht))
      (fun t ht => by
        rw [norm_mul (-κ_r t) (τ_r i t), norm_neg]
        exact mul_le_mul (h_on_r₁ t ht).1 ((h_on_r₁ t ht).2.2.1 i)
          (norm_nonneg _) hM_k_pos.le)
  have hF_bdd : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖F_r i r‖ ≤ C_τ i := by
    intro i r hr
    let H : ℝ → ℂ := fun t => (t : ℂ) * τ_r i t - (y_r i t - y₀ i)
    let H' : ℝ → ℂ := fun t => (t : ℂ) * (κ_r t * ν_r i t - c' * y_r i t)
    have hH_lim : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hid0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)
      have h1 := (hid0.mul (hτ_lim i)).sub ((hy_lim i).sub (tendsto_const_nhds (x := y₀ i)))
      simpa [H] using h1
    have hH_deriv : ∀ t ∈ Ioc (0 : ℝ) r, HasDerivAt H (H' t) t := by
      intro t ht
      have ht₁ : t ∈ Ioc (0 : ℝ) r₁ := ⟨ht.1, ht.2.trans hr.2⟩
      have ht_oo := hr₁_sub_Ioo t ht₁
      have h1 : HasDerivAt H
          ((((1 : ℝ) : ℂ) * τ_r i t + (t : ℂ) * (κ_r t * ν_r i t - c' * y_r i t)) -
            (τ_r i t - 0)) t :=
        (((hasDerivAt_id t).ofReal_comp).mul (hd_τ i t ht_oo)).sub
          ((hd_y i t ht_oo).sub (hasDerivAt_const t (y₀ i)))
      convert h1 using 1
      dsimp [H']; ring
    have hH_bdd : ∀ t ∈ Ioc (0 : ℝ) r, ‖H' t‖ ≤ C_τ i * r := by
      intro t ht
      have ht₁ : t ∈ Ioc (0 : ℝ) r₁ := ⟨ht.1, ht.2.trans hr.2⟩
      dsimp [H']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_comm]
      exact mul_le_mul (hτ'_bdd i t ht₁) ht.2 ht.1.le (hC_τ_nn i)
    have hH_est := norm_sub_le_mul_of_tendsto_zero_right hH_lim hH_deriv hH_bdd r ⟨hr.1, le_rfl⟩
    rw [sub_zero] at hH_est
    have hF_eq : F_r i r = H r / ((r : ℂ) ^ 2) := by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
      dsimp [F_r, H]
      field_simp [hr0]
    rw [hF_eq, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    rw [div_le_iff₀ hr2_pos]
    calc ‖H r‖ ≤ (C_τ i * r) * r := hH_est
      _ = C_τ i * r ^ 2 := by ring
  -- O(r) bounds on w_r i r - w₀ i and boundedness of r * κ_r' r
  let w_r : Fin m → ℝ → ℂ := fun i r => (r : ℂ) * τ_r i r / y_r i r
  let w₀ : Fin m → ℂ := fun i => if y₀ i = 0 then 1 else 0
  let δ_denom : Fin m → ℝ := fun i => if y₀ i = 0 then ‖τ₀ i‖ / 2 else ‖y₀ i‖ / 2
  have hδ_denom_pos : ∀ i, 0 < δ_denom i := by
    intro i
    dsimp [δ_denom]
    split_ifs with hy0
    · exact half_pos (norm_pos_iff.mpr (hτ₀_ne i hy0))
    · exact half_pos (norm_pos_iff.mpr hy0)
  let C_w : Fin m → ℝ := fun i => (C_τ i + M_Y i) / δ_denom i
  have hCw_nn : ∀ i, 0 ≤ C_w i := fun i =>
    div_nonneg (add_nonneg (hC_τ_nn i) (hMY_pos i).le) (hδ_denom_pos i).le
  have hw_Or : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖w_r i r - w₀ i‖ ≤ C_w i * r := by
    intro i r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hyr_ne : y_r i r ≠ 0 := hreg_r₁ r hr i
    dsimp [w₀]
    split_ifs with hy0
    · have hw_eq : w_r i r - 1 = ((r : ℂ) ^ 2 * F_r i r) / y_r i r := by
        dsimp [w_r, F_r]
        rw [hy0, sub_zero]
        field_simp [hr0, hyr_ne]
      rw [hw_eq, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hy_low := hy_zero_low i hy0 r hr
      have hδ_eq : δ_denom i = ‖τ₀ i‖ / 2 := by dsimp [δ_denom]; simp [hy0]
      rw [← hδ_eq] at hy_low
      have hy_pos : 0 < ‖y_r i r‖ :=
        lt_of_lt_of_le (mul_pos (hδ_denom_pos i) hr.1) hy_low
      rw [div_le_iff₀ hy_pos]
      calc r ^ 2 * ‖F_r i r‖ ≤ r ^ 2 * C_τ i :=
            mul_le_mul_of_nonneg_left (hF_bdd i r hr) (sq_nonneg r)
        _ ≤ r ^ 2 * (C_τ i + M_Y i) :=
            mul_le_mul_of_nonneg_left (by linarith [hMY_pos i]) (sq_nonneg r)
        _ = (C_w i * r) * (δ_denom i * r) := by
            dsimp [C_w]
            field_simp [(hδ_denom_pos i).ne']
        _ ≤ (C_w i * r) * ‖y_r i r‖ :=
            mul_le_mul_of_nonneg_left hy_low (mul_nonneg (hCw_nn i) hr.1.le)
    · rw [sub_zero]
      dsimp [w_r]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hy_low := ((h_on_r₁ r hr).2.2.2.2 i).1 hy0
      have hδ_eq : δ_denom i = ‖y₀ i‖ / 2 := by dsimp [δ_denom]; simp [hy0]
      rw [← hδ_eq] at hy_low
      have hy_pos : 0 < ‖y_r i r‖ := lt_of_lt_of_le (hδ_denom_pos i) hy_low
      rw [div_le_iff₀ hy_pos]
      calc r * ‖τ_r i r‖ ≤ r * M_Y i :=
            mul_le_mul_of_nonneg_left ((h_on_r₁ r hr).2.2.1 i) hr.1.le
        _ ≤ r * (C_τ i + M_Y i) :=
            mul_le_mul_of_nonneg_left (by linarith [hC_τ_nn i]) hr.1.le
        _ = (C_w i * r) * δ_denom i := by
            dsimp [C_w]
            field_simp [(hδ_denom_pos i).ne']
        _ ≤ (C_w i * r) * ‖y_r i r‖ :=
            mul_le_mul_of_nonneg_left hy_low (mul_nonneg (hCw_nn i) hr.1.le)
  have hw_bdd : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖w_r i r‖ ≤ 1 + C_w i * r₁ := by
    intro i r hr
    have htri : ‖w_r i r‖ - ‖w₀ i‖ ≤ ‖w_r i r - w₀ i‖ := norm_sub_norm_le _ _
    have hw0_le : ‖w₀ i‖ ≤ 1 := by dsimp [w₀]; split_ifs <;> norm_num
    have h1 : ‖w_r i r - w₀ i‖ ≤ C_w i * r₁ :=
      (hw_Or i r hr).trans (mul_le_mul_of_nonneg_left hr.2 (hCw_nn i))
    linarith
  -- Bound on ‖(r : ℂ) * κ_r' r‖ from equation (5.4) (`rescaled_deriv_trace`)
  let C_term : Fin m → ℝ := fun i => (2 + C_w i * r₁ + C_w i) * M_Y i / δ_denom i
  have hC_term_nn : ∀ i, 0 ≤ C_term i := fun i =>
    div_nonneg
      (mul_nonneg (by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le, hCw_nn i]) (hMY_pos i).le)
      (hδ_denom_pos i).le
  let M_ξ : ℝ :=
    (M_k * (3 + ∑ i : Fin m, (1 + C_w i * r₁)) + ∑ i : Fin m, C_term i) / 3
  have hM_ξ_nn : 0 ≤ M_ξ := by
    dsimp [M_ξ]
    have h1 : 0 ≤ ∑ i : Fin m, (1 + C_w i * r₁) :=
      Finset.sum_nonneg fun i _ => by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le]
    have h2 : 0 ≤ ∑ i : Fin m, C_term i :=
      Finset.sum_nonneg fun i _ => hC_term_nn i
    exact div_nonneg (add_nonneg (mul_nonneg hM_k_pos.le (by linarith)) h2) (by norm_num)
  have hterm_i_est : ∀ (i : Fin m) (r : ℝ), r ∈ Ioc (0 : ℝ) r₁ →
      ‖(w_r i r - 1) * (ν_r i r / y_r i r)‖ ≤ C_term i := by
    intro i r hr
    rw [norm_mul, norm_div]
    by_cases hy0 : y₀ i = 0
    · have hw0_eq : w₀ i = 1 := by dsimp [w₀]; simp [hy0]
      have hw1 : ‖w_r i r - 1‖ ≤ C_w i * r := by rw [← hw0_eq]; exact hw_Or i r hr
      have hy_low := hy_zero_low i hy0 r hr
      have hδ_eq : δ_denom i = ‖τ₀ i‖ / 2 := by dsimp [δ_denom]; simp [hy0]
      rw [← hδ_eq] at hy_low
      have hquot : ‖ν_r i r‖ / ‖y_r i r‖ ≤ M_Y i / (δ_denom i * r) :=
        div_le_div₀ (hMY_pos i).le ((h_on_r₁ r hr).2.2.2.1 i)
          (mul_pos (hδ_denom_pos i) hr.1) hy_low
      have hprod1 : ‖w_r i r - 1‖ * (‖ν_r i r‖ / ‖y_r i r‖) ≤
          (C_w i * r) * (M_Y i / (δ_denom i * r)) :=
        mul_le_mul hw1 hquot (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (hCw_nn i) hr.1.le)
      have hcancel : (C_w i * r) * (M_Y i / (δ_denom i * r)) = C_w i * M_Y i / δ_denom i := by
        field_simp [hr.1.ne', (hδ_denom_pos i).ne']
      have hle_num : C_w i ≤ 2 + C_w i * r₁ + C_w i := by
        linarith [mul_nonneg (hCw_nn i) hr₁_pos.le]
      have hle_fin : C_w i * M_Y i / δ_denom i ≤ C_term i :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle_num (hMY_pos i).le)
          (hδ_denom_pos i).le
      exact (hprod1.trans_eq hcancel).trans hle_fin
    · have hw1 : ‖w_r i r - 1‖ ≤ 2 + C_w i * r₁ + C_w i := by
        have htri : ‖w_r i r - 1‖ ≤ ‖w_r i r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        rw [norm_one] at htri
        linarith [hw_bdd i r hr, hCw_nn i]
      have hy_low := ((h_on_r₁ r hr).2.2.2.2 i).1 hy0
      have hδ_eq : δ_denom i = ‖y₀ i‖ / 2 := by dsimp [δ_denom]; simp [hy0]
      rw [← hδ_eq] at hy_low
      have hquot : ‖ν_r i r‖ / ‖y_r i r‖ ≤ M_Y i / δ_denom i :=
        div_le_div₀ (hMY_pos i).le ((h_on_r₁ r hr).2.2.2.1 i) (hδ_denom_pos i) hy_low
      have hprod1 : ‖w_r i r - 1‖ * (‖ν_r i r‖ / ‖y_r i r‖) ≤
          (2 + C_w i * r₁ + C_w i) * (M_Y i / δ_denom i) :=
        mul_le_mul hw1 hquot (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith [mul_nonneg (hCw_nn i) hr₁_pos.le, hCw_nn i])
      simpa [C_term, mul_div_assoc] using hprod1
  have hξ_bdd : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖(r : ℂ) * κ_r' r‖ ≤ M_ξ := by
    intro r hr
    have hzU : z_r r ∈ U := radial_mem_disc he (hr₁_sub_Ioo r hr)
    have h54 := htrace.rescaled_deriv_trace Metric.isOpen_ball p hzU (hreg_r₁ r hr)
    have hzp : z_r r - p = e * (r : ℂ) := by dsimp [z_r]; ring
    have hw_match : ∀ i : Fin m, (z_r r - p) * ((X i).t (z_r r) / (X i).y (z_r r)) = w_r i r := by
      intro i; rw [hzp]; dsimp [w_r, τ_r, y_r]; ring
    have hmul_e := congr_arg (fun x => e * x) h54
    simp_rw [hw_match] at hmul_e
    rw [hzp] at hmul_e
    have hlhs : e * (3 * (e * (r : ℂ)) * deriv k (z_r r)) = 3 * ((r : ℂ) * κ_r' r) := by
      dsimp [κ_r']; ring
    have hrhs : e * (-k (z_r r) * (3 + ∑ i, w_r i r) -
        ∑ i, (w_r i r - 1) * ((X i).n (z_r r) / (X i).y (z_r r))) =
        -κ_r r * (3 + ∑ i, w_r i r) -
          ∑ i, (w_r i r - 1) * (ν_r i r / y_r i r) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · dsimp [κ_r]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [ν_r, y_r]; ring
    rw [hlhs, hrhs] at hmul_e
    have h3norm : 3 * ‖(r : ℂ) * κ_r' r‖ = ‖3 * ((r : ℂ) * κ_r' r)‖ := by
      rw [norm_mul]; norm_num
    have hsum_w : ‖3 + ∑ i : Fin m, w_r i r‖ ≤ 3 + ∑ i : Fin m, (1 + C_w i * r₁) := by
      have h1 : ‖(3 : ℂ) + ∑ i, w_r i r‖ ≤ ‖(3 : ℂ)‖ + ‖∑ i, w_r i r‖ := norm_add_le _ _
      have h3c : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      have h2 : ‖∑ i, w_r i r‖ ≤ ∑ i, (1 + C_w i * r₁) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hw_bdd i r hr)
      linarith
    have hsum_rhs : ‖∑ i : Fin m, (w_r i r - 1) * (ν_r i r / y_r i r)‖ ≤ ∑ i : Fin m, C_term i :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm_i_est i r hr)
    have htot3 : 3 * ‖(r : ℂ) * κ_r' r‖ ≤ 3 * M_ξ := by
      rw [h3norm, hmul_e]
      have htri : ‖-κ_r r * (3 + ∑ i, w_r i r) - ∑ i, (w_r i r - 1) * (ν_r i r / y_r i r)‖ ≤
          ‖κ_r r‖ * ‖3 + ∑ i, w_r i r‖ + ‖∑ i, (w_r i r - 1) * (ν_r i r / y_r i r)‖ := by
        simpa [norm_mul, norm_neg] using
          norm_sub_le (-κ_r r * (3 + ∑ i, w_r i r))
            (∑ i, (w_r i r - 1) * (ν_r i r / y_r i r))
      have hprod_k : ‖κ_r r‖ * ‖3 + ∑ i, w_r i r‖ ≤ M_k * (3 + ∑ i, (1 + C_w i * r₁)) :=
        mul_le_mul (h_on_r₁ r hr).1 hsum_w (norm_nonneg _) hM_k_pos.le
      dsimp [M_ξ]
      linarith
    linarith
  -- Rescaled Euler identity (5.6) along r ∈ (0, r₁]
  have heuler_scaled : ∀ r ∈ Ioc (0 : ℝ) r₁,
      2 * (r : ℂ) ^ 2 * κ_r'' r + ((∑ i, w_r i r) + 6) * (r : ℂ) * κ_r' r +
        (3 + 2 * (∑ i, w_r i r) - (∑ i, w_r i r ^ 2) + (r : ℂ) ^ 2 * κ_r r ^ 2 -
          (((m : ℂ) + 3) * c' - L') / 2 * (r : ℂ) ^ 2) * κ_r r =
      ∑ i, (w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) := by
    intro r hr
    have h56 : ComplexEulerAt c L k X p (z_r r) :=
      heuler r (hr₁_sub_Ioo r hr) (hreg_r₁ r hr)
    unfold ComplexEulerAt at h56
    dsimp only at h56
    have hzp : z_r r - p = e * (r : ℂ) := by dsimp [z_r]; ring
    have hw_match : ∀ i : Fin m, (z_r r - p) * ((X i).t (z_r r) / (X i).y (z_r r)) = w_r i r := by
      intro i; rw [hzp]; dsimp [w_r, τ_r, y_r]; ring
    have hmul_e := congr_arg (fun x => e * x) h56
    simp_rw [hw_match] at hmul_e
    rw [hzp] at hmul_e
    have hrhs : e * (∑ i, (w_r i r - 1) ^ 2 * ((X i).n (z_r r) / (X i).y (z_r r))) =
        ∑ i, (w_r i r - 1) ^ 2 * (ν_r i r / y_r i r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [ν_r, y_r]; ring
    rw [hrhs] at hmul_e
    have hlhs : e * (2 * (e * (r : ℂ)) ^ 2 * deriv (deriv k) (z_r r) +
        ((∑ i, w_r i r) + 6) * (e * (r : ℂ)) * deriv k (z_r r) +
        (3 + 2 * (∑ i, w_r i r) - (∑ i, w_r i r ^ 2) + (e * (r : ℂ)) ^ 2 * k (z_r r) ^ 2 -
          (((m : ℂ) + 3) * c - L) / 2 * (e * (r : ℂ)) ^ 2) * k (z_r r)) =
        2 * (r : ℂ) ^ 2 * κ_r'' r + ((∑ i, w_r i r) + 6) * (r : ℂ) * κ_r' r +
          (3 + 2 * (∑ i, w_r i r) - (∑ i, w_r i r ^ 2) + (r : ℂ) ^ 2 * κ_r r ^ 2 -
            (((m : ℂ) + 3) * c' - L') / 2 * (r : ℂ) ^ 2) * κ_r r := by
      dsimp [κ_r, κ_r', κ_r'', c', L']
      ring
    rwa [hlhs] at hmul_e
  obtain ⟨U_rad, U_rad', M_rad, hM_rad_nn, hU_rad_K, hd_U_rad, hode_U_rad, hbdd_U_rad⟩ :=
    exists_bb_trajectory_of_rescaled_euler c' L' hr₁_pos hM_k_pos hM_ξ_nn y₀ τ₀ ν₀
      M_Y C_τ δ_denom C_w C_term hMY_pos hC_τ_nn hδ_denom_pos hCw_nn hC_term_nn
      (fun i hy0 => by dsimp [δ_denom, y₀] at hy0 ⊢; simp [hy0])
      κ_r κ_r' κ_r'' y_r τ_r ν_r
      (fun r hr => hd_κ r (hr₁_sub_Ioo r hr))
      (fun r hr => hd_κ' r (hr₁_sub_Ioo r hr))
      (fun i r hr => hd_τ i r (hr₁_sub_Ioo r hr))
      (fun i r hr => hd_ν i r (hr₁_sub_Ioo r hr))
      (fun i r hr => hd_F i r (hr₁_sub_Ioo r hr))
      hreg_r₁
      (fun r hr => (h_on_r₁ r hr).1)
      (fun i r hr => (h_on_r₁ r hr).2.2.2.1 i)
      (fun i hy0 r hr => by
        have hδ_eq : δ_denom i = ‖y₀ i‖ / 2 := by dsimp [δ_denom, y₀] at hy0 ⊢; simp [hy0]
        rw [hδ_eq]; exact ((h_on_r₁ r hr).2.2.2.2 i).1 hy0)
      hy_Or hτ_Or hν_Or hF_bdd hw_Or hw_bdd hterm_i_est hξ_bdd heuler_scaled
  -- Compare with analytic Briot–Bouquet solution and conclude by uniqueness + Identity Theorem
  obtain ⟨U_hol, δ_hol, M_hol, hδ_hol, hM_hol, hU_ana, _, hU_hol_rad⟩ :=
    analytic_bb_radial_solution hBB c' L' y₀ τ₀ ν₀ hτ₀_ne
  let r₂ : ℝ := min r₁ δ_hol
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hδ_hol
  let M_both : ℝ := max M_rad M_hol
  have hM_both : 0 ≤ M_both := le_max_of_le_left hM_rad_nn
  obtain ⟨r₀, hr₀_pos, hr₀_le, hU_eq⟩ :=
    bb_radial_uniqueness c' L' y₀ τ₀ ν₀ hτ₀_ne hr₂_pos hM_both
      (fun r hr => hd_U_rad r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (fun r hr => (hU_hol_rad r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).1)
      (fun r hr => hode_U_rad r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      (fun r hr => (hU_hol_rad r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).2.1)
      (fun r hr => (hbdd_U_rad r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le))
      (fun r hr => (hU_hol_rad r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le))
  let g : ℂ → ℂ := fun z => bbProjK m (U_hol z)
  have hg_ana : AnalyticAt ℂ g 0 :=
    ((bbProjK m).analyticAt (U_hol 0)).comp hU_ana
  refine extendsAt_of_radial_analytic_eq he hR htrace.holo hg_ana hr₀_pos ?_
  intro r hr
  have hr₁_mem : r ∈ Ioc (0 : ℝ) r₁ :=
    ⟨hr.1, (hr.2.trans hr₀_le).trans (min_le_left _ _)⟩
  exact (hU_rad_K r hr₁_mem).symm.trans (congr_arg (bbProjK m) (hU_eq r hr))

/-- Section 5.4 holomorphic extension across `p` from `FullSystem` on
`Metric.ball (p + e * R) R` (`‖e‖ = 1`, `0 < R`), radial boundedness of `k` along `p + e * r`,
and limiting triples `(y_star, t_star, n_star)` as `r → 0+` with `y_star i = 0 → t_star i ≠ 0`. -/
theorem extendsAt_of_radial_bounded
    (hBB : BriotBouquetExistence)
    {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hk_bdd : ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖k (p + e * (r : ℂ))‖ ≤ M)
    (y_star t_star n_star : Fin m → ℂ)
    (hy : ∀ i, Tendsto (fun r : ℝ => (X i).y (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (y_star i)))
    (ht : ∀ i, Tendsto (fun r : ℝ => (X i).t (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (t_star i)))
    (hn : ∀ i, Tendsto (fun r : ℝ => (X i).n (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (n_star i)))
    (ht_ne : ∀ i, y_star i = 0 → t_star i ≠ 0) :
    ExtendsAt k (Metric.ball (p + e * (R : ℂ)) R) p :=
  extendsAt_of_radial_bounded_of_euler hBB he hR h.toTraceSystem
    (h.radialEulerIdentity he) hk_bdd y_star t_star n_star hy ht hn ht_ne

/-- Variant of `extendsAt_of_radial_bounded` accepting per-triple existential radial limits. -/
theorem extendsAt_of_exists_radial_limits
    (hBB : BriotBouquetExistence)
    {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hk_bdd : ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖k (p + e * (r : ℂ))‖ ≤ M)
    (hlim : ∀ i : Fin m, ∃ y₀ t₀ n₀ : ℂ,
      Tendsto (fun r : ℝ => (X i).y (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 y₀) ∧
      Tendsto (fun r : ℝ => (X i).t (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 t₀) ∧
      Tendsto (fun r : ℝ => (X i).n (p + e * (r : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 n₀) ∧
      (y₀ = 0 → t₀ ≠ 0)) :
    ExtendsAt k (Metric.ball (p + e * (R : ℂ)) R) p := by
  choose y_star t_star n_star hy ht hn ht_ne using hlim
  exact extendsAt_of_radial_bounded hBB he hR h hk_bdd y_star t_star n_star hy ht hn ht_ne

end Biharmonic
