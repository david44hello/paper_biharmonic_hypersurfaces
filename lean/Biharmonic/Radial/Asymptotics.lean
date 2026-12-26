-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Radial.Basic

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology Interval

namespace Biharmonic

/-!
## Section 5.1: Asymptotics of the triples, bilinear invariant, injectivity, and `(5.2)`
-/

/-- Auxiliary functions `(t ∓ i n) P^∓1 / 2` for a general radial linear solution. -/
abbrev solAlphaFun (P t n : ℝ → ℂ) (r : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (t r - Complex.I * n r) * (P r)⁻¹

abbrev solBetaFun (P t n : ℝ → ℂ) (r : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * (t r + Complex.I * n r) * P r

theorem hasDerivAt_solAlphaFun {m : ℕ} {c c' : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} {y t n : ℝ → ℂ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hsol : RadialLinearSol c' (radialK k p e) y t n (Ioo 0 (2 * R)))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (solAlphaFun (radialPhase k p e R) t n)
      (-(2 : ℂ)⁻¹ * c' * y r * (radialPhase k p e R r)⁻¹) r := by
  have hdt := hsol.dt r hr
  have hdn := hsol.dn r hr
  have hdp := hasDerivAt_inv_radialPhase hR he ht hr
  have hsub : HasDerivAt (fun u => (2 : ℂ)⁻¹ * (t u - Complex.I * n u))
      ((2 : ℂ)⁻¹ * ((radialK k p e r * n r - c' * y r) -
        Complex.I * (-radialK k p e r * t r))) r :=
    (hdt.sub (hdn.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  refine (hsub.mul hdp).congr_deriv ?_
  ring_nf
  rw [Complex.I_sq]
  ring

theorem hasDerivAt_solBetaFun {m : ℕ} {c c' : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} {y t n : ℝ → ℂ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hsol : RadialLinearSol c' (radialK k p e) y t n (Ioo 0 (2 * R)))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (solBetaFun (radialPhase k p e R) t n)
      (-(2 : ℂ)⁻¹ * c' * y r * radialPhase k p e R r) r := by
  have hdt := hsol.dt r hr
  have hdn := hsol.dn r hr
  have hdp := hasDerivAt_radialPhase hR he ht hr
  have hadd : HasDerivAt (fun u => (2 : ℂ)⁻¹ * (t u + Complex.I * n u))
      ((2 : ℂ)⁻¹ * ((radialK k p e r * n r - c' * y r) +
        Complex.I * (-radialK k p e r * t r))) r :=
    (hdt.add (hdn.const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  refine (hadd.mul hdp).congr_deriv ?_
  ring_nf
  rw [Complex.I_sq]
  ring

theorem sol_recover_t (P t n : ℝ → ℂ) (r : ℝ) (hP : P r ≠ 0) :
    t r = solAlphaFun P t n r * P r + solBetaFun P t n r * (P r)⁻¹ := by
  unfold solAlphaFun solBetaFun
  field_simp [hP]
  ring

theorem sol_recover_n (P t n : ℝ → ℂ) (r : ℝ) (hP : P r ≠ 0) :
    n r = Complex.I * (solAlphaFun P t n r * P r - solBetaFun P t n r * (P r)⁻¹) := by
  unfold solAlphaFun solBetaFun
  field_simp [hP]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem nhdsWithin_Ioo_right_neBot {ρ : ℝ} (hρ : 0 < ρ) : (𝓝[Ioo 0 ρ] ρ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (a := 0) (b := ρ) hρ.ne]
  exact ⟨hρ.le, le_rfl⟩

/-- Helper converting a `O(r^(1-η₀))` bound (with `η₀ = min η (1/2)`) to any `η > 0`. -/
theorem upgrade_one_sub_rpow_bound {g : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ η₀ : ℝ, 0 < η₀ → η₀ < 1 → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), g r ≤ C * r ^ (1 - η₀)) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), g r ≤ C * r ^ (1 - η) := by
  by_cases hlt : η < 1
  · exact hsmall η hη hlt
  · rcases hsmall (1 / 2) (by norm_num) (by norm_num) with ⟨C, hC, hev⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, Ioo_mem_nhdsGT ( zero_lt_one : (0 : ℝ) < 1 )] with r hr h1
    have hrpow : r ^ (1 - (1 / 2 : ℝ)) ≤ r ^ (1 - η) :=
      Real.rpow_le_rpow_of_exponent_ge h1.1 h1.2.le (by linarith)
    exact hr.trans (mul_le_mul_of_nonneg_left hrpow hC.le)

theorem RadialLinearSol.exists_limits {m : ℕ} {c c' : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} {y t n : ℝ → ℂ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hsol : RadialLinearSol c' (radialK k p e) y t n (Ioo 0 (2 * R))) :
    (∃ y₀ : ℂ, Tendsto y (𝓝[>] 0) (𝓝 y₀) ∧
      ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖y r - y₀‖ ≤ C * r ^ (1 - η)) ∧
    (∃ α₀ : ℂ, Tendsto (solAlphaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 α₀) ∧
      ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ‖solAlphaFun (radialPhase k p e R) t n r - α₀‖ ≤ C * r ^ (1 - η)) ∧
    (∃ β₀ : ℂ, Tendsto (solBetaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 β₀) ∧
      ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ‖solBetaFun (radialPhase k p e R) t n r - β₀‖ ≤ C * r ^ (1 - η)) := by
  have hy_small : ∀ η : ℝ, 0 < η → η < 1 →
      ∃ y₀ : ℂ, Tendsto y (𝓝[>] 0) (𝓝 y₀) ∧
        ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖y r - y₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη hη1
    rcases hsol.bound_rpow hR (tendsto_mul_norm_radialK hd) hη with ⟨C₁, hC₁, r₁, hr₁, hb⟩
    have hr₁_2R : r₁ ≤ 2 * R := by linarith [hr₁.2]
    rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₁.1 hC₁.le (by linarith : -1 < -η)
      (fun x hx => hsol.dy x ⟨hx.1, hx.2.trans_le hr₁_2R⟩)
      (fun x hx => (hb x hx).2.1) with ⟨y₀, hy₀, hby₀⟩
    refine ⟨y₀, hy₀, C₁ / (1 - η), div_pos hC₁ (by linarith), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₁.1] with r hr
    simpa [sub_eq_add_neg, add_comm] using hby₀ r hr
  rcases hy_small (1 / 2) (by norm_num) (by norm_num) with ⟨y₀, hy₀, _⟩
  have hy_all : ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖y r - y₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη
    refine upgrade_one_sub_rpow_bound hη fun η₀ hη₀ hη₀1 => ?_
    rcases hy_small η₀ hη₀ hη₀1 with ⟨y₀', hy₀', C, hC, hev⟩
    rw [tendsto_nhds_unique hy₀' hy₀] at hev
    exact ⟨C, hC, hev⟩
  have hα_small : ∀ η : ℝ, 0 < η → η < 1 →
      ∃ α₀ : ℂ, Tendsto (solAlphaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 α₀) ∧
        ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ‖solAlphaFun (radialPhase k p e R) t n r - α₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη hη1
    have hη2 : 0 < η / 2 := half_pos hη
    rcases hsol.bound_rpow hR (tendsto_mul_norm_radialK hd) hη2 with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩
    rcases norm_radialPhase_bound hR he ht hd hη2 with ⟨C₂, hC₂, hev₂⟩
    rcases exists_Ioo_of_eventually_nhdsGT hev₂ with ⟨δ, hδ, hb₂⟩
    set r₂ := min r₁ δ
    have hr₂pos : 0 < r₂ := lt_min hr₁.1 hδ
    have hr₂_2R : r₂ ≤ 2 * R := (min_le_left _ _).trans (by linarith [hr₁.2])
    set C₃ := (2 : ℝ)⁻¹ * (‖c'‖ + 1) * C₁ * C₂
    have hC₃pos : 0 < C₃ := by positivity
    rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₂pos hC₃pos.le (by linarith : -1 < -η)
      (fun x hx => hasDerivAt_solAlphaFun hR he ht hsol ⟨hx.1, hx.2.trans_le hr₂_2R⟩)
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        have hx1 : x ∈ Ioo 0 r₁ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
        have hx2 : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
        have hrpow : x ^ (-(η / 2)) * x ^ (-(η / 2)) = x ^ (-η) := by
          rw [← Real.rpow_add hx.1]; ring_nf
        have hnorm2 : ‖-(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        calc
          ‖-(2 : ℂ)⁻¹ * c' * y x * (radialPhase k p e R x)⁻¹‖
            = (2 : ℝ)⁻¹ * ‖c'‖ * ‖y x‖ * ‖(radialPhase k p e R x)⁻¹‖ := by
              rw [norm_mul, norm_mul, norm_mul, hnorm2]
          _ ≤ (2 : ℝ)⁻¹ * (‖c'‖ + 1) * (C₁ * x ^ (-(η / 2))) * (C₂ * x ^ (-(η / 2))) := by
              have h1 : (2 : ℝ)⁻¹ * ‖c'‖ ≤ (2 : ℝ)⁻¹ * (‖c'‖ + 1) := by linarith
              have h2 := mul_le_mul h1 (hb₁ x hx1).1 (norm_nonneg _) (by positivity)
              exact mul_le_mul h2 (hb₂ x hx2).2 (norm_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg hC₁.le (Real.rpow_nonneg hx0.le _)))
          _ = C₃ * x ^ (-η) := by
              dsimp [C₃]
              calc
                2⁻¹ * (‖c'‖ + 1) * (C₁ * x ^ (-(η / 2))) * (C₂ * x ^ (-(η / 2)))
                  = 2⁻¹ * (‖c'‖ + 1) * C₁ * C₂ * (x ^ (-(η / 2)) * x ^ (-(η / 2))) := by ring
                _ = 2⁻¹ * (‖c'‖ + 1) * C₁ * C₂ * x ^ (-η) := by rw [hrpow]) with ⟨α₀, hα₀, hbα₀⟩
    refine ⟨α₀, hα₀, C₃ / (1 - η), div_pos hC₃pos (by linarith), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₂pos] with r hr
    simpa [sub_eq_add_neg, add_comm] using hbα₀ r hr
  rcases hα_small (1 / 2) (by norm_num) (by norm_num) with ⟨α₀, hα₀, _⟩
  have hα_all : ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖solAlphaFun (radialPhase k p e R) t n r - α₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη
    refine upgrade_one_sub_rpow_bound hη fun η₀ hη₀ hη₀1 => ?_
    rcases hα_small η₀ hη₀ hη₀1 with ⟨α₀', hα₀', C, hC, hev⟩
    rw [tendsto_nhds_unique hα₀' hα₀] at hev
    exact ⟨C, hC, hev⟩
  have hβ_small : ∀ η : ℝ, 0 < η → η < 1 →
      ∃ β₀ : ℂ, Tendsto (solBetaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 β₀) ∧
        ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ‖solBetaFun (radialPhase k p e R) t n r - β₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη hη1
    have hη2 : 0 < η / 2 := half_pos hη
    rcases hsol.bound_rpow hR (tendsto_mul_norm_radialK hd) hη2 with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩
    rcases norm_radialPhase_bound hR he ht hd hη2 with ⟨C₂, hC₂, hev₂⟩
    rcases exists_Ioo_of_eventually_nhdsGT hev₂ with ⟨δ, hδ, hb₂⟩
    set r₂ := min r₁ δ
    have hr₂pos : 0 < r₂ := lt_min hr₁.1 hδ
    have hr₂_2R : r₂ ≤ 2 * R := (min_le_left _ _).trans (by linarith [hr₁.2])
    set C₃ := (2 : ℝ)⁻¹ * (‖c'‖ + 1) * C₁ * C₂
    have hC₃pos : 0 < C₃ := by positivity
    rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₂pos hC₃pos.le (by linarith : -1 < -η)
      (fun x hx => hasDerivAt_solBetaFun hR he ht hsol ⟨hx.1, hx.2.trans_le hr₂_2R⟩)
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        have hx1 : x ∈ Ioo 0 r₁ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
        have hx2 : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
        have hrpow : x ^ (-(η / 2)) * x ^ (-(η / 2)) = x ^ (-η) := by
          rw [← Real.rpow_add hx.1]; ring_nf
        have hnorm2 : ‖-(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
        calc
          ‖-(2 : ℂ)⁻¹ * c' * y x * radialPhase k p e R x‖
            = (2 : ℝ)⁻¹ * ‖c'‖ * ‖y x‖ * ‖radialPhase k p e R x‖ := by
              rw [norm_mul, norm_mul, norm_mul, hnorm2]
          _ ≤ (2 : ℝ)⁻¹ * (‖c'‖ + 1) * (C₁ * x ^ (-(η / 2))) * (C₂ * x ^ (-(η / 2))) := by
              have h1 : (2 : ℝ)⁻¹ * ‖c'‖ ≤ (2 : ℝ)⁻¹ * (‖c'‖ + 1) := by linarith
              have h2 := mul_le_mul h1 (hb₁ x hx1).1 (norm_nonneg _) (by positivity)
              exact mul_le_mul h2 (hb₂ x hx2).1 (norm_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg hC₁.le (Real.rpow_nonneg hx0.le _)))
          _ = C₃ * x ^ (-η) := by
              dsimp [C₃]
              calc
                2⁻¹ * (‖c'‖ + 1) * (C₁ * x ^ (-(η / 2))) * (C₂ * x ^ (-(η / 2)))
                  = 2⁻¹ * (‖c'‖ + 1) * C₁ * C₂ * (x ^ (-(η / 2)) * x ^ (-(η / 2))) := by ring
                _ = 2⁻¹ * (‖c'‖ + 1) * C₁ * C₂ * x ^ (-η) := by rw [hrpow]) with ⟨β₀, hβ₀, hbβ₀⟩
    refine ⟨β₀, hβ₀, C₃ / (1 - η), div_pos hC₃pos (by linarith), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₂pos] with r hr
    simpa [sub_eq_add_neg, add_comm] using hbβ₀ r hr
  rcases hβ_small (1 / 2) (by norm_num) (by norm_num) with ⟨β₀, hβ₀, _⟩
  have hβ_all : ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖solBetaFun (radialPhase k p e R) t n r - β₀‖ ≤ C * r ^ (1 - η) := by
    intro η hη
    refine upgrade_one_sub_rpow_bound hη fun η₀ hη₀ hη₀1 => ?_
    rcases hβ_small η₀ hη₀ hη₀1 with ⟨β₀', hβ₀', C, hC, hev⟩
    rw [tendsto_nhds_unique hβ₀' hβ₀] at hev
    exact ⟨C, hC, hev⟩
  exact ⟨⟨y₀, hy₀, hy_all⟩, ⟨α₀, hα₀, hα_all⟩, ⟨β₀, hβ₀, hβ_all⟩⟩

/-!
## Specialization to `(radialY, radialT, radialN)`
-/

theorem tendsto_radialY {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).1 with ⟨y₀, hy₀, _⟩
  rw [radialYStar, hy₀.limUnder_eq]
  exact hy₀

theorem norm_radialY_sub_radialYStar_bound {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r - radialYStar X p e i‖ ≤ C * r ^ (1 - η) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).1 with ⟨y₀, hy₀, hb⟩
  have heq : y₀ = radialYStar X p e i := hy₀.limUnder_eq.symm
  rw [← heq]
  exact hb η hη

theorem mem_radialJ_iff_tendsto_zero {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} :
    i ∈ radialJ X p e ↔ Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 0) := by
  rw [mem_radialJ]
  constructor
  · intro h0
    simpa [h0] using tendsto_radialY hR he ht hd i
  · intro h0
    exact tendsto_nhds_unique (tendsto_radialY hR he ht hd i) h0

theorem tendsto_radialAlpha {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (i : Fin m) :
    Tendsto (radialAlphaFun k X p e R i) (𝓝[>] 0) (𝓝 (radialAlpha k X p e R i)) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).2.1 with
    ⟨α₀, hα₀, _⟩
  change Tendsto (solAlphaFun (radialPhase k p e R) (radialT X p e i) (radialN X p e i))
    (𝓝[>] 0) (𝓝 (radialAlpha k X p e R i))
  rw [radialAlpha]
  change Tendsto _ _ (𝓝 (limUnder (𝓝[>] 0)
    (solAlphaFun (radialPhase k p e R) (radialT X p e i) (radialN X p e i))))
  rw [hα₀.limUnder_eq]
  exact hα₀

theorem norm_radialAlphaFun_sub_bound {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialAlphaFun k X p e R i r - radialAlpha k X p e R i‖ ≤ C * r ^ (1 - η) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).2.1 with
    ⟨α₀, hα₀, hb⟩
  have heq : α₀ = radialAlpha k X p e R i :=
    tendsto_nhds_unique hα₀ (tendsto_radialAlpha hR he ht hd i)
  rw [← heq]
  exact hb η hη

theorem tendsto_radialBeta {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (i : Fin m) :
    Tendsto (radialBetaFun k X p e R i) (𝓝[>] 0) (𝓝 (radialBeta k X p e R i)) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).2.2 with
    ⟨β₀, hβ₀, _⟩
  change Tendsto (solBetaFun (radialPhase k p e R) (radialT X p e i) (radialN X p e i))
    (𝓝[>] 0) (𝓝 (radialBeta k X p e R i))
  rw [radialBeta]
  change Tendsto _ _ (𝓝 (limUnder (𝓝[>] 0)
    (solBetaFun (radialPhase k p e R) (radialT X p e i) (radialN X p e i))))
  rw [hβ₀.limUnder_eq]
  exact hβ₀

theorem norm_radialBetaFun_sub_bound {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialBetaFun k X p e R i r - radialBeta k X p e R i‖ ≤ C * r ^ (1 - η) := by
  rcases ((radialLinearSol_of_traceSystem he ht i).exists_limits hR he ht hd).2.2 with
    ⟨β₀, hβ₀, hb⟩
  have heq : β₀ = radialBeta k X p e R i :=
    tendsto_nhds_unique hβ₀ (tendsto_radialBeta hR he ht hd i)
  rw [← heq]
  exact hb η hη

/-!
## Bilinear invariant `(2.10)` and injectivity of `triple ↦ (y*, α, β)`
-/

theorem radial_bilinear_invariant {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (i j : Fin m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    e ^ 2 * c * radialY X p e i r * radialY X p e j r +
        radialT X p e i r * radialT X p e j r +
        radialN X p e i r * radialN X p e j r =
      e ^ 2 * c * radialYStar X p e i * radialYStar X p e j +
        2 * (radialAlpha k X p e R i * radialBeta k X p e R j +
          radialBeta k X p e R i * radialAlpha k X p e R j) := by
  set Q : ℝ → ℂ := fun s =>
    e ^ 2 * c * radialY X p e i s * radialY X p e j s +
      radialT X p e i s * radialT X p e j s +
      radialN X p e i s * radialN X p e j s
  have hQderiv : ∀ s ∈ Ioo (0 : ℝ) (2 * R), HasDerivAt Q 0 s := by
    intro s hs
    have hdyi := hasDerivAt_radialY he ht i hs
    have hdyj := hasDerivAt_radialY he ht j hs
    have hdti := hasDerivAt_radialT he ht i hs
    have hdtj := hasDerivAt_radialT he ht j hs
    have hdni := hasDerivAt_radialN he ht i hs
    have hdnj := hasDerivAt_radialN he ht j hs
    have h1 := (hdyi.mul hdyj).const_mul (e ^ 2 * c)
    have h2 := hdti.mul hdtj
    have h3 := hdni.mul hdnj
    have hsum := (h1.add h2).add h3
    have hQeq : Q = (fun u =>
        (e ^ 2 * c) * (radialY X p e i u * radialY X p e j u) +
        radialT X p e i u * radialT X p e j u +
        radialN X p e i u * radialN X p e j u) := by
      ext u; dsimp [Q]; ring
    rw [hQeq]
    refine hsum.congr_deriv ?_
    ring
  have hQid : ∀ s : ℝ, Q s =
      e ^ 2 * c * radialY X p e i s * radialY X p e j s +
        2 * (radialAlphaFun k X p e R i s * radialBetaFun k X p e R j s +
          radialBetaFun k X p e R i s * radialAlphaFun k X p e R j s) := by
    intro s
    have hp := radialPhase_ne_zero k p e R s
    dsimp [Q, radialAlphaFun, radialBetaFun]
    field_simp [hp]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hQtend : Tendsto Q (𝓝[>] 0)
      (𝓝 (e ^ 2 * c * radialYStar X p e i * radialYStar X p e j +
        2 * (radialAlpha k X p e R i * radialBeta k X p e R j +
          radialBeta k X p e R i * radialAlpha k X p e R j))) := by
    have h1 := ((tendsto_radialY hR he ht hd i).const_mul (e ^ 2 * c)).mul
      (tendsto_radialY hR he ht hd j)
    have h2 := ((tendsto_radialAlpha hR he ht hd i).mul (tendsto_radialBeta hR he ht hd j)).add
      ((tendsto_radialBeta hR he ht hd i).mul (tendsto_radialAlpha hR he ht hd j))
    have h3 := h1.add (h2.const_mul 2)
    exact h3.congr fun s => (hQid s).symm
  have hQconst : Tendsto Q (𝓝[>] 0) (𝓝 (Q r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [hR] : (0 : ℝ) < 2 * R)] with s hs
    exact eq_const_of_hasDerivAt_zero hQderiv hr ⟨hs.1, hs.2⟩
  exact tendsto_nhds_unique hQconst hQtend

/-- Contraction bootstrap showing injectivity of `triple ↦ (y*, α, β)` near `0⁺`. -/
theorem RadialLinearSol.eq_zero_of_limits_zero {m : ℕ} {c c' : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R : ℝ} {y t n : ℝ → ℂ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hsol : RadialLinearSol c' (radialK k p e) y t n (Ioo 0 (2 * R)))
    (hy0 : Tendsto y (𝓝[>] 0) (𝓝 0))
    (hα0 : Tendsto (solAlphaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 0))
    (hβ0 : Tendsto (solBetaFun (radialPhase k p e R) t n) (𝓝[>] 0) (𝓝 0)) :
    ∀ r ∈ Ioo (0 : ℝ) (2 * R), y r = 0 ∧ t r = 0 ∧ n r = 0 := by
  rcases norm_radialPhase_div_le hR he ht hd (by norm_num : (0 : ℝ) < 1 / 4) with
    ⟨r₁, hr₁, hPdiv⟩
  rcases (hsol.exists_limits hR he ht hd).1 with ⟨yL, hyL, hby⟩
  rw [tendsto_nhds_unique hyL hy0] at hby
  simp only [sub_zero] at hby
  rcases hby (1 / 2) (by norm_num) with ⟨M₀, hM₀pos, hevM₀⟩
  rcases exists_Ioo_of_eventually_nhdsGT hevM₀ with ⟨δ₀, hδ₀, hbM₀⟩
  set r₂ := min (min (r₁ / 2) (δ₀ / 2)) (1 / (2 * Real.sqrt (‖c'‖ + 1)))
  have hr₂pos : 0 < r₂ :=
    lt_min (lt_min (half_pos hr₁.1) (half_pos hδ₀))
      (div_pos one_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  have hr₂_le_r₁ : r₂ ≤ r₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hr₁.1).le
  have hr₂_lt_2R : r₂ < 2 * R := lt_of_le_of_lt hr₂_le_r₁ (hr₁.2.trans (by linarith))
  have hr₂_small : (8 / 25 : ℝ) * ‖c'‖ * r₂ ^ 2 ≤ 1 / 2 := by
    have hle : r₂ ≤ 1 / (2 * Real.sqrt (‖c'‖ + 1)) := min_le_right _ _
    have hsq : r₂ ^ 2 ≤ 1 / (4 * (‖c'‖ + 1)) := by
      have h1 : r₂ ^ 2 ≤ (1 / (2 * Real.sqrt (‖c'‖ + 1))) ^ 2 :=
        sq_le_sq' (by linarith) hle
      have h2 : (1 / (2 * Real.sqrt (‖c'‖ + 1))) ^ 2 = 1 / (4 * (‖c'‖ + 1)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      exact h2 ▸ h1
    have hc_le : ‖c'‖ * r₂ ^ 2 ≤ 1 / 4 := by
      have hpos : 0 < 4 * (‖c'‖ + 1) := by positivity
      calc
        ‖c'‖ * r₂ ^ 2 ≤ ‖c'‖ * (1 / (4 * (‖c'‖ + 1))) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = ‖c'‖ / (4 * (‖c'‖ + 1)) := by ring
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hpos (by positivity)]
          linarith
    linarith
  have hstep : ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ Ioo (0 : ℝ) r₂, ‖y u‖ ≤ M * u ^ (1 / 2 : ℝ)) →
      (∀ u ∈ Ioo (0 : ℝ) r₂,
        ‖t u‖ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * u ^ (3 / 2 : ℝ) ∧
        ‖n u‖ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * u ^ (3 / 2 : ℝ) ∧
        ‖y u‖ ≤ (M / 2) * u ^ (1 / 2 : ℝ)) := by
    intro M hM hyM
    have hAB : ∀ ρ ∈ Ioo (0 : ℝ) r₂,
        ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ‖ ≤
          (2 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) ∧
        ‖solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖ ≤
          (2 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hρ_2R : ρ ≤ 2 * R := hρ.2.le.trans hr₂_lt_2R.le
      set Cρ := (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ)
      have hCρ0 : 0 ≤ Cρ :=
        mul_nonneg (mul_nonneg (by positivity) hM) (Real.rpow_nonneg hρ0.le _)
      have hα_lim : Tendsto (fun u =>
          solAlphaFun (radialPhase k p e R) t n u * radialPhase k p e R ρ) (𝓝[>] 0) (𝓝 0) := by
        simpa using hα0.mul_const (radialPhase k p e R ρ)
      rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hρ.1 hCρ0 (by norm_num : (-1 : ℝ) < 1 / 4)
        (fun u hu => (hasDerivAt_solAlphaFun hR he ht hsol ⟨hu.1, hu.2.trans_le hρ_2R⟩).mul_const
          (radialPhase k p e R ρ))
        (fun u hu => by
          have hdiv := (hPdiv hu.1 hu.2.le (hρ.2.le.trans hr₂_le_r₁)).2
          have hyu := hyM u ⟨hu.1, hu.2.trans hρ.2⟩
          have hrpow_div : (ρ / u) ^ (1 / 4 : ℝ) = ρ ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hρ.1.le (inv_nonneg.mpr hu.1.le),
              Real.inv_rpow hu.1.le, Real.rpow_neg hu.1.le]
          have hrpow_add : u ^ (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) = u ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hu.1]; norm_num
          have hnorm2 : ‖-(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
          have heq_p : (radialPhase k p e R u)⁻¹ * radialPhase k p e R ρ =
              radialPhase k p e R ρ / radialPhase k p e R u := by ring
          calc
            ‖-(2 : ℂ)⁻¹ * c' * y u * (radialPhase k p e R u)⁻¹ * radialPhase k p e R ρ‖
              = (1 / 2 : ℝ) * ‖c'‖ * ‖y u‖ * ‖radialPhase k p e R ρ / radialPhase k p e R u‖ := by
                rw [mul_assoc (-(2 : ℂ)⁻¹ * c' * y u), heq_p, norm_mul, norm_mul, norm_mul, hnorm2]
            _ ≤ (1 / 2 : ℝ) * ‖c'‖ * (M * u ^ (1 / 2 : ℝ)) * (ρ / u) ^ (1 / 4 : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hyu
                  (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖c'‖)
                exact mul_le_mul h1 hdiv (norm_nonneg _)
                  (mul_nonneg (by positivity) (mul_nonneg hM (Real.rpow_nonneg hu.1.le _)))
            _ = Cρ * u ^ (1 / 4 : ℝ) := by
                dsimp [Cρ]
                rw [hrpow_div]
                calc
                  (1 / 2 : ℝ) * ‖c'‖ * (M * u ^ (1 / 2 : ℝ)) *
                      (ρ ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)))
                    = (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ) *
                        (u ^ (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
                  _ = (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
                        rw [hrpow_add])
        with ⟨Lα, hLα, hbLα⟩
      rw [tendsto_nhds_unique hLα hα_lim] at hbLα
      -- Evaluate `hbLα` by continuity from `u < ρ` as `u → ρ⁻`:
      have hcontα : ContinuousWithinAt (fun u =>
          ‖solAlphaFun (radialPhase k p e R) t n u * radialPhase k p e R ρ‖) (Ioo 0 ρ) ρ := by
        have h1 := (hasDerivAt_solAlphaFun hR he ht hsol ⟨hρ.1, hρ.2.trans hr₂_lt_2R⟩).continuousAt
        exact ((h1.mul continuousAt_const).norm).continuousWithinAt
      have hcontR : ContinuousWithinAt (fun u : ℝ =>
          (Cρ / ((1 / 4 : ℝ) + 1)) * u ^ ((1 / 4 : ℝ) + 1)) (Ioo 0 ρ) ρ :=
        (continuousAt_const.mul (Real.continuousAt_rpow_const ρ _ (Or.inl hρ.1.ne'))).continuousWithinAt
      have hnebot : (𝓝[Ioo 0 ρ] ρ).NeBot := nhdsWithin_Ioo_right_neBot hρ.1
      have hleα : ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ‖ ≤
          (Cρ / ((1 / 4 : ℝ) + 1)) * ρ ^ ((1 / 4 : ℝ) + 1) := by
        refine le_of_tendsto_of_tendsto hcontα.tendsto hcontR.tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simpa using hbLα u hu
      have hsimpα : (Cρ / ((1 / 4 : ℝ) + 1)) * ρ ^ ((1 / 4 : ℝ) + 1) =
          (2 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by
        dsimp [Cρ]
        have hrpow : ρ ^ (1 / 4 : ℝ) * ρ ^ ((1 / 4 : ℝ) + 1) = ρ ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hρ.1]; norm_num
        calc
          (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ) / ((1 / 4 : ℝ) + 1) * ρ ^ ((1 / 4 : ℝ) + 1)
            = (2 / 5 : ℝ) * ‖c'‖ * M * (ρ ^ (1 / 4 : ℝ) * ρ ^ ((1 / 4 : ℝ) + 1)) := by ring
          _ = (2 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by rw [hrpow]
      -- Symmetric estimate for `solBetaFun`:
      have hβ_lim : Tendsto (fun u =>
          solBetaFun (radialPhase k p e R) t n u * (radialPhase k p e R ρ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        simpa using hβ0.mul_const (radialPhase k p e R ρ)⁻¹
      rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hρ.1 hCρ0 (by norm_num : (-1 : ℝ) < 1 / 4)
        (fun u hu => (hasDerivAt_solBetaFun hR he ht hsol ⟨hu.1, hu.2.trans_le hρ_2R⟩).mul_const
          (radialPhase k p e R ρ)⁻¹)
        (fun u hu => by
          have hdiv := (hPdiv hu.1 hu.2.le (hρ.2.le.trans hr₂_le_r₁)).1
          have hyu := hyM u ⟨hu.1, hu.2.trans hρ.2⟩
          have hrpow_div : (ρ / u) ^ (1 / 4 : ℝ) = ρ ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hρ.1.le (inv_nonneg.mpr hu.1.le),
              Real.inv_rpow hu.1.le, Real.rpow_neg hu.1.le]
          have hrpow_add : u ^ (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ)) = u ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hu.1]; norm_num
          have hnorm2 : ‖-(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
          have heq_p : radialPhase k p e R u * (radialPhase k p e R ρ)⁻¹ =
              radialPhase k p e R u / radialPhase k p e R ρ := by ring
          calc
            ‖-(2 : ℂ)⁻¹ * c' * y u * radialPhase k p e R u * (radialPhase k p e R ρ)⁻¹‖
              = (1 / 2 : ℝ) * ‖c'‖ * ‖y u‖ * ‖radialPhase k p e R u / radialPhase k p e R ρ‖ := by
                rw [mul_assoc (-(2 : ℂ)⁻¹ * c' * y u), heq_p, norm_mul, norm_mul, norm_mul, hnorm2]
            _ ≤ (1 / 2 : ℝ) * ‖c'‖ * (M * u ^ (1 / 2 : ℝ)) * (ρ / u) ^ (1 / 4 : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hyu
                  (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖c'‖)
                exact mul_le_mul h1 hdiv (norm_nonneg _)
                  (mul_nonneg (by positivity) (mul_nonneg hM (Real.rpow_nonneg hu.1.le _)))
            _ = Cρ * u ^ (1 / 4 : ℝ) := by
                dsimp [Cρ]
                rw [hrpow_div]
                calc
                  (1 / 2 : ℝ) * ‖c'‖ * (M * u ^ (1 / 2 : ℝ)) *
                      (ρ ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)))
                    = (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ) *
                        (u ^ (1 / 2 : ℝ) * u ^ (-(1 / 4 : ℝ))) := by ring
                  _ = (1 / 2 : ℝ) * ‖c'‖ * M * ρ ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
                        rw [hrpow_add])
        with ⟨Lβ, hLβ, hbLβ⟩
      rw [tendsto_nhds_unique hLβ hβ_lim] at hbLβ
      have hcontβ : ContinuousWithinAt (fun u =>
          ‖solBetaFun (radialPhase k p e R) t n u * (radialPhase k p e R ρ)⁻¹‖) (Ioo 0 ρ) ρ := by
        have h1 := (hasDerivAt_solBetaFun hR he ht hsol ⟨hρ.1, hρ.2.trans hr₂_lt_2R⟩).continuousAt
        exact ((h1.mul continuousAt_const).norm).continuousWithinAt
      have hleβ : ‖solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖ ≤
          (Cρ / ((1 / 4 : ℝ) + 1)) * ρ ^ ((1 / 4 : ℝ) + 1) := by
        refine le_of_tendsto_of_tendsto hcontβ.tendsto hcontR.tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simpa using hbLβ u hu
      exact ⟨hsimpα ▸ hleα, hsimpα ▸ hleβ⟩
    have htn : ∀ ρ ∈ Ioo (0 : ℝ) r₂,
        ‖t ρ‖ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) ∧
        ‖n ρ‖ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by
      intro ρ hρ
      have hp := radialPhase_ne_zero k p e R ρ
      have hb := hAB ρ hρ
      constructor
      · rw [sol_recover_t (radialPhase k p e R) t n ρ hp]
        calc
          ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ +
              solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖
            ≤ ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ‖ +
              ‖solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖ :=
            norm_add_le _ _
          _ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by linarith [hb.1, hb.2]
      · rw [sol_recover_n (radialPhase k p e R) t n ρ hp, norm_mul, Complex.norm_I, one_mul]
        calc
          ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ -
              solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖
            ≤ ‖solAlphaFun (radialPhase k p e R) t n ρ * radialPhase k p e R ρ‖ +
              ‖solBetaFun (radialPhase k p e R) t n ρ * (radialPhase k p e R ρ)⁻¹‖ :=
            norm_sub_le _ _
          _ ≤ (4 / 5 : ℝ) * ‖c'‖ * M * ρ ^ (3 / 2 : ℝ) := by linarith [hb.1, hb.2]
    rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₂pos
      (by positivity : 0 ≤ (4 / 5 : ℝ) * ‖c'‖ * M) (by norm_num : (-1 : ℝ) < 3 / 2)
      (fun u hu => hsol.dy u ⟨hu.1, hu.2.trans hr₂_lt_2R⟩)
      (fun u hu => (htn u hu).1) with ⟨Ly, hLy, hbLy⟩
    rw [tendsto_nhds_unique hLy hy0] at hbLy
    intro u hu
    refine ⟨(htn u hu).1, (htn u hu).2, ?_⟩
    have hbu := hbLy u hu
    rw [sub_zero] at hbu
    have hrpow : u ^ ((3 / 2 : ℝ) + 1) = u ^ 2 * u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hu.1]; norm_num
    have hu_sq : u ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith [hu.1, hu.2]) hu.2.le
    calc
      ‖y u‖ ≤ ((4 / 5 : ℝ) * ‖c'‖ * M / ((3 / 2 : ℝ) + 1)) * u ^ ((3 / 2 : ℝ) + 1) := hbu
      _ = ((8 / 25 : ℝ) * ‖c'‖ * u ^ 2) * M * u ^ (1 / 2 : ℝ) := by
          rw [hrpow]; ring
      _ ≤ ((8 / 25 : ℝ) * ‖c'‖ * r₂ ^ 2) * M * u ^ (1 / 2 : ℝ) := by
          have h1 : (8 / 25 : ℝ) * ‖c'‖ * u ^ 2 ≤ (8 / 25 : ℝ) * ‖c'‖ * r₂ ^ 2 :=
            mul_le_mul_of_nonneg_left hu_sq (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hM) (Real.rpow_nonneg hu.1.le _)
      _ ≤ (M / 2) * u ^ (1 / 2 : ℝ) := by
          have h2 : ((8 / 25 : ℝ) * ‖c'‖ * r₂ ^ 2) * M ≤ M / 2 := by
            have := mul_le_mul_of_nonneg_right hr₂_small hM
            linarith
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu.1.le _)
  have hind : ∀ j : ℕ, ∀ u ∈ Ioo (0 : ℝ) r₂, ‖y u‖ ≤ (M₀ / 2 ^ j) * u ^ (1 / 2 : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro u hu
      have huδ : u ∈ Ioo (0 : ℝ) δ₀ :=
        ⟨hu.1, lt_of_lt_of_le hu.2 (((min_le_left _ _).trans (min_le_right _ _)).trans
          (half_lt_self hδ₀).le)⟩
      have h0 := hbM₀ u huδ
      norm_num at h0 ⊢
      exact h0
    | succ j ih =>
      intro u hu
      have h1 := (hstep (M₀ / 2 ^ j) (by positivity) ih u hu).2.2
      convert h1 using 2
      ring
  have hy_zero : ∀ u ∈ Ioo (0 : ℝ) r₂, y u = 0 := by
    intro u hu
    apply norm_eq_zero.mp
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun j : ℕ => (M₀ / 2 ^ j) * u ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul := (hpow.const_mul M₀).mul_const (u ^ (1 / 2 : ℝ))
      have hmul0 : Tendsto (fun j : ℕ => (M₀ * ((1 / 2 : ℝ) ^ j)) * u ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        simpa using hmul
      exact hmul0.congr fun j => by rw [one_div, inv_pow, div_eq_mul_inv]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun j => hind j u hu)
  have hr₀ : r₂ / 2 ∈ Ioo (0 : ℝ) r₂ := ⟨half_pos hr₂pos, half_lt_self hr₂pos⟩
  have h0_step := hstep 0 le_rfl (fun u hu => by simp [hy_zero u hu]) (r₂ / 2) hr₀
  have ht0 : t (r₂ / 2) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h0_step.1) (norm_nonneg _))
  have hn0 : n (r₂ / 2) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h0_step.2.1) (norm_nonneg _))
  exact hsol.eq_zero_of_eq_zero_at (continuousOn_radialK he ht)
    ⟨hr₀.1, hr₀.2.trans hr₂_lt_2R⟩ (hy_zero (r₂ / 2) hr₀) ht0 hn0

theorem radialAlpha_or_radialBeta_ne_zero {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    radialAlpha k X p e R i ≠ 0 ∨ radialBeta k X p e R i ≠ 0 := by
  by_contra hboth
  rw [not_or, not_ne_iff, not_ne_iff] at hboth
  have hy0 : Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 0) :=
    (mem_radialJ_iff_tendsto_zero hR he ht hd).mp hi
  have hα0 : Tendsto (radialAlphaFun k X p e R i) (𝓝[>] 0) (𝓝 0) := by
    simpa [hboth.1] using tendsto_radialAlpha hR he ht hd i
  have hβ0 : Tendsto (radialBetaFun k X p e R i) (𝓝[>] 0) (𝓝 0) := by
    simpa [hboth.2] using tendsto_radialBeta hR he ht hd i
  have hzero := (radialLinearSol_of_traceSystem he ht i).eq_zero_of_limits_zero
    hR he ht hd hy0 hα0 hβ0
  rcases exists_radialY_ne_zero hR he ht i with ⟨r, hr, hne⟩
  exact hne (hzero r hr).1

theorem radial_proportional_of_mem_J {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i j : Fin m} {μ : ℂ}
    (hi : i ∈ radialJ X p e) (hj : j ∈ radialJ X p e)
    (hα : radialAlpha k X p e R j = μ * radialAlpha k X p e R i)
    (hβ : radialBeta k X p e R j = μ * radialBeta k X p e R i) :
    ∀ r ∈ Ioo (0 : ℝ) (2 * R),
      radialY X p e j r = μ * radialY X p e i r ∧
      radialT X p e j r = μ * radialT X p e i r ∧
      radialN X p e j r = μ * radialN X p e i r := by
  have hsol := (radialLinearSol_of_traceSystem he ht j).sub
    ((radialLinearSol_of_traceSystem he ht i).const_mul μ)
  have hy0 : Tendsto (fun r => radialY X p e j r - μ * radialY X p e i r) (𝓝[>] 0) (𝓝 0) := by
    have hi0 := (mem_radialJ_iff_tendsto_zero hR he ht hd).mp hi
    have hj0 := (mem_radialJ_iff_tendsto_zero hR he ht hd).mp hj
    simpa using hj0.sub (hi0.const_mul μ)
  have hα0 : Tendsto (solAlphaFun (radialPhase k p e R)
      (fun r => radialT X p e j r - μ * radialT X p e i r)
      (fun r => radialN X p e j r - μ * radialN X p e i r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_radialAlpha hR he ht hd j).sub
      ((tendsto_radialAlpha hR he ht hd i).const_mul μ)
    rw [hα, sub_self] at h1
    exact h1.congr fun r => by unfold solAlphaFun radialAlphaFun; ring
  have hβ0 : Tendsto (solBetaFun (radialPhase k p e R)
      (fun r => radialT X p e j r - μ * radialT X p e i r)
      (fun r => radialN X p e j r - μ * radialN X p e i r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_radialBeta hR he ht hd j).sub
      ((tendsto_radialBeta hR he ht hd i).const_mul μ)
    rw [hβ, sub_self] at h1
    exact h1.congr fun r => by unfold solBetaFun radialBetaFun; ring
  intro r hr
  have hz := hsol.eq_zero_of_limits_zero hR he ht hd hy0 hα0 hβ0 r hr
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2.1, sub_eq_zero.mp hz.2.2⟩

/-!
## Scale `radialEll` and `o(radialEll)` asymptotics on `radialJ` (including `(5.2)`)
-/

def radialEll {m : ℕ} (k : ℂ → ℂ) (X : Fin m → Triple) (p e : ℂ) (R : ℝ)
    (i : Fin m) (r : ℝ) : ℝ :=
  ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
    ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖

theorem radialEll_pos {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) (r : ℝ) :
    0 < radialEll k X p e R i r := by
  unfold radialEll
  have hp : radialPhase k p e R r ≠ 0 := radialPhase_ne_zero k p e R r
  rcases radialAlpha_or_radialBeta_ne_zero hR he ht hd hi with hα | hβ
  · have h1 : 0 < ‖radialAlpha k X p e R i * radialPhase k p e R r‖ :=
      norm_pos_iff.mpr (mul_ne_zero hα hp)
    have h2 : 0 ≤ ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ := norm_nonneg _
    linarith
  · have h1 : 0 ≤ ‖radialAlpha k X p e R i * radialPhase k p e R r‖ := norm_nonneg _
    have h2 : 0 < ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ :=
      norm_pos_iff.mpr (mul_ne_zero hβ (inv_ne_zero hp))
    linarith

theorem radial_T_and_N_approx_on_J {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialT X p e i r -
          (radialAlpha k X p e R i * radialPhase k p e R r +
            radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ ≤
        C * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r ∧
      ‖radialN X p e i r -
          Complex.I * (radialAlpha k X p e R i * radialPhase k p e R r -
            radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ ≤
        C * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r := by
  rcases norm_radialAlphaFun_sub_bound hR he ht hd (by norm_num : (0 : ℝ) < 1 / 6) i with
    ⟨C₁, hC₁, hev₁⟩
  rcases norm_radialBetaFun_sub_bound hR he ht hd (by norm_num : (0 : ℝ) < 1 / 6) i with
    ⟨C₂, hC₂, hev₂⟩
  rcases norm_radialPhase_bound hR he ht hd (by norm_num : (0 : ℝ) < 1 / 6) with
    ⟨C₃, hC₃, hev₃⟩
  set m₀ := max ‖radialAlpha k X p e R i‖ ‖radialBeta k X p e R i‖
  have hm₀_pos : 0 < m₀ := by
    rcases radialAlpha_or_radialBeta_ne_zero hR he ht hd hi with hα | hβ
    · exact lt_of_lt_of_le (norm_pos_iff.mpr hα) (le_max_left _ _)
    · exact lt_of_lt_of_le (norm_pos_iff.mpr hβ) (le_max_right _ _)
  set C := (C₁ + C₂) * C₃ ^ 2 / m₀
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hev₁, hev₂, hev₃, self_mem_nhdsWithin] with r hb₁ hb₂ hb₃ (hr : 0 < r)
  have hp := radialPhase_ne_zero k p e R r
  have hp_prod : ‖radialPhase k p e R r‖ * ‖(radialPhase k p e R r)⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ hp, norm_one]
  have hp_lower1 : C₃⁻¹ * r ^ (1 / 6 : ℝ) ≤ ‖radialPhase k p e R r‖ := by
    have hpos_inv : 0 < ‖(radialPhase k p e R r)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hp)
    have hpos_rhs : 0 < C₃ * r ^ (-(1 / 6 : ℝ)) :=
      mul_pos hC₃ (Real.rpow_pos_of_pos hr _)
    have h1 : (C₃ * r ^ (-(1 / 6 : ℝ)))⁻¹ ≤ ‖(radialPhase k p e R r)⁻¹‖⁻¹ :=
      inv_anti₀ hpos_inv hb₃.2
    have h2 : ‖(radialPhase k p e R r)⁻¹‖⁻¹ = ‖radialPhase k p e R r‖ := by
      rw [norm_inv, inv_inv]
    have h3 : (C₃ * r ^ (-(1 / 6 : ℝ)))⁻¹ = C₃⁻¹ * r ^ (1 / 6 : ℝ) := by
      rw [mul_inv, ← Real.rpow_neg hr.le, neg_neg]
    rwa [h2, h3] at h1
  have hp_lower2 : C₃⁻¹ * r ^ (1 / 6 : ℝ) ≤ ‖(radialPhase k p e R r)⁻¹‖ := by
    have hpos_p : 0 < ‖radialPhase k p e R r‖ := norm_pos_iff.mpr hp
    have h1 : (C₃ * r ^ (-(1 / 6 : ℝ)))⁻¹ ≤ ‖radialPhase k p e R r‖⁻¹ :=
      inv_anti₀ hpos_p hb₃.1
    have h2 : ‖radialPhase k p e R r‖⁻¹ = ‖(radialPhase k p e R r)⁻¹‖ := (norm_inv _).symm
    have h3 : (C₃ * r ^ (-(1 / 6 : ℝ)))⁻¹ = C₃⁻¹ * r ^ (1 / 6 : ℝ) := by
      rw [mul_inv, ← Real.rpow_neg hr.le, neg_neg]
    rwa [h2, h3] at h1
  have hell_lower : m₀ * C₃⁻¹ * r ^ (1 / 6 : ℝ) ≤ radialEll k X p e R i r := by
    unfold radialEll
    rw [norm_mul, norm_mul]
    rcases le_total ‖radialAlpha k X p e R i‖ ‖radialBeta k X p e R i‖ with hle | hle
    · have hm : m₀ = ‖radialBeta k X p e R i‖ := max_eq_right hle
      rw [hm]
      have h1 : ‖radialBeta k X p e R i‖ * (C₃⁻¹ * r ^ (1 / 6 : ℝ)) ≤
          ‖radialBeta k X p e R i‖ * ‖(radialPhase k p e R r)⁻¹‖ :=
        mul_le_mul_of_nonneg_left hp_lower2 (norm_nonneg _)
      have h2 : 0 ≤ ‖radialAlpha k X p e R i‖ * ‖radialPhase k p e R r‖ := by positivity
      linarith
    · have hm : m₀ = ‖radialAlpha k X p e R i‖ := max_eq_left hle
      rw [hm]
      have h1 : ‖radialAlpha k X p e R i‖ * (C₃⁻¹ * r ^ (1 / 6 : ℝ)) ≤
          ‖radialAlpha k X p e R i‖ * ‖radialPhase k p e R r‖ :=
        mul_le_mul_of_nonneg_left hp_lower1 (norm_nonneg _)
      have h2 : 0 ≤ ‖radialBeta k X p e R i‖ * ‖(radialPhase k p e R r)⁻¹‖ := by positivity
      linarith
  have herr_sum :
      ‖(radialAlphaFun k X p e R i r - radialAlpha k X p e R i) * radialPhase k p e R r‖ +
      ‖(radialBetaFun k X p e R i r - radialBeta k X p e R i) * (radialPhase k p e R r)⁻¹‖ ≤
      C * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r := by
    rw [norm_mul, norm_mul]
    have hrpow1 : r ^ ((1 : ℝ) - 1 / 6) * r ^ (-(1 / 6 : ℝ)) =
        r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      norm_num
    have hmul1 : ‖radialAlphaFun k X p e R i r - radialAlpha k X p e R i‖ *
        ‖radialPhase k p e R r‖ ≤ C₁ * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) := by
      calc
        ‖radialAlphaFun k X p e R i r - radialAlpha k X p e R i‖ * ‖radialPhase k p e R r‖
          ≤ (C₁ * r ^ ((1 : ℝ) - 1 / 6)) * (C₃ * r ^ (-(1 / 6 : ℝ))) :=
            mul_le_mul hb₁ hb₃.1 (norm_nonneg _) (by positivity)
        _ = C₁ * C₃ * (r ^ ((1 : ℝ) - 1 / 6) * r ^ (-(1 / 6 : ℝ))) := by ring
        _ = C₁ * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) := by rw [hrpow1]
    have hmul2 : ‖radialBetaFun k X p e R i r - radialBeta k X p e R i‖ *
        ‖(radialPhase k p e R r)⁻¹‖ ≤ C₂ * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) := by
      calc
        ‖radialBetaFun k X p e R i r - radialBeta k X p e R i‖ * ‖(radialPhase k p e R r)⁻¹‖
          ≤ (C₂ * r ^ ((1 : ℝ) - 1 / 6)) * (C₃ * r ^ (-(1 / 6 : ℝ))) :=
            mul_le_mul hb₂ hb₃.2 (norm_nonneg _) (by positivity)
        _ = C₂ * C₃ * (r ^ ((1 : ℝ) - 1 / 6) * r ^ (-(1 / 6 : ℝ))) := by ring
        _ = C₂ * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) := by rw [hrpow1]
    have hId : (C₁ + C₂) * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) =
        C * r ^ (1 / 2 : ℝ) * (m₀ * C₃⁻¹ * r ^ (1 / 6 : ℝ)) := by
      dsimp [C]
      field_simp [hm₀_pos.ne', hC₃.ne']
    calc
      ‖radialAlphaFun k X p e R i r - radialAlpha k X p e R i‖ * ‖radialPhase k p e R r‖ +
          ‖radialBetaFun k X p e R i r - radialBeta k X p e R i‖ * ‖(radialPhase k p e R r)⁻¹‖
        ≤ (C₁ + C₂) * C₃ * (r ^ (1 / 2 : ℝ) * r ^ (1 / 6 : ℝ)) := by linarith
      _ = C * r ^ (1 / 2 : ℝ) * (m₀ * C₃⁻¹ * r ^ (1 / 6 : ℝ)) := hId
      _ ≤ C * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r :=
        mul_le_mul_of_nonneg_left hell_lower (by positivity)
  have ht_id : radialT X p e i r -
      (radialAlpha k X p e R i * radialPhase k p e R r +
        radialBeta k X p e R i * (radialPhase k p e R r)⁻¹) =
      (radialAlphaFun k X p e R i r - radialAlpha k X p e R i) * radialPhase k p e R r +
      (radialBetaFun k X p e R i r - radialBeta k X p e R i) * (radialPhase k p e R r)⁻¹ := by
    have hrec := sol_recover_t (radialPhase k p e R) (radialT X p e i) (radialN X p e i) r hp
    rw [hrec]
    change (radialAlphaFun k X p e R i r * radialPhase k p e R r +
      radialBetaFun k X p e R i r * (radialPhase k p e R r)⁻¹) - _ = _
    ring
  have hn_id : radialN X p e i r -
      Complex.I * (radialAlpha k X p e R i * radialPhase k p e R r -
        radialBeta k X p e R i * (radialPhase k p e R r)⁻¹) =
      Complex.I *
        ((radialAlphaFun k X p e R i r - radialAlpha k X p e R i) * radialPhase k p e R r -
        (radialBetaFun k X p e R i r - radialBeta k X p e R i) * (radialPhase k p e R r)⁻¹) := by
    have hrec := sol_recover_n (radialPhase k p e R) (radialT X p e i) (radialN X p e i) r hp
    rw [hrec]
    change Complex.I * (radialAlphaFun k X p e R i r * radialPhase k p e R r -
      radialBetaFun k X p e R i r * (radialPhase k p e R r)⁻¹) - _ = _
    ring
  refine ⟨?_, ?_⟩
  · rw [ht_id]
    exact (norm_add_le _ _).trans herr_sum
  · rw [hn_id, norm_mul, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans herr_sum

theorem radial_subinterval_ell_bounds {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ r₁ ∈ Ioo (0 : ℝ) R, ∀ ⦃ρ r : ℝ⦄, 0 < ρ → ρ ≤ r → r ≤ r₁ →
      ‖radialT X p e i ρ‖ ≤ 2 * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r ∧
      ‖radialN X p e i ρ‖ ≤ 2 * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r ∧
      ‖radialY X p e i ρ‖ ≤ 4 * ρ * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r := by
  rcases norm_radialPhase_div_le hR he ht hd (by norm_num : (0 : ℝ) < 1 / 2) with
    ⟨r_p, hr_p, hPdiv⟩
  rcases radial_T_and_N_approx_on_J hR he ht hd hi with ⟨C₀, hC₀, hev_approx⟩
  rcases exists_Ioo_of_eventually_nhdsGT hev_approx with ⟨δ₀, hδ₀, happrox⟩
  set r₁ := min (min (r_p / 2) (δ₀ / 2)) ((1 / (2 * C₀)) ^ 2)
  have hr₁pos : 0 < r₁ :=
    lt_min (lt_min (half_pos hr_p.1) (half_pos hδ₀)) (sq_pos_of_pos (by positivity))
  have hr₁ltR : r₁ < R :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      ((half_lt_self hr_p.1).trans hr_p.2)
  have hTN_self : ∀ u ∈ Ioo (0 : ℝ) (2 * r₁),
      u ≤ r_p → u < δ₀ → C₀ * u ^ (1 / 2 : ℝ) ≤ 1 →
      ‖radialT X p e i u‖ ≤ 2 * radialEll k X p e R i u ∧
      ‖radialN X p e i u‖ ≤ 2 * radialEll k X p e R i u := by
    intro u hu _ huδ hCu
    have hap := happrox u ⟨hu.1, huδ⟩
    have hell_nn : 0 ≤ radialEll k X p e R i u := (radialEll_pos hR he ht hd hi u).le
    have hmainT : ‖radialAlpha k X p e R i * radialPhase k p e R u +
        radialBeta k X p e R i * (radialPhase k p e R u)⁻¹‖ ≤ radialEll k X p e R i u :=
      norm_add_le _ _
    have hmainN : ‖Complex.I * (radialAlpha k X p e R i * radialPhase k p e R u -
        radialBeta k X p e R i * (radialPhase k p e R u)⁻¹)‖ ≤ radialEll k X p e R i u := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_sub_le _ _
    have hCu_ell : C₀ * u ^ (1 / 2 : ℝ) * radialEll k X p e R i u ≤ radialEll k X p e R i u := by
      simpa using mul_le_mul_of_nonneg_right hCu hell_nn
    constructor
    · have htri := norm_le_norm_sub_add (radialT X p e i u)
        (radialAlpha k X p e R i * radialPhase k p e R u +
          radialBeta k X p e R i * (radialPhase k p e R u)⁻¹)
      linarith [hap.1]
    · have htri := norm_le_norm_sub_add (radialN X p e i u)
        (Complex.I * (radialAlpha k X p e R i * radialPhase k p e R u -
          radialBeta k X p e R i * (radialPhase k p e R u)⁻¹))
      linarith [hap.2]
  have hell_ratio : ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → v ≤ r_p →
      radialEll k X p e R i u ≤ (v / u) ^ (1 / 2 : ℝ) * radialEll k X p e R i v := by
    intro u v hu huv hvr
    have hd_uv := hPdiv hu huv hvr
    have hpv := radialPhase_ne_zero k p e R v
    have hpu := radialPhase_ne_zero k p e R u
    have h1 : ‖radialAlpha k X p e R i * radialPhase k p e R u‖ =
        ‖radialAlpha k X p e R i * radialPhase k p e R v‖ *
        ‖radialPhase k p e R u / radialPhase k p e R v‖ := by
      rw [← norm_mul, mul_assoc, div_eq_mul_inv, mul_left_comm (radialPhase k p e R v),
        mul_inv_cancel₀ hpv, mul_one]
    have h2 : ‖radialBeta k X p e R i * (radialPhase k p e R u)⁻¹‖ =
        ‖radialBeta k X p e R i * (radialPhase k p e R v)⁻¹‖ *
        ‖radialPhase k p e R v / radialPhase k p e R u‖ := by
      rw [← norm_mul, mul_assoc, div_eq_mul_inv, ← mul_assoc (radialPhase k p e R v)⁻¹,
        inv_mul_cancel₀ hpv, one_mul]
    unfold radialEll
    rw [h1, h2]
    have hb1 := mul_le_mul_of_nonneg_left hd_uv.1
      (norm_nonneg (radialAlpha k X p e R i * radialPhase k p e R v))
    have hb2 := mul_le_mul_of_nonneg_left hd_uv.2
      (norm_nonneg (radialBeta k X p e R i * (radialPhase k p e R v)⁻¹))
    linarith
  refine ⟨r₁, ⟨hr₁pos, hr₁ltR⟩, ?_⟩
  intro ρ r hρ hρr hrr₁
  have hrpos : 0 < r := lt_of_lt_of_le hρ hρr
  have hu_bound : ∀ u : ℝ, 0 < u → u ≤ r →
      ‖radialT X p e i u‖ ≤ 2 * (r / u) ^ (1 / 2 : ℝ) * radialEll k X p e R i r ∧
      ‖radialN X p e i u‖ ≤ 2 * (r / u) ^ (1 / 2 : ℝ) * radialEll k X p e R i r := by
    intro u hu hur
    have hur₁ : u ≤ r₁ := hur.trans hrr₁
    have hur_p : u ≤ r_p :=
      hur₁.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hr_p.1).le)
    have huδ : u < δ₀ :=
      lt_of_le_of_lt hur₁
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀))
    have hCu : C₀ * u ^ (1 / 2 : ℝ) ≤ 1 := by
      have hu_sq : u ≤ (1 / (2 * C₀)) ^ 2 := hur₁.trans (min_le_right _ _)
      have hsqrt : u ^ (1 / 2 : ℝ) ≤ 1 / (2 * C₀) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt hu_sq).trans_eq (Real.sqrt_sq (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hsqrt hC₀.le
      have hhalf : C₀ * (1 / (2 * C₀)) = 1 / 2 := by field_simp [hC₀.ne']
      linarith
    have hself := hTN_self u ⟨hu, lt_of_le_of_lt hur₁ (by linarith)⟩ hur_p huδ hCu
    have hrat := hell_ratio hu hur (hrr₁.trans
      (((min_le_left _ _).trans (min_le_left _ _)).trans (half_lt_self hr_p.1).le))
    exact ⟨hself.1.trans (by linarith), hself.2.trans (by linarith)⟩
  refine ⟨(hu_bound ρ hρ hρr).1, (hu_bound ρ hρ hρr).2, ?_⟩
  -- Integrate `Y_i' = T_i` on `(0, ρ]` using `Y_i(0⁺) = 0`:
  set Cr := 2 * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r
  have hCr0 : 0 ≤ Cr := mul_nonneg (by positivity) (radialEll_pos hR he ht hd hi r).le
  have hy0 : Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 0) :=
    (mem_radialJ_iff_tendsto_zero hR he ht hd).mp hi
  have hρ_2R : ρ < 2 * R := lt_of_le_of_lt (hρr.trans hrr₁) (hr₁ltR.trans (by linarith))
  rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hρ hCr0
    (by norm_num : (-1 : ℝ) < -(1 / 2))
    (fun u hu => hasDerivAt_radialY he ht i ⟨hu.1, hu.2.trans hρ_2R⟩)
    (fun u hu => by
      have hbu := (hu_bound u hu.1 (hu.2.le.trans hρr)).1
      have hrpow : (r / u) ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hu.1.le),
          Real.inv_rpow hu.1.le, Real.rpow_neg hu.1.le]
      calc
        ‖radialT X p e i u‖ ≤ 2 * (r / u) ^ (1 / 2 : ℝ) * radialEll k X p e R i r := hbu
        _ = Cr * u ^ (-(1 / 2 : ℝ)) := by dsimp [Cr]; rw [hrpow]; ring)
    with ⟨Ly, hLy, hbLy⟩
  rw [tendsto_nhds_unique hLy hy0] at hbLy
  have hcontY : ContinuousWithinAt (fun u => ‖radialY X p e i u‖) (Ioo 0 ρ) ρ :=
    (hasDerivAt_radialY he ht i ⟨hρ, hρ_2R⟩).continuousAt.norm.continuousWithinAt
  have hcontR : ContinuousWithinAt (fun u : ℝ =>
      (Cr / (-(1 / 2 : ℝ) + 1)) * u ^ (-(1 / 2 : ℝ) + 1)) (Ioo 0 ρ) ρ :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const ρ _ (Or.inl hρ.ne'))).continuousWithinAt
  have hnebot : (𝓝[Ioo 0 ρ] ρ).NeBot := nhdsWithin_Ioo_right_neBot hρ
  have hleY : ‖radialY X p e i ρ‖ ≤ (Cr / (-(1 / 2 : ℝ) + 1)) * ρ ^ (-(1 / 2 : ℝ) + 1) := by
    refine le_of_tendsto_of_tendsto hcontY.tendsto hcontR.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using hbLy u hu
  have hsimpY : (Cr / (-(1 / 2 : ℝ) + 1)) * ρ ^ (-(1 / 2 : ℝ) + 1) =
      4 * ρ * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r := by
    dsimp [Cr]
    have hrpow : (r / ρ) ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hrpos.le (inv_nonneg.mpr hρ.le),
        Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
    have hρpow : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (-(1 / 2 : ℝ) + 1) := by
      calc
        ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = ρ ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hρ]; ring_nf
    rw [hrpow]
    calc
      2 * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r / (-(1 / 2 : ℝ) + 1) * ρ ^ (-(1 / 2 : ℝ) + 1)
        = 4 * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r * ρ ^ (-(1 / 2 : ℝ) + 1) := by ring
      _ = 4 * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r * (ρ * ρ ^ (-(1 / 2 : ℝ))) := by
            rw [← hρpow]
      _ = 4 * ρ * (r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) * radialEll k X p e R i r := by ring
  exact hsimpY ▸ hleY

/-- `D_i(r) = r T_i(r) - Y_i(r)` derivative and `0⁺` limit for `i ∈ radialJ`. -/
theorem hasDerivAt_mul_T_sub_Y {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (i : Fin m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (2 * R)) :
    HasDerivAt (fun u : ℝ => (u : ℂ) * radialT X p e i u - radialY X p e i u)
      ((r : ℂ) * (radialK k p e r * radialN X p e i r - e ^ 2 * c * radialY X p e i r)) r := by
  have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hdt := hasDerivAt_radialT he ht i hr
  have hdy := hasDerivAt_radialY he ht i hr
  refine ((hu.mul hdt).sub hdy).congr_deriv ?_
  ring

theorem tendsto_mul_T_sub_Y_zero {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    Tendsto (fun u : ℝ => (u : ℂ) * radialT X p e i u - radialY X p e i u)
      (𝓝[>] 0) (𝓝 0) := by
  have hy0 : Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 0) :=
    (mem_radialJ_iff_tendsto_zero hR he ht hd).mp hi
  have hrT : Tendsto (fun u : ℝ => (u : ℂ) * radialT X p e i u) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rcases radialTriple_bound hR he ht hd (by norm_num : (0 : ℝ) < 1 / 2) i with ⟨C, hC, hev⟩
    have hpow : Tendsto (fun u : ℝ => C * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [hev, self_mem_nhdsWithin] with u hu (hu0 : 0 < u)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    calc
      u * ‖radialT X p e i u‖ ≤ u * (C * u ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hu.2.1 hu0.le
      _ = C * (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = C * u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
  simpa using hrT.sub hy0

/-- Equation `(5.2)`: `(Y_i(r) / r - (α_i P(r) + β_i P(r)⁻¹)) / ℓ_i(r) → 0` for `i ∈ radialJ`. -/
theorem tendsto_Y_div_r_approx_on_J {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    Tendsto (fun r : ℝ =>
      ‖radialY X p e i r / (r : ℂ) -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r) (𝓝[>] 0) (𝓝 0) := by
  have hT_o : Tendsto (fun r : ℝ =>
      ‖radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r) (𝓝[>] 0) (𝓝 0) := by
    rcases radial_T_and_N_approx_on_J hR he ht hd hi with ⟨C, _, hev⟩
    have hpow : Tendsto (fun u : ℝ => C * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C
    refine squeeze_zero' (Filter.Eventually.of_forall fun r =>
      div_nonneg (norm_nonneg _) (radialEll_pos hR he ht hd hi r).le) ?_ hpow
    filter_upwards [hev] with r hr
    exact (div_le_iff₀ (radialEll_pos hR he ht hd hi r)).mpr hr.1
  have hD_o : Tendsto (fun r : ℝ =>
      ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ /
        (r * radialEll k X p e R i r)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases radial_subinterval_ell_bounds hR he ht hd hi with ⟨r₁, hr₁, hsub⟩
    have hK0 := Metric.tendsto_nhds.mp (tendsto_mul_norm_radialK hd) (ε / 16) (by positivity)
    rcases exists_Ioo_of_eventually_nhdsGT hK0 with ⟨δK, hδK, hbK⟩
    set r₂ := min (min r₁ δK) (Real.sqrt (ε / (16 * (‖c‖ + 1))))
    have hr₂pos : 0 < r₂ :=
      lt_min (lt_min hr₁.1 hδK) (Real.sqrt_pos.mpr (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hr₂pos] with r hr
    have hrr₁ : r ≤ r₁ := hr.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h_2R : r < 2 * R := lt_of_le_of_lt hrr₁ (hr₁.2.trans (by linarith))
    have hr0 : 0 < r := hr.1
    set Cr := ((ε / 8) + 4 * (‖c‖ + 1) * r ^ 2) * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r
    have hCr0 : 0 ≤ Cr :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _))
        (radialEll_pos hR he ht hd hi r).le
    rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr.1 hCr0
      (by norm_num : (-1 : ℝ) < -(1 / 2))
      (fun ρ hρ => hasDerivAt_mul_T_sub_Y he ht i ⟨hρ.1, hρ.2.trans h_2R⟩)
      (fun ρ hρ => by
        have hρ0 : 0 < ρ := hρ.1
        have hdiv_nn : 0 ≤ (r / ρ) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (div_nonneg hr0.le hρ0.le) _
        have hell_nn : 0 ≤ radialEll k X p e R i r := (radialEll_pos hR he ht hd hi r).le
        have hρ_sub := hsub hρ.1 hρ.2.le hrr₁
        have hρ_δK : ρ < δK :=
          lt_of_lt_of_le hρ.2 (hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        have hKρ : ρ * ‖radialK k p e ρ‖ ≤ ε / 16 := by
          have hdρ := hbK ρ ⟨hρ.1, hρ_δK⟩
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg hρ.1.le (norm_nonneg _))] at hdρ
          exact hdρ.le
        have hrpow : (r / ρ) ^ (1 / 2 : ℝ) = r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hr.1.le (inv_nonneg.mpr hρ.1.le),
            Real.inv_rpow hρ.1.le, Real.rpow_neg hρ.1.le]
        have he2 : ‖e ^ 2 * c‖ = ‖c‖ := by rw [norm_mul, norm_pow, he, one_pow, one_mul]
        have hρ2 : ρ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hρ.1, hρ.2]) hρ.2.le
        calc
          ‖(ρ : ℂ) * (radialK k p e ρ * radialN X p e i ρ - e ^ 2 * c * radialY X p e i ρ)‖
            ≤ ρ * (‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ + ‖c‖ * ‖radialY X p e i ρ‖) := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
              refine mul_le_mul_of_nonneg_left ?_ hρ.1.le
              have he2Y : ‖e ^ 2 * c * radialY X p e i ρ‖ = ‖c‖ * ‖radialY X p e i ρ‖ := by
                rw [norm_mul, he2]
              calc
                ‖radialK k p e ρ * radialN X p e i ρ - e ^ 2 * c * radialY X p e i ρ‖
                  ≤ ‖radialK k p e ρ * radialN X p e i ρ‖ + ‖e ^ 2 * c * radialY X p e i ρ‖ :=
                    norm_sub_le _ _
                _ = ‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ + ‖c‖ * ‖radialY X p e i ρ‖ := by
                    rw [norm_mul (radialK k p e ρ), he2Y]
          _ = (ρ * ‖radialK k p e ρ‖) * ‖radialN X p e i ρ‖ + ρ * ‖c‖ * ‖radialY X p e i ρ‖ := by
              ring
          _ ≤ (ε / 16) * (2 * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r) +
              ρ * (‖c‖ + 1) * (4 * ρ * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r) := by
              refine add_le_add
                (mul_le_mul hKρ hρ_sub.2.1 (norm_nonneg _) (by positivity)) ?_
              have hc1 : ρ * ‖c‖ ≤ ρ * (‖c‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hρ0.le
              exact mul_le_mul hc1 hρ_sub.2.2 (norm_nonneg _) (by positivity)
          _ = ((ε / 8) + 4 * (‖c‖ + 1) * ρ ^ 2) * (r / ρ) ^ (1 / 2 : ℝ) *
                radialEll k X p e R i r := by ring
          _ ≤ ((ε / 8) + 4 * (‖c‖ + 1) * r ^ 2) * (r / ρ) ^ (1 / 2 : ℝ) *
                radialEll k X p e R i r := by
              have h1 : (ε / 8) + 4 * (‖c‖ + 1) * ρ ^ 2 ≤ (ε / 8) + 4 * (‖c‖ + 1) * r ^ 2 := by
                have := mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ 4 * (‖c‖ + 1))
                linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 hdiv_nn) hell_nn
          _ = Cr * ρ ^ (-(1 / 2 : ℝ)) := by dsimp [Cr]; rw [hrpow]; ring)
      with ⟨LD, hLD, hbLD⟩
    rw [tendsto_nhds_unique hLD (tendsto_mul_T_sub_Y_zero hR he ht hd hi)] at hbLD
    have hcontD : ContinuousWithinAt
        (fun ρ : ℝ => ‖(ρ : ℂ) * radialT X p e i ρ - radialY X p e i ρ‖) (Ioo 0 r) r :=
      (hasDerivAt_mul_T_sub_Y he ht i ⟨hr.1, h_2R⟩).continuousAt.norm.continuousWithinAt
    have hcontR : ContinuousWithinAt
        (fun ρ : ℝ => (Cr / (-(1 / 2 : ℝ) + 1)) * ρ ^ (-(1 / 2 : ℝ) + 1)) (Ioo 0 r) r :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne'))).continuousWithinAt
    have hnebot : (𝓝[Ioo 0 r] r).NeBot := nhdsWithin_Ioo_right_neBot hr.1
    have hleD : ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ ≤
        (Cr / (-(1 / 2 : ℝ) + 1)) * r ^ (-(1 / 2 : ℝ) + 1) := by
      refine le_of_tendsto_of_tendsto hcontD.tendsto hcontR.tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simpa using hbLD ρ hρ
    have hsimpD : (Cr / (-(1 / 2 : ℝ) + 1)) * r ^ (-(1 / 2 : ℝ) + 1) =
        ((ε / 4) + 8 * (‖c‖ + 1) * r ^ 2) * (r * radialEll k X p e R i r) := by
      dsimp [Cr]
      have hrpow : r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ) + 1) = r := by
        rw [← Real.rpow_add hr.1]
        norm_num
      calc
        ((ε / 8) + 4 * (‖c‖ + 1) * r ^ 2) * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r /
            (-(1 / 2 : ℝ) + 1) * r ^ (-(1 / 2 : ℝ) + 1)
          = ((ε / 4) + 8 * (‖c‖ + 1) * r ^ 2) *
              (r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ) + 1)) * radialEll k X p e R i r := by ring
        _ = ((ε / 4) + 8 * (‖c‖ + 1) * r ^ 2) * (r * radialEll k X p e R i r) := by
            rw [hrpow]; ring
    rw [hsimpD] at hleD
    have hpos_denom : 0 < r * radialEll k X p e R i r :=
      mul_pos hr.1 (radialEll_pos hR he ht hd hi r)
    have hq_le : ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ /
        (r * radialEll k X p e R i r) ≤ (ε / 4) + 8 * (‖c‖ + 1) * r ^ 2 :=
      (div_le_iff₀ hpos_denom).mpr hleD
    have hr_sq : r ^ 2 < ε / (16 * (‖c‖ + 1)) := by
      have hlt : r < Real.sqrt (ε / (16 * (‖c‖ + 1))) :=
        lt_of_lt_of_le hr.2 (min_le_right _ _)
      have h1 := sq_lt_sq' (by linarith [hr.1]) hlt
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hcr : 8 * (‖c‖ + 1) * r ^ 2 < ε / 2 := by
      have hposc : 0 < 8 * (‖c‖ + 1) := by positivity
      have := mul_lt_mul_of_pos_left hr_sq hposc
      have hsimp : 8 * (‖c‖ + 1) * (ε / (16 * (‖c‖ + 1))) = ε / 2 := by
        field_simp [show ‖c‖ + 1 ≠ 0 by positivity]
        ring
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos_denom.le)]
    linarith
  have hsum : Tendsto (fun r : ℝ =>
      ‖radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r +
      ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ /
        (r * radialEll k X p e R i r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT_o.add hD_o
  refine squeeze_zero' (Filter.Eventually.of_forall fun r =>
    div_nonneg (norm_nonneg _) (radialEll_pos hR he ht hd hi r).le) ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hid : radialY X p e i r / (r : ℂ) -
      (radialAlpha k X p e R i * radialPhase k p e R r +
        radialBeta k X p e R i * (radialPhase k p e R r)⁻¹) =
      (radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)) -
      ((r : ℂ) * radialT X p e i r - radialY X p e i r) / (r : ℂ) := by
    field_simp [hr_ne]
    ring
  rw [hid]
  have htri : ‖(radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)) -
      ((r : ℂ) * radialT X p e i r - radialY X p e i r) / (r : ℂ)‖ ≤
      ‖radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ +
      ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ / r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hell_pos := radialEll_pos hR he ht hd hi r
  calc
    ‖(radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)) -
      ((r : ℂ) * radialT X p e i r - radialY X p e i r) / (r : ℂ)‖ /
        radialEll k X p e R i r
      ≤ (‖radialT X p e i r -
          (radialAlpha k X p e R i * radialPhase k p e R r +
            radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ +
        ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ / r) /
          radialEll k X p e R i r :=
        div_le_div_of_nonneg_right htri hell_pos.le
    _ = ‖radialT X p e i r -
          (radialAlpha k X p e R i * radialPhase k p e R r +
            radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
          radialEll k X p e R i r +
        ‖(r : ℂ) * radialT X p e i r - radialY X p e i r‖ /
          (r * radialEll k X p e R i r) := by
        rw [add_div, div_div]

end Biharmonic
