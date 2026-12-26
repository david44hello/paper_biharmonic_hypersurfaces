-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Radial.Basic
public import Biharmonic.Radial.Asymptotics
public import Biharmonic.Radial.EulerBounds

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory Asymptotics
open scoped Topology Interval

namespace Biharmonic

/-!
## Key Cancellation in Section 5.1 (`radial_ell_le_alpha_add_beta`)
-/

private theorem tendsto_sum_finset {ι α : Type*} [DecidableEq ι] {l : Filter α}
    {s : Finset ι} {f : ι → α → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert hj] using h1.add h2

theorem radial_ell_le_alpha_add_beta_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      η * radialEll k X p e R i r ≤
        ‖radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ := by
  set α := radialAlpha k X p e R i
  set β := radialBeta k X p e R i
  set P := radialPhase k p e R
  by_cases hα0 : α = 0
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun r => ?_⟩
    simp [radialEll, α, β, P, hα0]
  by_cases hβ0 : β = 0
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun r => ?_⟩
    simp [radialEll, α, β, P, hβ0]
  by_contra hnot
  have hex_seq : ∀ n : ℕ, ∃ r : ℝ,
      0 < r ∧ r < R ∧ r < 1 / ((n : ℝ) + 2) ∧
      Regular X (p + e * (r : ℂ)) ∧
      ‖α * P r + β * (P r)⁻¹‖ < (1 / ((n : ℝ) + 2)) * radialEll k X p e R i r := by
    intro n
    set ηn : ℝ := 1 / ((n : ℝ) + 2)
    have hηn_pos : 0 < ηn := by positivity
    set δn : ℝ := min R ηn
    have hδn_pos : 0 < δn := lt_min hR hηn_pos
    have hfail : ∃ r₀ ∈ Ioo (0 : ℝ) δn,
        ‖α * P r₀ + β * (P r₀)⁻¹‖ < ηn * radialEll k X p e R i r₀ := by
      by_contra hall
      apply hnot
      refine ⟨ηn, hηn_pos, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hδn_pos] with r hr
      by_contra hlt
      exact hall ⟨r, hr, lt_of_not_ge hlt⟩
    rcases hfail with ⟨r₀, hr₀, hlt₀⟩
    have hr₀_R : r₀ < R := lt_of_lt_of_le hr₀.2 (min_le_left _ _)
    have hr₀_2R : r₀ ∈ Ioo (0 : ℝ) (2 * R) := ⟨hr₀.1, by linarith⟩
    have hcontP : ContinuousAt P r₀ := (hasDerivAt_radialPhase hR he ht hr₀_2R).continuousAt
    have hcontPinv : ContinuousAt (fun u => (P u)⁻¹) r₀ :=
      hcontP.inv₀ (radialPhase_ne_zero k p e R r₀)
    have hcontEll : ContinuousAt (radialEll k X p e R i) r₀ := by
      unfold radialEll
      exact ((continuousAt_const.mul hcontP).norm).add ((continuousAt_const.mul hcontPinv).norm)
    have hcontSum : ContinuousAt (fun u => ‖α * P u + β * (P u)⁻¹‖) r₀ :=
      ((continuousAt_const.mul hcontP).add (continuousAt_const.mul hcontPinv)).norm
    have hopen_ineq : ∀ᶠ u in 𝓝 r₀,
        ‖α * P u + β * (P u)⁻¹‖ < ηn * radialEll k X p e R i u :=
      Tendsto.eventually_lt hcontSum.tendsto (hcontEll.const_mul ηn).tendsto hlt₀
    have hev_Ioo : ∀ᶠ u in 𝓝 r₀, u ∈ Ioo (0 : ℝ) δn := isOpen_Ioo.mem_nhds hr₀
    have hev_nhds : ∀ᶠ u in 𝓝 r₀,
        u ∈ Ioo (0 : ℝ) δn ∧ ‖α * P u + β * (P u)⁻¹‖ < ηn * radialEll k X p e R i u :=
      hev_Ioo.and hopen_ineq
    have hev_nhds_ne : ∀ᶠ (u : ℝ) in 𝓝[≠] r₀,
        u ∈ Ioo (0 : ℝ) δn ∧ ‖α * P u + β * (P u)⁻¹‖ < ηn * radialEll k X p e R i u :=
      nhdsWithin_le_nhds hev_nhds
    have hev_ne : ∀ᶠ (u : ℝ) in 𝓝[≠] r₀,
        (u ∈ Ioo (0 : ℝ) δn ∧ ‖α * P u + β * (P u)⁻¹‖ < ηn * radialEll k X p e R i u) ∧
        Regular X (p + e * (u : ℂ)) :=
      hev_nhds_ne.and (eventually_regular_nhdsNE_radial he ht hr₀_2R)
    rcases hev_ne.exists with ⟨u, ⟨hu_mem, hu_lt⟩, hu_reg⟩
    exact ⟨u, hu_mem.1, lt_of_lt_of_le hu_mem.2 (min_le_left _ _),
      lt_of_lt_of_le hu_mem.2 (min_le_right _ _), hu_reg, hu_lt⟩
  choose rseq hr_pos hr_ltR hr_inv hr_reg hr_ineq using hex_seq
  have hinv_atTop0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp h1).congr fun n => by simp [one_div]
  have hr_tendsto0 : Tendsto rseq atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr_pos n).le) (fun n => (hr_inv n).le) hinv_atTop0
  have hr_nhdsGT : Tendsto rseq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tendsto0
      (Filter.Eventually.of_forall fun n => hr_pos n)
  set q : ℂ := -β / α
  have hq_ne : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ0) hα0
  have hPsq_tendsto : Tendsto (fun n => (P (rseq n)) ^ 2) atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖(P (rseq n)) ^ 2 - q‖ ≤ 4 * ‖q‖ * (1 / ((n : ℝ) + 2)) := by
      intro n
      have hp_ne : P (rseq n) ≠ 0 := radialPhase_ne_zero k p e R (rseq n)
      have hid1 : (α * P (rseq n) + β * (P (rseq n))⁻¹) * (P (rseq n) / α) =
          (P (rseq n)) ^ 2 - q := by
        dsimp [q]
        field_simp [hα0, hp_ne]
        ring
      have hid2 : radialEll k X p e R i (rseq n) * ‖P (rseq n) / α‖ =
          ‖(P (rseq n)) ^ 2‖ + ‖q‖ := by
        unfold radialEll
        dsimp [α, β, P, q]
        rw [add_mul, ← norm_mul, ← norm_mul]
        have hα_ne : radialAlpha k X p e R i ≠ 0 := hα0
        have hp_ne' : radialPhase k p e R (rseq n) ≠ 0 := hp_ne
        have h1 : radialAlpha k X p e R i * radialPhase k p e R (rseq n) *
            (radialPhase k p e R (rseq n) / radialAlpha k X p e R i) =
            (radialPhase k p e R (rseq n)) ^ 2 := by
          field_simp [hα_ne]
        have h2 : radialBeta k X p e R i * (radialPhase k p e R (rseq n))⁻¹ *
            (radialPhase k p e R (rseq n) / radialAlpha k X p e R i) =
            radialBeta k X p e R i / radialAlpha k X p e R i := by
          field_simp [hα_ne, hp_ne']
        rw [h1, h2, neg_div, norm_neg]
      have hmul_ineq : ‖(P (rseq n)) ^ 2 - q‖ ≤
          (1 / ((n : ℝ) + 2)) * (‖(P (rseq n)) ^ 2‖ + ‖q‖) := by
        rw [← hid1, norm_mul, ← hid2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hr_ineq n).le (norm_nonneg _)
      have htri : ‖(P (rseq n)) ^ 2‖ ≤ ‖(P (rseq n)) ^ 2 - q‖ + ‖q‖ :=
        norm_le_norm_sub_add _ _
      have hη_half : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep1 : (1 / ((n : ℝ) + 2)) * (‖(P (rseq n)) ^ 2‖ + ‖q‖) ≤
          (1 / ((n : ℝ) + 2)) * (‖(P (rseq n)) ^ 2 - q‖ + 2 * ‖q‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hstep2 : (1 / ((n : ℝ) + 2)) * ‖(P (rseq n)) ^ 2 - q‖ ≤
          (1 / 2 : ℝ) * ‖(P (rseq n)) ^ 2 - q‖ :=
        mul_le_mul_of_nonneg_right hη_half (norm_nonneg _)
      linarith
    have hrhs0 : Tendsto (fun n : ℕ => 4 * ‖q‖ * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using hinv_atTop0.const_mul (4 * ‖q‖)
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hrhs0
  have hPnorm_tendsto : Tendsto (fun n => ‖P (rseq n)‖) atTop (𝓝 (Real.sqrt ‖q‖)) := by
    have hsq := hPsq_tendsto.norm
    have hsqrt := (Real.continuous_sqrt.tendsto ‖q‖).comp hsq
    refine hsqrt.congr fun n => ?_
    simp only [Function.comp_apply, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hPinv_norm_tendsto : Tendsto (fun n => ‖(P (rseq n))⁻¹‖) atTop (𝓝 ((Real.sqrt ‖q‖)⁻¹)) := by
    have hne : Real.sqrt ‖q‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hq_ne)).ne'
    exact (hPnorm_tendsto.inv₀ hne).congr fun n => (norm_inv _).symm
  have hJ_seq : ∀ j ∈ radialJ X p e,
      Tendsto (fun n => (radialY X p e j (rseq n) / (rseq n : ℂ)) * P (rseq n)) atTop
        (𝓝 (radialAlpha k X p e R j * q + radialBeta k X p e R j)) ∧
      Tendsto (fun n => radialN X p e j (rseq n) * P (rseq n)) atTop
        (𝓝 (Complex.I * (radialAlpha k X p e R j * q - radialBeta k X p e R j))) := by
    intro j hj
    have hell_conv : Tendsto (fun n => radialEll k X p e R j (rseq n)) atTop
        (𝓝 (‖radialAlpha k X p e R j‖ * Real.sqrt ‖q‖ +
          ‖radialBeta k X p e R j‖ * (Real.sqrt ‖q‖)⁻¹)) := by
      have h1 := (hPnorm_tendsto.const_mul ‖radialAlpha k X p e R j‖).add
        (hPinv_norm_tendsto.const_mul ‖radialBeta k X p e R j‖)
      exact h1.congr fun n => by simp only [radialEll, norm_mul, P]
    have hY_err0 : Tendsto (fun n =>
        ((radialY X p e j (rseq n) / (rseq n : ℂ)) -
          (radialAlpha k X p e R j * P (rseq n) + radialBeta k X p e R j * (P (rseq n))⁻¹)) *
          P (rseq n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ho := (tendsto_Y_div_r_approx_on_J hR he ht hd hj).comp hr_nhdsGT
      have hprod := (ho.mul hell_conv).mul hPnorm_tendsto
      have hprod0 : Tendsto (fun n =>
          (‖radialY X p e j (rseq n) / (rseq n : ℂ) -
            (radialAlpha k X p e R j * P (rseq n) +
              radialBeta k X p e R j * (P (rseq n))⁻¹)‖ /
            radialEll k X p e R j (rseq n)) *
          radialEll k X p e R j (rseq n) * ‖P (rseq n)‖) atTop (𝓝 0) := by
        simpa using hprod
      refine hprod0.congr fun n => ?_
      have hell_ne : radialEll k X p e R j (rseq n) ≠ 0 :=
        (radialEll_pos hR he ht hd hj (rseq n)).ne'
      rw [div_mul_cancel₀ _ hell_ne, norm_mul]
    have hN_err0 : Tendsto (fun n =>
        (radialN X p e j (rseq n) -
          Complex.I * (radialAlpha k X p e R j * P (rseq n) -
            radialBeta k X p e R j * (P (rseq n))⁻¹)) *
          P (rseq n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      rcases radial_T_and_N_approx_on_J hR he ht hd hj with ⟨CN, _, hevN⟩
      have ho : Tendsto (fun u : ℝ =>
          ‖radialN X p e j u -
            Complex.I * (radialAlpha k X p e R j * P u -
              radialBeta k X p e R j * (P u)⁻¹)‖ /
            radialEll k X p e R j u) (𝓝[>] 0) (𝓝 0) := by
        have hpow : Tendsto (fun u : ℝ => CN * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
          simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul CN
        refine squeeze_zero' (Filter.Eventually.of_forall fun u =>
          div_nonneg (norm_nonneg _) (radialEll_pos hR he ht hd hj u).le) ?_ hpow
        filter_upwards [hevN] with u hu
        exact (div_le_iff₀ (radialEll_pos hR he ht hd hj u)).mpr hu.2
      have hprod := ((ho.comp hr_nhdsGT).mul hell_conv).mul hPnorm_tendsto
      have hprod0 : Tendsto (fun n =>
          (‖radialN X p e j (rseq n) -
            Complex.I * (radialAlpha k X p e R j * P (rseq n) -
              radialBeta k X p e R j * (P (rseq n))⁻¹)‖ /
            radialEll k X p e R j (rseq n)) *
          radialEll k X p e R j (rseq n) * ‖P (rseq n)‖) atTop (𝓝 0) := by
        simpa using hprod
      refine hprod0.congr fun n => ?_
      have hell_ne : radialEll k X p e R j (rseq n) ≠ 0 :=
        (radialEll_pos hR he ht hd hj (rseq n)).ne'
      rw [div_mul_cancel₀ _ hell_ne, norm_mul]
    have hmain1 : Tendsto (fun n =>
        (radialAlpha k X p e R j * P (rseq n) +
          radialBeta k X p e R j * (P (rseq n))⁻¹) * P (rseq n)) atTop
        (𝓝 (radialAlpha k X p e R j * q + radialBeta k X p e R j)) := by
      have h1 := (hPsq_tendsto.const_mul (radialAlpha k X p e R j)).add_const
        (radialBeta k X p e R j)
      refine h1.congr fun n => ?_
      have hp_ne : P (rseq n) ≠ 0 := radialPhase_ne_zero k p e R (rseq n)
      field_simp [hp_ne]
    have hmain2 : Tendsto (fun n =>
        Complex.I * (radialAlpha k X p e R j * P (rseq n) -
          radialBeta k X p e R j * (P (rseq n))⁻¹) * P (rseq n)) atTop
        (𝓝 (Complex.I * (radialAlpha k X p e R j * q - radialBeta k X p e R j))) := by
      have h1 := ((hPsq_tendsto.const_mul (radialAlpha k X p e R j)).sub_const
        (radialBeta k X p e R j)).const_mul Complex.I
      refine h1.congr fun n => ?_
      have hp_ne : P (rseq n) ≠ 0 := radialPhase_ne_zero k p e R (rseq n)
      field_simp [hp_ne]
    constructor
    · have hsum := hY_err0.add hmain1
      rw [zero_add] at hsum
      exact hsum.congr fun n => by ring
    · have hsum := hN_err0.add hmain2
      rw [zero_add] at hsum
      exact hsum.congr fun n => by ring
  set J₀ : Finset (Fin m) :=
    (radialJ X p e).filter (fun j => radialAlpha k X p e R j * q + radialBeta k X p e R j = 0)
  have hiJ₀ : i ∈ J₀ := by
    rw [Finset.mem_filter]
    refine ⟨hi, ?_⟩
    change α * (-β / α) + β = 0
    field_simp [hα0]
    ring
  have hJ₀_card_ne : (J₀.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hiJ₀⟩)
  have hJ₀_eq : ∀ j ∈ J₀, ∀ n : ℕ,
      radialN X p e j (rseq n) / radialY X p e j (rseq n) =
        radialN X p e i (rseq n) / radialY X p e i (rseq n) := by
    intro j hj n
    rw [Finset.mem_filter] at hj
    have hαj_ne : radialAlpha k X p e R j ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hj
      rcases radialAlpha_or_radialBeta_ne_zero hR he ht hd hj.1 with h1 | h2
      · exact h1 h0
      · exact h2 hj.2
    set μ := radialAlpha k X p e R j / α
    have hμ_ne : μ ≠ 0 := div_ne_zero hαj_ne hα0
    have hα_prop : radialAlpha k X p e R j = μ * α := by
      dsimp [μ]; rw [div_mul_cancel₀ _ hα0]
    have hβ_prop : radialBeta k X p e R j = μ * β := by
      have h1 : radialBeta k X p e R j = -(radialAlpha k X p e R j * q) :=
        eq_neg_of_add_eq_zero_right hj.2
      rw [h1]
      dsimp [μ, q]
      field_simp [hα0]
    have hrn_mem : rseq n ∈ Ioo (0 : ℝ) (2 * R) :=
      ⟨hr_pos n, (hr_ltR n).trans (by linarith)⟩
    have hprop := radial_proportional_of_mem_J hR he ht hd hi hj.1 hα_prop hβ_prop (rseq n) hrn_mem
    rw [hprop.1, hprop.2.2, mul_div_mul_left _ _ hμ_ne]
  have hcompl_conv : ∀ j ∈ J₀ᶜ, ∃ L_j : ℂ,
      Tendsto (fun n => (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)))
        atTop (𝓝 L_j) := by
    intro j hj
    rw [Finset.mem_compl, Finset.mem_filter] at hj
    by_cases hjJ : j ∈ radialJ X p e
    · have hdenom_ne : radialAlpha k X p e R j * q + radialBeta k X p e R j ≠ 0 :=
        fun h0 => hj ⟨hjJ, h0⟩
      refine ⟨(Complex.I * (radialAlpha k X p e R j * q - radialBeta k X p e R j)) /
        (radialAlpha k X p e R j * q + radialBeta k X p e R j), ?_⟩
      have hdiv := (hJ_seq j hjJ).2.div (hJ_seq j hjJ).1 hdenom_ne
      refine hdiv.congr fun n => ?_
      have hp_ne : P (rseq n) ≠ 0 := radialPhase_ne_zero k p e R (rseq n)
      have hr_ne : (rseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos n).ne'
      have hy_ne : radialY X p e j (rseq n) ≠ 0 := hr_reg n j
      change (radialN X p e j (rseq n) * P (rseq n)) /
        ((radialY X p e j (rseq n) / (rseq n : ℂ)) * P (rseq n)) =
        (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n))
      field_simp [hp_ne, hr_ne, hy_ne]
    · have hy_ne : radialYStar X p e j ≠ 0 := by rwa [mem_radialJ] at hjJ
      refine ⟨0, ?_⟩
      have hy_lim := (tendsto_radialY hR he ht hd j).comp hr_nhdsGT
      have hrN_lim : Tendsto (fun n => (rseq n : ℂ) * radialN X p e j (rseq n)) atTop (𝓝 0) := by
        have hrN0 : Tendsto (fun u : ℝ => (u : ℂ) * radialN X p e j u) (𝓝[>] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          rcases radialTriple_bound hR he ht hd (by norm_num : (0 : ℝ) < 1 / 2) j with
            ⟨CN, _, hevN⟩
          have hpow : Tendsto (fun u : ℝ => CN * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
            simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul CN
          refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
          filter_upwards [hevN, self_mem_nhdsWithin] with u hu (hu0 : 0 < u)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
          calc
            u * ‖radialN X p e j u‖ ≤ u * (CN * u ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hu.2.2 hu0.le
            _ = CN * (u ^ (1 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
            _ = CN * u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
        exact hrN0.comp hr_nhdsGT
      have hdiv := hrN_lim.div hy_lim hy_ne
      rw [zero_div] at hdiv
      exact hdiv.congr fun n => mul_div_assoc _ _ _
  choose Lcompl hLcompl using fun (j : Fin m) (hj : j ∈ J₀ᶜ) => hcompl_conv j hj
  set LFun : Fin m → ℂ := fun j => if hj : j ∈ J₀ᶜ then Lcompl j hj else 0
  have hsum_compl : Tendsto
      (fun n => ∑ j ∈ J₀ᶜ, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)))
      atTop (𝓝 (∑ j ∈ J₀ᶜ, LFun j)) := by
    refine tendsto_sum_finset fun j hj => ?_
    simp only [LFun, hj, ↓reduceDIte]
    exact hLcompl j hj
  have hid_seq : ∀ n : ℕ,
      (J₀.card : ℂ) * (radialN X p e i (rseq n) * P (rseq n)) =
        ((radialY X p e i (rseq n) / (rseq n : ℂ)) * P (rseq n)) *
          (3 * ((rseq n : ℂ) * radialK k p e (rseq n)) -
            ∑ j ∈ J₀ᶜ, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n))) := by
    intro n
    have hrn_mem : rseq n ∈ Ioo (0 : ℝ) (2 * R) :=
      ⟨hr_pos n, (hr_ltR n).trans (by linarith)⟩
    have htr := radial_trace he ht hrn_mem (hr_reg n)
    have htr_r : 3 * ((rseq n : ℂ) * radialK k p e (rseq n)) =
        ∑ j, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)) := by
      calc
        3 * ((rseq n : ℂ) * radialK k p e (rseq n))
          = (rseq n : ℂ) * (3 * radialK k p e (rseq n)) := by ring
        _ = (rseq n : ℂ) * ∑ j, radialN X p e j (rseq n) / radialY X p e j (rseq n) := by rw [htr]
        _ = ∑ j, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)) := by
            rw [Finset.mul_sum]
    have hsplit : ∑ j, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)) =
        (J₀.card : ℂ) * ((rseq n : ℂ) * (radialN X p e i (rseq n) / radialY X p e i (rseq n))) +
        ∑ j ∈ J₀ᶜ, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)) := by
      rw [← Finset.sum_add_sum_compl J₀]
      congr 1
      calc
        ∑ j ∈ J₀, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n))
          = ∑ _j ∈ J₀, (rseq n : ℂ) * (radialN X p e i (rseq n) / radialY X p e i (rseq n)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hJ₀_eq j hj n]
        _ = (J₀.card : ℂ) * ((rseq n : ℂ) * (radialN X p e i (rseq n) / radialY X p e i (rseq n))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hsub_eq : 3 * ((rseq n : ℂ) * radialK k p e (rseq n)) -
        ∑ j ∈ J₀ᶜ, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n)) =
        (J₀.card : ℂ) * ((rseq n : ℂ) * (radialN X p e i (rseq n) / radialY X p e i (rseq n))) := by
      rw [htr_r, hsplit, add_sub_cancel_right]
    rw [hsub_eq]
    have hr_ne : (rseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos n).ne'
    have hy_ne : radialY X p e i (rseq n) ≠ 0 := hr_reg n i
    field_simp [hr_ne, hy_ne]
  have hlhs : Tendsto (fun n => (J₀.card : ℂ) * (radialN X p e i (rseq n) * P (rseq n))) atTop
      (𝓝 ((J₀.card : ℂ) * (Complex.I * (α * q - β)))) :=
    (hJ_seq i hi).2.const_mul (J₀.card : ℂ)
  have hrhs : Tendsto (fun n =>
      ((radialY X p e i (rseq n) / (rseq n : ℂ)) * P (rseq n)) *
        (3 * ((rseq n : ℂ) * radialK k p e (rseq n)) -
          ∑ j ∈ J₀ᶜ, (rseq n : ℂ) * (radialN X p e j (rseq n) / radialY X p e j (rseq n))))
      atTop (𝓝 0) := by
    have hK_lim : Tendsto (fun n => 3 * ((rseq n : ℂ) * radialK k p e (rseq n))) atTop (𝓝 0) := by
      simpa using ((tendsto_mul_radialK hd).comp hr_nhdsGT).const_mul 3
    have hY_lim0 : Tendsto (fun n => (radialY X p e i (rseq n) / (rseq n : ℂ)) * P (rseq n))
        atTop (𝓝 0) := by
      have h0 : α * q + β = 0 := by dsimp [q]; field_simp [hα0]; ring
      have h1 := (hJ_seq i hi).1
      rwa [show radialAlpha k X p e R i * q + radialBeta k X p e R i = 0 from h0] at h1
    have hprod := hY_lim0.mul (hK_lim.sub hsum_compl)
    simpa using hprod
  have heq_lim : (J₀.card : ℂ) * (Complex.I * (α * q - β)) = 0 :=
    tendsto_nhds_unique hlhs (hrhs.congr fun n => (hid_seq n).symm)
  have hval : α * q - β = -2 * β := by
    dsimp [q]
    field_simp [hα0]
    ring
  rw [hval] at heq_lim
  have h2I_ne : Complex.I * (-2 * β) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hβ0)
  exact mul_ne_zero hJ₀_card_ne h2I_ne heq_lim

/-!
## Lemma 5.1 (`lem:w`), Nonvanishing on `(0, r₀)`, and Bounds Outside `J`
-/

theorem radial_ell_le_T_and_Y_div_r_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ η > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      η * radialEll k X p e R i r ≤ ‖radialT X p e i r‖ ∧
      η * radialEll k X p e R i r ≤ ‖radialY X p e i r / (r : ℂ)‖ := by
  rcases radial_ell_le_alpha_add_beta_trace hR he ht hd hi with ⟨η₀, hη₀, hev_lb⟩
  rcases radial_T_and_N_approx_on_J hR he ht hd hi with ⟨C₀, hC₀, hev_T⟩
  have hY_ev := Metric.tendsto_nhds.mp (tendsto_Y_div_r_approx_on_J hR he ht hd hi)
    (η₀ / 2) (half_pos hη₀)
  refine ⟨η₀ / 2, half_pos hη₀, ?_⟩
  have hsmall_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), C₀ * r ^ (1 / 2 : ℝ) ≤ η₀ / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos (div_pos (half_pos hη₀) hC₀) :
      0 < (η₀ / 2 / C₀) ^ 2)] with r hr
    have hsqrt : r ^ (1 / 2 : ℝ) ≤ η₀ / 2 / C₀ := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hr.2.le).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsqrt hC₀.le
    have hid : C₀ * (η₀ / 2 / C₀) = η₀ / 2 := by field_simp [hC₀.ne']
    linarith
  filter_upwards [hev_lb, hev_T, hY_ev, hsmall_r] with r hlb hT hY hCr
  have hell_pos := radialEll_pos hR he ht hd hi r
  constructor
  · have htri := norm_le_norm_sub_add
      (radialAlpha k X p e R i * radialPhase k p e R r +
        radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)
      (radialT X p e i r)
    rw [norm_sub_rev] at htri
    have h1 : C₀ * r ^ (1 / 2 : ℝ) * radialEll k X p e R i r ≤
        (η₀ / 2) * radialEll k X p e R i r :=
      mul_le_mul_of_nonneg_right hCr hell_pos.le
    linarith [hT.1]
  · rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hell_pos.le)] at hY
    have hY' : ‖radialY X p e i r / (r : ℂ) -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ ≤
        (η₀ / 2) * radialEll k X p e R i r :=
      ((div_lt_iff₀ hell_pos).mp hY).le
    have htri := norm_le_norm_sub_add
      (radialAlpha k X p e R i * radialPhase k p e R r +
        radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)
      (radialY X p e i r / (r : ℂ))
    rw [norm_sub_rev] at htri
    linarith

theorem eventually_radialY_ne_zero_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (i : Fin m) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), radialY X p e i r ≠ 0 := by
  by_cases hi : i ∈ radialJ X p e
  · rcases radial_ell_le_T_and_Y_div_r_trace hR he ht hd hi with ⟨η, hη, hev⟩
    filter_upwards [hev] with r hr
    have hpos : 0 < ‖radialY X p e i r / (r : ℂ)‖ :=
      lt_of_lt_of_le (mul_pos hη (radialEll_pos hR he ht hd hi r)) hr.2
    intro h0
    simp [h0] at hpos
  · have hne : radialYStar X p e i ≠ 0 := by rwa [mem_radialJ] at hi
    exact (tendsto_radialY hR he ht hd i).eventually_ne hne

theorem eventually_regular_radial_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), Regular X (p + e * (r : ℂ)) := by
  change ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), ∀ i, radialY X p e i r ≠ 0
  rw [Filter.eventually_all]
  exact eventually_radialY_ne_zero_trace hR he ht hd

theorem eventually_radialT_ne_zero_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), radialT X p e i r ≠ 0 := by
  rcases radial_ell_le_T_and_Y_div_r_trace hR he ht hd hi with ⟨η, hη, hev⟩
  filter_upwards [hev] with r hr
  exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hη (radialEll_pos hR he ht hd hi r)) hr.1)

/-- Lemma 5.1, part 1: `w_i(r) = r T_i(r) / Y_i(r) → 1` as `r → 0⁺` for `i ∈ radialJ`. -/
theorem tendsto_radialW_one_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    Tendsto (radialW X p e i) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases radial_ell_le_T_and_Y_div_r_trace hR he ht hd hi with ⟨η, hη, hev_lb⟩
  rcases radial_T_and_N_approx_on_J hR he ht hd hi with ⟨CT, _, hev_T⟩
  have hT_o : Tendsto (fun r : ℝ =>
      ‖radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ => CT * u ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul CT
    refine squeeze_zero' (Filter.Eventually.of_forall fun r =>
      div_nonneg (norm_nonneg _) (radialEll_pos hR he ht hd hi r).le) ?_ hpow
    filter_upwards [hev_T] with r hr
    exact (div_le_iff₀ (radialEll_pos hR he ht hd hi r)).mpr hr.1
  have hY_o := tendsto_Y_div_r_approx_on_J hR he ht hd hi
  have hrhs0 : Tendsto (fun r : ℝ =>
      (‖radialT X p e i r -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r +
      ‖radialY X p e i r / (r : ℂ) -
        (radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)‖ /
        radialEll k X p e R i r) / η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hT_o.add hY_o).div_const η
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hrhs0
  filter_upwards [hev_lb, eventually_radialY_ne_zero_trace hR he ht hd i,
    self_mem_nhdsWithin] with r hlb hy_ne (hr : 0 < r)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hid : radialW X p e i r - 1 =
      (radialT X p e i r - radialY X p e i r / (r : ℂ)) / (radialY X p e i r / (r : ℂ)) := by
    unfold radialW
    field_simp [hy_ne, hr_ne]
  rw [hid, norm_div]
  set S := radialAlpha k X p e R i * radialPhase k p e R r +
    radialBeta k X p e R i * (radialPhase k p e R r)⁻¹
  have hnum : ‖radialT X p e i r - radialY X p e i r / (r : ℂ)‖ ≤
      ‖radialT X p e i r - S‖ + ‖radialY X p e i r / (r : ℂ) - S‖ := by
    have h1 : radialT X p e i r - radialY X p e i r / (r : ℂ) =
        (radialT X p e i r - S) - (radialY X p e i r / (r : ℂ) - S) := by ring
    rw [h1]
    exact norm_sub_le _ _
  have hell_pos := radialEll_pos hR he ht hd hi r
  calc
    ‖radialT X p e i r - radialY X p e i r / (r : ℂ)‖ / ‖radialY X p e i r / (r : ℂ)‖
      ≤ (‖radialT X p e i r - S‖ + ‖radialY X p e i r / (r : ℂ) - S‖) /
          (η * radialEll k X p e R i r) :=
        div_le_div₀ (by positivity) hnum (mul_pos hη hell_pos) hlb.2
    _ = (‖radialT X p e i r - S‖ / radialEll k X p e R i r +
          ‖radialY X p e i r / (r : ℂ) - S‖ / radialEll k X p e R i r) / η := by
        field_simp [hη.ne', hell_pos.ne']

/-- Lemma 5.1, part 2: `‖N_i‖ + ‖α_i P‖ + ‖β_i P⁻¹‖ ≤ C ‖T_i‖` near `0⁺` for `i ∈ radialJ`. -/
theorem radial_norm_N_add_ell_le_T_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r‖ +
        ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
        ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ ≤
      C * ‖radialT X p e i r‖ := by
  rcases radial_ell_le_T_and_Y_div_r_trace hR he ht hd hi with ⟨η, hη, hev_lb⟩
  rcases radial_subinterval_ell_bounds hR he ht hd hi with ⟨r₁, hr₁, hsub⟩
  refine ⟨3 / η, div_pos (by positivity) hη, ?_⟩
  filter_upwards [hev_lb, Ioo_mem_nhdsGT hr₁.1] with r hlb hr
  have hN : ‖radialN X p e i r‖ ≤ 2 * radialEll k X p e R i r := by
    have hb := (hsub hr.1 le_rfl hr.2.le).2.1
    rw [div_self hr.1.ne', Real.one_rpow, mul_one] at hb
    exact hb
  have hsum : ‖radialN X p e i r‖ +
      ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
      ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ ≤
      3 * radialEll k X p e R i r := by
    unfold radialEll at hN ⊢
    linarith
  have hell_le : radialEll k X p e R i r ≤ (1 / η) * ‖radialT X p e i r‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hη]
    exact hlb.1
  calc
    ‖radialN X p e i r‖ +
        ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
        ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖
      ≤ 3 * radialEll k X p e R i r := hsum
    _ ≤ 3 * ((1 / η) * ‖radialT X p e i r‖) := mul_le_mul_of_nonneg_left hell_le (by positivity)
    _ = (3 / η) * ‖radialT X p e i r‖ := by ring

/-- Lemma 5.1, part 3: integral bound for `‖w_i(r) - 1‖` on `radialJ`. -/
theorem radialW_sub_one_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun ρ => (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) volume 0 r ∧
      ‖radialW X p e i r - 1‖ ≤
        C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) +
          C * r ^ 2 := by
  rcases radial_ell_le_T_and_Y_div_r_trace hR he ht hd hi with ⟨η, hη, hev_lb⟩
  rcases radial_subinterval_ell_bounds hR he ht hd hi with ⟨r₁, hr₁, hsub⟩
  have hw_le2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialW X p e i r‖ ≤ 2 := by
    have hlim := Metric.tendsto_nhds.mp (tendsto_radialW_one_trace hR he ht hd hi) 1 zero_lt_one
    filter_upwards [hlim] with r hr
    rw [dist_eq_norm] at hr
    have htri := norm_le_norm_sub_add (radialW X p e i r) 1
    rw [norm_one] at htri
    linarith
  have hK1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * ‖radialK k p e r‖ ≤ 1 := by
    have hlim := Metric.tendsto_nhds.mp (tendsto_mul_norm_radialK hd) 1 zero_lt_one
    filter_upwards [hlim, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr0.le (norm_nonneg _))] at hr
    exact hr.le
  rcases exists_Ioo_of_eventually_nhdsGT hK1 with ⟨δK, hδK, hbK1⟩
  set r₂ := min r₁ (δK / 2)
  have hr₂pos : 0 < r₂ := lt_min hr₁.1 (half_pos hδK)
  set C := (8 * (‖c‖ + 1)) / η
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hev_lb, hw_le2, eventually_radialY_ne_zero_trace hR he ht hd i,
    eventually_radialT_ne_zero_trace hR he ht hd hi, Ioo_mem_nhdsGT hr₂pos] with
    r hlb hw2 hy_ne hT_ne hr
  have hr0 : 0 < r := hr.1
  have hrr₁ : r ≤ r₁ := hr.2.le.trans (min_le_left _ _)
  have h_2R : r < 2 * R := lt_of_le_of_lt hrr₁ (hr₁.2.trans (by linarith))
  set g_r : ℝ → ℝ := fun ρ => (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖
  have hg_cont : ContinuousOn g_r (Ioc 0 r) := by
    have hsub_Ioc : Ioc (0 : ℝ) r ⊆ Ioo (0 : ℝ) (2 * R) := fun ρ hρ =>
      ⟨hρ.1, lt_of_le_of_lt hρ.2 h_2R⟩
    have hK_cont := ((continuousOn_radialK he ht).mono hsub_Ioc).norm
    have hpow_cont : ContinuousOn (fun ρ : ℝ => (r * ρ) ^ (1 / 2 : ℝ)) (Ioc 0 r) :=
      ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr (by norm_num)).continuousOn
    exact hpow_cont.mul hK_cont
  have hg_int : IntervalIntegrable g_r volume 0 r := by
    have hdom : IntervalIntegrable (fun ρ : ℝ => r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)))
        volume 0 r :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul
        (r ^ (1 / 2 : ℝ))
    refine hdom.mono_fun' ?_ ?_
    · rw [uIoc_of_le hr0.le]
      exact hg_cont.aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hr0.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hρ_δK : ρ < δK :=
        lt_of_le_of_lt (hρ.2.trans hr.2.le) ((min_le_right _ _).trans_lt (half_lt_self hδK))
      have hKρ : ρ * ‖radialK k p e ρ‖ ≤ 1 := hbK1 ρ ⟨hρ.1, hρ_δK⟩
      have hgnn : 0 ≤ g_r ρ :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg hr0.le hρ.1.le) _) (norm_nonneg _)
      rw [Real.norm_of_nonneg hgnn]
      dsimp [g_r]
      rw [Real.mul_rpow hr0.le hρ.1.le]
      have hρ_split : ρ ^ (1 / 2 : ℝ) = ρ * ρ ^ (-(1 / 2 : ℝ)) := by
        calc
          ρ ^ (1 / 2 : ℝ) = ρ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by norm_num
          _ = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_add hρ.1 1 (-(1 / 2))
          _ = ρ * ρ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      rw [hρ_split]
      calc
        r ^ (1 / 2 : ℝ) * (ρ * ρ ^ (-(1 / 2 : ℝ))) * ‖radialK k p e ρ‖
          = r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) * (ρ * ‖radialK k p e ρ‖) := by ring
        _ ≤ r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hKρ
            (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hρ.1.le _))
        _ = r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := mul_one _
  refine ⟨hg_int, ?_⟩
  have hY_lower : (1 / 2 : ℝ) * r * ‖radialT X p e i r‖ ≤ ‖radialY X p e i r‖ := by
    have hw : r * ‖radialT X p e i r‖ / ‖radialY X p e i r‖ ≤ 2 := by
      simpa [radialW, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] using hw2
    have hY_pos : 0 < ‖radialY X p e i r‖ := norm_pos_iff.mpr hy_ne
    have h1 := (div_le_iff₀ hY_pos).mp hw
    linarith
  have hell_le_T : radialEll k X p e R i r ≤ (1 / η) * ‖radialT X p e i r‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hη]
    exact hlb.1
  set D : ℝ → ℂ := fun u => (u : ℂ) * radialT X p e i u - radialY X p e i u
  set a₁ : ℝ := (2 / η) * ‖radialT X p e i r‖
  set a₂ : ℝ := (4 * ‖c‖ / η) * ‖radialT X p e i r‖
  have ha₁_nn : 0 ≤ a₁ := by positivity
  have ha₂_nn : 0 ≤ a₂ := by positivity
  set B_val : ℝ := a₁ * (∫ ρ in (0 : ℝ)..r, g_r ρ) + a₂ * r ^ 3
  have hD_sub_le : ∀ s ∈ Ioo (0 : ℝ) r, ‖D r - D s‖ ≤ B_val := by
    intro s hs
    have hsub_sr : [[s, r]] ⊆ Ioo (0 : ℝ) (2 * R) :=
      uIcc_subset_Ioo_of_mem ⟨hs.1, hs.2.trans h_2R⟩ ⟨hr0, h_2R⟩
    set F : ℝ → ℂ := fun ρ =>
      (ρ : ℂ) * (radialK k p e ρ * radialN X p e i ρ - e ^ 2 * c * radialY X p e i ρ)
    have hF_cont : ContinuousOn F [[s, r]] := by
      have h1 : ContinuousOn (fun ρ : ℝ => (ρ : ℂ)) [[s, r]] :=
        Complex.continuous_ofReal.continuousOn
      have h2 := (continuousOn_radialK he ht).mono hsub_sr
      have h3 : ContinuousOn (radialN X p e i) [[s, r]] :=
        fun u hu => (hasDerivAt_radialN he ht i (hsub_sr hu)).continuousAt.continuousWithinAt
      have h4 : ContinuousOn (radialY X p e i) [[s, r]] :=
        fun u hu => (hasDerivAt_radialY he ht i (hsub_sr hu)).continuousAt.continuousWithinAt
      exact h1.mul ((h2.mul h3).sub (continuousOn_const.mul h4))
    have hftc : ∫ ρ in s..r, F ρ = D r - D s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ => hasDerivAt_mul_T_sub_Y he ht i (hsub_sr hρ))
        hF_cont.intervalIntegrable
    rw [← hftc]
    have hnorm_int := intervalIntegral.norm_integral_le_integral_norm hs.2.le
      (μ := volume) (f := F)
    refine hnorm_int.trans ?_
    have hpt : ∀ ρ ∈ Icc s r, ‖F ρ‖ ≤ a₁ * g_r ρ + a₂ * r ^ 2 := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hs.1 hρ.1
      have hρ_sub := hsub hρ0 hρ.2 hrr₁
      have he2Y : ‖e ^ 2 * c * radialY X p e i ρ‖ = ‖c‖ * ‖radialY X p e i ρ‖ := by
        rw [norm_mul, norm_mul, norm_pow, he, one_pow, one_mul]
      have hρ_mul_rpow : ρ * (r / ρ) ^ (1 / 2 : ℝ) = (r * ρ) ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hr0.le (inv_nonneg.mpr hρ0.le),
          Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le, Real.mul_rpow hr0.le hρ0.le]
        have hρ_id : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) := by
          calc
            ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = ρ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hρ0 1 (-(1 / 2))).symm
            _ = ρ ^ (1 / 2 : ℝ) := by norm_num
        calc
          ρ * (r ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)))
            = r ^ (1 / 2 : ℝ) * (ρ * ρ ^ (-(1 / 2 : ℝ))) := by ring
          _ = r ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by rw [hρ_id]
      have hrρ_le_r : (r * ρ) ^ (1 / 2 : ℝ) ≤ r := by
        have h1 : r * ρ ≤ r ^ 2 := by nlinarith [hρ.2]
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr0.le)
      have hρ_r2 : ρ * (ρ * (r / ρ) ^ (1 / 2 : ℝ)) ≤ r ^ 2 := by
        rw [hρ_mul_rpow]
        calc
          ρ * (r * ρ) ^ (1 / 2 : ℝ) ≤ r * r :=
            mul_le_mul hρ.2 hrρ_le_r (Real.rpow_nonneg (mul_nonneg hr0.le hρ0.le) _) hr0.le
          _ = r ^ 2 := (sq r).symm
      have hN_le : ρ * ‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ ≤ a₁ * g_r ρ := by
        calc
          ρ * ‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖
            ≤ ρ * ‖radialK k p e ρ‖ * (2 * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r) :=
              mul_le_mul_of_nonneg_left hρ_sub.2.1 (mul_nonneg hρ0.le (norm_nonneg _))
          _ = 2 * radialEll k X p e R i r * ((ρ * (r / ρ) ^ (1 / 2 : ℝ)) * ‖radialK k p e ρ‖) := by
              ring
          _ = (2 * radialEll k X p e R i r) * g_r ρ := by rw [hρ_mul_rpow]
          _ ≤ (2 * ((1 / η) * ‖radialT X p e i r‖)) * g_r ρ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell_le_T (by positivity))
                (mul_nonneg (Real.rpow_nonneg (mul_nonneg hr0.le hρ0.le) _) (norm_nonneg _))
          _ = a₁ * g_r ρ := by dsimp [a₁]; ring
      have hY_le : ρ * ‖c‖ * ‖radialY X p e i ρ‖ ≤ a₂ * r ^ 2 := by
        calc
          ρ * ‖c‖ * ‖radialY X p e i ρ‖
            ≤ ρ * ‖c‖ * (4 * ρ * (r / ρ) ^ (1 / 2 : ℝ) * radialEll k X p e R i r) :=
              mul_le_mul_of_nonneg_left hρ_sub.2.2 (mul_nonneg hρ0.le (norm_nonneg _))
          _ = (4 * ‖c‖ * radialEll k X p e R i r) * (ρ * (ρ * (r / ρ) ^ (1 / 2 : ℝ))) := by ring
          _ ≤ (4 * ‖c‖ * ((1 / η) * ‖radialT X p e i r‖)) * r ^ 2 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hell_le_T (by positivity))
                hρ_r2
                (mul_nonneg hρ0.le
                  (mul_nonneg hρ0.le (Real.rpow_nonneg (div_nonneg hr0.le hρ0.le) _)))
                (by positivity)
          _ = a₂ * r ^ 2 := by dsimp [a₂]; ring
      calc
        ‖F ρ‖ = ρ * ‖radialK k p e ρ * radialN X p e i ρ - e ^ 2 * c * radialY X p e i ρ‖ := by
          dsimp [F]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        _ ≤ ρ * (‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ + ‖c‖ * ‖radialY X p e i ρ‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hρ0.le
          calc
            ‖radialK k p e ρ * radialN X p e i ρ - e ^ 2 * c * radialY X p e i ρ‖
              ≤ ‖radialK k p e ρ * radialN X p e i ρ‖ + ‖e ^ 2 * c * radialY X p e i ρ‖ :=
                norm_sub_le _ _
            _ = ‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ + ‖c‖ * ‖radialY X p e i ρ‖ := by
                rw [norm_mul (radialK k p e ρ), he2Y]
        _ = ρ * ‖radialK k p e ρ‖ * ‖radialN X p e i ρ‖ + ρ * ‖c‖ * ‖radialY X p e i ρ‖ := by ring
        _ ≤ a₁ * g_r ρ + a₂ * r ^ 2 := add_le_add hN_le hY_le
    have hg_sr_int : IntervalIntegrable g_r volume s r := by
      refine (hg_cont.mono ?_).intervalIntegrable
      rw [uIcc_of_le hs.2.le]
      exact fun ρ hρ => ⟨lt_of_lt_of_le hs.1 hρ.1, hρ.2⟩
    have hrhs_int : IntervalIntegrable (fun ρ => a₁ * g_r ρ + a₂ * r ^ 2) volume s r :=
      (hg_sr_int.const_mul a₁).add intervalIntegrable_const
    have hmono1 := intervalIntegral.integral_mono_on hs.2.le
      hF_cont.norm.intervalIntegrable hrhs_int hpt
    have hsplit_int : ∫ ρ in s..r, (a₁ * g_r ρ + a₂ * r ^ 2) =
        a₁ * (∫ ρ in s..r, g_r ρ) + a₂ * r ^ 2 * (r - s) := by
      rw [intervalIntegral.integral_add (hg_sr_int.const_mul a₁) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hg_nn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] g_r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hr0.le hρ.1.le) _) (norm_nonneg _)
    have hg_mono : ∫ ρ in s..r, g_r ρ ≤ ∫ ρ in (0 : ℝ)..r, g_r ρ :=
      intervalIntegral.integral_mono_interval hs.1.le hs.2.le le_rfl hg_nn_ae hg_int
    have hrs_le : a₂ * r ^ 2 * (r - s) ≤ a₂ * r ^ 3 := by
      have h1 : r - s ≤ r := by linarith [hs.1]
      calc
        a₂ * r ^ 2 * (r - s) ≤ a₂ * r ^ 2 * r :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg ha₂_nn (sq_nonneg r))
        _ = a₂ * r ^ 3 := by ring
    calc
      ∫ ρ in s..r, ‖F ρ‖ ≤ ∫ ρ in s..r, (a₁ * g_r ρ + a₂ * r ^ 2) := hmono1
      _ = a₁ * (∫ ρ in s..r, g_r ρ) + a₂ * r ^ 2 * (r - s) := hsplit_int
      _ ≤ a₁ * (∫ ρ in (0 : ℝ)..r, g_r ρ) + a₂ * r ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hg_mono ha₁_nn) hrs_le
  have hDr_le : ‖D r‖ ≤ B_val := by
    have hlhs : Tendsto (fun s => ‖D r - D s‖) (𝓝[>] 0) (𝓝 ‖D r - 0‖) :=
      (tendsto_const_nhds.sub (tendsto_mul_T_sub_Y_zero hR he ht hd hi)).norm
    rw [sub_zero] at hlhs
    exact le_of_tendsto hlhs (Filter.Eventually.mono (Ioo_mem_nhdsGT hr0) hD_sub_le)
  -- 3. Divide by `‖Y_i(r)‖ ≥ (1/2) * r * ‖T_i(r)‖`:
  have hw_id : ‖radialW X p e i r - 1‖ = ‖D r‖ / ‖radialY X p e i r‖ := by
    have h1 : radialW X p e i r - 1 = D r / radialY X p e i r := by
      dsimp [radialW, D]
      field_simp [hy_ne]
    rw [h1, norm_div]
  rw [hw_id]
  have hT_pos : 0 < ‖radialT X p e i r‖ := norm_pos_iff.mpr hT_ne
  have hden_pos : 0 < (1 / 2 : ℝ) * r * ‖radialT X p e i r‖ := by positivity
  have hint_nn : 0 ≤ ∫ ρ in (0 : ℝ)..r, g_r ρ :=
    intervalIntegral.integral_nonneg hr0.le fun ρ hρ =>
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hr0.le hρ.1) _) (norm_nonneg _)
  calc
    ‖D r‖ / ‖radialY X p e i r‖
      ≤ B_val / ((1 / 2 : ℝ) * r * ‖radialT X p e i r‖) :=
        div_le_div₀ (by positivity) hDr_le hden_pos hY_lower
    _ = (4 / η) * r⁻¹ * (∫ ρ in (0 : ℝ)..r, g_r ρ) + (8 * ‖c‖ / η) * r ^ 2 := by
        dsimp [B_val, a₁, a₂]
        field_simp [hη.ne', hr0.ne', hT_pos.ne']
        ring
    _ ≤ C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, g_r ρ) + C * r ^ 2 := by
        have h1 : 4 / η ≤ C := by
          dsimp [C]
          exact div_le_div_of_nonneg_right (by linarith [norm_nonneg c]) hη.le
        have h2 : 8 * ‖c‖ / η ≤ C := by
          dsimp [C]
          exact div_le_div_of_nonneg_right (by linarith) hη.le
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr0.le))
            hint_nn)
          (mul_le_mul_of_nonneg_right h2 (sq_nonneg r))

/-- Resulting bound on `N_i / Y_i` for `i ∈ radialJ`: `‖N_i(r) / Y_i(r)‖ ≤ C * r⁻¹`. -/
theorem radial_norm_N_div_Y_le_inv_r_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r / radialY X p e i r‖ ≤ C * r⁻¹ := by
  rcases radial_norm_N_add_ell_le_T_trace hR he ht hd hi with ⟨C₀, hC₀, hev_N⟩
  have hw_le2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialW X p e i r‖ ≤ 2 := by
    have hlim := Metric.tendsto_nhds.mp (tendsto_radialW_one_trace hR he ht hd hi) 1 zero_lt_one
    filter_upwards [hlim] with r hr
    rw [dist_eq_norm] at hr
    have htri := norm_le_norm_sub_add (radialW X p e i r) 1
    rw [norm_one] at htri
    linarith
  refine ⟨2 * C₀, by positivity, ?_⟩
  filter_upwards [hev_N, hw_le2, eventually_radialY_ne_zero_trace hR he ht hd i,
    eventually_radialT_ne_zero_trace hR he ht hd hi, self_mem_nhdsWithin] with
    r hN hw2 hy_ne hT_ne (hr0 : 0 < r)
  have hY_lower : (1 / 2 : ℝ) * r * ‖radialT X p e i r‖ ≤ ‖radialY X p e i r‖ := by
    have hw : r * ‖radialT X p e i r‖ / ‖radialY X p e i r‖ ≤ 2 := by
      simpa [radialW, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] using hw2
    have hY_pos : 0 < ‖radialY X p e i r‖ := norm_pos_iff.mpr hy_ne
    have h1 := (div_le_iff₀ hY_pos).mp hw
    linarith
  have hN_le : ‖radialN X p e i r‖ ≤ C₀ * ‖radialT X p e i r‖ := by
    linarith [norm_nonneg (radialAlpha k X p e R i * radialPhase k p e R r),
      norm_nonneg (radialBeta k X p e R i * (radialPhase k p e R r)⁻¹)]
  have hT_pos : 0 < ‖radialT X p e i r‖ := norm_pos_iff.mpr hT_ne
  rw [norm_div]
  calc
    ‖radialN X p e i r‖ / ‖radialY X p e i r‖
      ≤ (C₀ * ‖radialT X p e i r‖) / ((1 / 2 : ℝ) * r * ‖radialT X p e i r‖) :=
        div_le_div₀ (by positivity) hN_le (by positivity) hY_lower
    _ = (2 * C₀) * r⁻¹ := by
        field_simp [hr0.ne', hT_pos.ne']

/-!
## Bounds Outside `radialJ` (`O(r^(-η))` and `w_i = O(r^(1-η))`)
-/

theorem radial_not_mem_J_N_div_Y_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r / radialY X p e i r‖ ≤ C * r ^ (-η) := by
  have hy_ne : radialYStar X p e i ≠ 0 := by rwa [mem_radialJ] at hi
  have hy_pos : 0 < ‖radialYStar X p e i‖ := norm_pos_iff.mpr hy_ne
  have hev_Y : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialYStar X p e i‖ / 2 ≤ ‖radialY X p e i r‖ := by
    have hlim := Metric.tendsto_nhds.mp (tendsto_radialY hR he ht hd i)
      (‖radialYStar X p e i‖ / 2) (half_pos hy_pos)
    filter_upwards [hlim] with r hr
    rw [dist_eq_norm, norm_sub_rev] at hr
    have htri := norm_le_norm_sub_add (radialYStar X p e i) (radialY X p e i r)
    linarith
  rcases radialTriple_bound hR he ht hd hη i with ⟨CN, hCN, hev_N⟩
  refine ⟨2 * CN / ‖radialYStar X p e i‖, by positivity, ?_⟩
  filter_upwards [hev_Y, hev_N, self_mem_nhdsWithin] with r hY hN (hr0 : 0 < r)
  rw [norm_div]
  calc
    ‖radialN X p e i r‖ / ‖radialY X p e i r‖
      ≤ (CN * r ^ (-η)) / (‖radialYStar X p e i‖ / 2) :=
        div_le_div₀ (mul_nonneg hCN.le (Real.rpow_nonneg hr0.le _)) hN.2.2 (half_pos hy_pos) hY
    _ = (2 * CN / ‖radialYStar X p e i‖) * r ^ (-η) := by
        field_simp [hy_pos.ne']

theorem radial_not_mem_J_T_div_Y_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialT X p e i r / radialY X p e i r‖ ≤ C * r ^ (-η) := by
  have hy_ne : radialYStar X p e i ≠ 0 := by rwa [mem_radialJ] at hi
  have hy_pos : 0 < ‖radialYStar X p e i‖ := norm_pos_iff.mpr hy_ne
  have hev_Y : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialYStar X p e i‖ / 2 ≤ ‖radialY X p e i r‖ := by
    have hlim := Metric.tendsto_nhds.mp (tendsto_radialY hR he ht hd i)
      (‖radialYStar X p e i‖ / 2) (half_pos hy_pos)
    filter_upwards [hlim] with r hr
    rw [dist_eq_norm, norm_sub_rev] at hr
    have htri := norm_le_norm_sub_add (radialYStar X p e i) (radialY X p e i r)
    linarith
  rcases radialTriple_bound hR he ht hd hη i with ⟨CT, hCT, hev_T⟩
  refine ⟨2 * CT / ‖radialYStar X p e i‖, by positivity, ?_⟩
  filter_upwards [hev_Y, hev_T, self_mem_nhdsWithin] with r hY hT (hr0 : 0 < r)
  rw [norm_div]
  calc
    ‖radialT X p e i r‖ / ‖radialY X p e i r‖
      ≤ (CT * r ^ (-η)) / (‖radialYStar X p e i‖ / 2) :=
        div_le_div₀ (mul_nonneg hCT.le (Real.rpow_nonneg hr0.le _)) hT.2.1 (half_pos hy_pos) hY
    _ = (2 * CT / ‖radialYStar X p e i‖) * r ^ (-η) := by
        field_simp [hy_pos.ne']

theorem radial_not_mem_J_W_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialW X p e i r‖ ≤ C * r ^ (1 - η) := by
  rcases radial_not_mem_J_T_div_Y_bound_trace hR he ht hd hi hη with ⟨C, hC, hev⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hw : ‖radialW X p e i r‖ = r * ‖radialT X p e i r / radialY X p e i r‖ := by
    rw [radialW, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  rw [hw]
  calc
    r * ‖radialT X p e i r / radialY X p e i r‖
      ≤ r * (C * r ^ (-η)) := mul_le_mul_of_nonneg_left hr hr0.le
    _ = C * (r ^ (1 : ℝ) * r ^ (-η)) := by rw [Real.rpow_one]; ring
    _ = C * r ^ (1 - η) := by rw [← Real.rpow_add hr0, sub_eq_add_neg]

theorem tendsto_radialW_zero_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) {i : Fin m} (hi : i ∉ radialJ X p e) :
    Tendsto (radialW X p e i) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rcases radial_not_mem_J_W_bound_trace hR he ht hd hi (by norm_num : (0 : ℝ) < 1 / 2) with
    ⟨C, _, hev⟩
  have hpow : Tendsto (fun u : ℝ => C * u ^ (1 - (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub]
    have h0 : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul C
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev hpow

/-!
## Convergent Triple Conclusions under Integrability or Boundedness of `K` (and `J = ∅`)
-/

theorem tendsto_radialPhase_of_intervalIntegrable_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R r₀ : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr₀ : 0 < r₀) (hint : IntervalIntegrable (radialK k p e) volume 0 r₀) :
    Tendsto (radialPhase k p e R) (𝓝[>] 0) (𝓝 (radialPhase k p e R 0)) ∧
      radialPhase k p e R 0 ≠ 0 := by
  refine ⟨?_, radialPhase_ne_zero k p e R 0⟩
  set r₁ := min r₀ R
  have hr₁_pos : 0 < r₁ := lt_min hr₀ hR
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_R : r₁ ≤ R := min_le_right _ _
  have hint_0r₁ : IntervalIntegrable (radialK k p e) volume 0 r₁ :=
    hint.mono_set (by rw [uIcc_of_le hr₁_pos.le, uIcc_of_le hr₀.le]; exact Icc_subset_Icc_right hr₁_le_r₀)
  have hint_r₁R : IntervalIntegrable (radialK k p e) volume r₁ R := by
    have hsub : [[r₁, R]] ⊆ Ioo (0 : ℝ) (2 * R) :=
      uIcc_subset_Ioo_of_mem ⟨hr₁_pos, hr₁_le_R.trans_lt (by linarith)⟩ ⟨hR, by linarith⟩
    exact ((continuousOn_radialK he ht).mono hsub).intervalIntegrable
  have hint_0R : IntervalIntegrable (radialK k p e) volume 0 R :=
    hint_0r₁.trans hint_r₁R
  have hcont_prim : ContinuousOn (fun r => ∫ ρ in R..r, radialK k p e ρ) [[0, R]] :=
    intervalIntegral.continuousOn_primitive_interval' hint_0R right_mem_uIcc
  have h0_mem : (0 : ℝ) ∈ [[0, R]] := left_mem_uIcc
  have hcont_within : ContinuousWithinAt (fun r => ∫ ρ in R..r, radialK k p e ρ) (Ioi 0) 0 := by
    have h1 := (hcont_prim 0 h0_mem).mono (show Ioo (0 : ℝ) R ⊆ [[0, R]] by
      rw [uIcc_of_le hR.le]; exact Ioo_subset_Icc_self)
    rw [ContinuousWithinAt] at h1 ⊢
    have hnhds : 𝓝[Ioo 0 R] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
      have hset : Ioo (0 : ℝ) R = Ioi 0 ∩ Iio R := by
        ext x; simp [Ioo, Ioi, Iio]
      rw [hset]
      exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hR))
    rwa [hnhds] at h1
  have hexp_cont : Continuous fun z : ℂ => Complex.exp (Complex.I * z) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  exact (hexp_cont.tendsto _).comp hcont_within.tendsto

theorem tendsto_radialTriple_of_intervalIntegrable_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R r₀ : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hr₀ : 0 < r₀) (hint : IntervalIntegrable (radialK k p e) volume 0 r₀) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) := by
  have hP := tendsto_radialPhase_of_intervalIntegrable_trace hR he ht hr₀ hint
  set P₀ := radialPhase k p e R 0
  have hPinv : Tendsto (fun r => (radialPhase k p e R r)⁻¹) (𝓝[>] 0) (𝓝 P₀⁻¹) :=
    hP.1.inv₀ hP.2
  have hα := tendsto_radialAlpha hR he ht hd i
  have hβ := tendsto_radialBeta hR he ht hd i
  set τ₀ := radialAlpha k X p e R i * P₀ + radialBeta k X p e R i * P₀⁻¹
  set ν₀ := Complex.I * (radialAlpha k X p e R i * P₀ - radialBeta k X p e R i * P₀⁻¹)
  have hT_lim : Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 τ₀) := by
    have h1 := (hα.mul hP.1).add (hβ.mul hPinv)
    refine h1.congr fun r => ?_
    exact (sol_recover_t (radialPhase k p e R) (radialT X p e i) (radialN X p e i) r
      (radialPhase_ne_zero k p e R r)).symm
  have hN_lim : Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 ν₀) := by
    have h1 := ((hα.mul hP.1).sub (hβ.mul hPinv)).const_mul Complex.I
    refine h1.congr fun r => ?_
    exact (sol_recover_n (radialPhase k p e R) (radialT X p e i) (radialN X p e i) r
      (radialPhase_ne_zero k p e R r)).symm
  have hT_eq : radialTStar X p e i = τ₀ := by
    rw [radialTStar, hT_lim.limUnder_eq]
  have hN_eq : radialNStar X p e i = ν₀ := by
    rw [radialNStar, hN_lim.limUnder_eq]
  refine ⟨tendsto_radialY hR he ht hd i, hT_eq ▸ hT_lim, hN_eq ▸ hN_lim, ?_⟩
  intro hy0
  have hi : i ∈ radialJ X p e := mem_radialJ.mpr hy0
  rcases radial_norm_N_add_ell_le_T_trace hR he ht hd hi with ⟨C, _, hev⟩
  have hlhs_lim : Tendsto (fun r =>
      ‖radialN X p e i r‖ +
        ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
        ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖) (𝓝[>] 0)
      (𝓝 (‖ν₀‖ + ‖radialAlpha k X p e R i * P₀‖ + ‖radialBeta k X p e R i * P₀⁻¹‖)) :=
    ((hN_lim.norm).add ((hP.1.const_mul _).norm)).add ((hPinv.const_mul _).norm)
  have hrhs_lim : Tendsto (fun r => C * ‖radialT X p e i r‖) (𝓝[>] 0)
      (𝓝 (C * ‖radialTStar X p e i‖)) :=
    ((hT_eq ▸ hT_lim).norm).const_mul C
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  have hpos : 0 < ‖radialAlpha k X p e R i * P₀‖ + ‖radialBeta k X p e R i * P₀⁻¹‖ :=
    radialEll_pos hR he ht hd hi 0
  have hC_T_pos : 0 < C * ‖radialTStar X p e i‖ := by
    linarith [norm_nonneg ν₀]
  intro hT0
  simp [hT0] at hC_T_pos

theorem intervalIntegrable_radialK_of_rpow_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R C θ : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hθ : θ < 1) (hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ C * r ^ (-θ)) :
    ∃ r₀ ∈ Ioo (0 : ℝ) R, IntervalIntegrable (radialK k p e) volume 0 r₀ := by
  rcases exists_Ioo_of_eventually_nhdsGT hev with ⟨δ, hδ, hb⟩
  set r₀ := min (R / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hR) (half_pos hδ)
  have hr₀_lt_R : r₀ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt_R⟩, ?_⟩
  set C' := max C 0
  have hdom : IntervalIntegrable (fun u : ℝ => C' * u ^ (-θ)) volume 0 r₀ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -θ)).const_mul C'
  refine hdom.mono_fun' ?_ ?_
  · rw [uIoc_of_le hr₀_pos.le]
    have hsub : Ioc (0 : ℝ) r₀ ⊆ Ioo (0 : ℝ) (2 * R) := fun u hu =>
      ⟨hu.1, lt_of_le_of_lt hu.2 (hr₀_lt_R.trans (by linarith))⟩
    exact ((continuousOn_radialK he ht).mono hsub).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hr₀_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_δ : u < δ :=
      lt_of_le_of_lt hu.2 ((min_le_right _ _).trans_lt (half_lt_self hδ))
    calc
      ‖radialK k p e u‖ ≤ C * u ^ (-θ) := hb u ⟨hu.1, hu_δ⟩
      _ ≤ C' * u ^ (-θ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _)

theorem tendsto_radialTriple_of_integrableOn_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R r₀ : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hr₀ : 0 < r₀) (hint : IntegrableOn (radialK k p e) (Ioo 0 r₀) volume) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) := by
  have hint_Ioc : IntegrableOn (radialK k p e) (Ioc 0 r₀) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_iv : IntervalIntegrable (radialK k p e) volume 0 r₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).mpr hint_Ioc
  exact tendsto_radialTriple_of_intervalIntegrable_trace hR he ht hd hr₀ hint_iv i

theorem tendsto_radialTriple_of_bounded_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R M : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) := by
  have hrpow : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M * r ^ (-(0 : ℝ)) := by
    filter_upwards [hb] with r hr
    simpa using hr
  rcases intervalIntegrable_radialK_of_rpow_bound_trace hR he ht zero_lt_one hrpow with
    ⟨r₀, hr₀, hint⟩
  exact tendsto_radialTriple_of_intervalIntegrable_trace hR he ht hd hr₀.1 hint i

/-- Under boundedness of `radialK` near `0⁺`, the triples converge at rate `O(r)`. -/
theorem radialTriple_sub_star_le_of_bounded_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R M : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r - radialYStar X p e i‖ ≤ C * r ∧
      ‖radialT X p e i r - radialTStar X p e i‖ ≤ C * r ∧
      ‖radialN X p e i r - radialNStar X p e i‖ ≤ C * r := by
  have hconv := tendsto_radialTriple_of_bounded_trace hR he ht hd hb i
  have hY_bdd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialY X p e i r‖ ≤ ‖radialYStar X p e i‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hconv.1 1 zero_lt_one] with r hr
    rw [dist_eq_norm] at hr
    linarith [norm_le_norm_sub_add (radialY X p e i r) (radialYStar X p e i)]
  have hT_bdd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialT X p e i r‖ ≤ ‖radialTStar X p e i‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hconv.2.1 1 zero_lt_one] with r hr
    rw [dist_eq_norm] at hr
    linarith [norm_le_norm_sub_add (radialT X p e i r) (radialTStar X p e i)]
  have hN_bdd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialN X p e i r‖ ≤ ‖radialNStar X p e i‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hconv.2.2.1 1 zero_lt_one] with r hr
    rw [dist_eq_norm] at hr
    linarith [norm_le_norm_sub_add (radialN X p e i r) (radialNStar X p e i)]
  rcases exists_Ioo_of_eventually_nhdsGT ((hb.and hY_bdd).and (hT_bdd.and hN_bdd)) with
    ⟨δ, hδ, hall⟩
  set r₁ := min R δ
  have hr₁_pos : 0 < r₁ := lt_min hR hδ
  have hr₁_2R : r₁ ≤ 2 * R := (min_le_left _ _).trans (by linarith)
  set M' := max M 0
  set C := (M' + ‖c‖ + 1) *
    (‖radialYStar X p e i‖ + ‖radialTStar X p e i‖ + ‖radialNStar X p e i‖ + 3)
  have hCpos : 0 < C := by positivity
  rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₁_pos hCpos.le
    (by norm_num : (-1 : ℝ) < 0)
    (fun u hu => hasDerivAt_radialY he ht i ⟨hu.1, hu.2.trans_le hr₁_2R⟩)
    (fun u hu => by
      have hu' := hall u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      rw [Real.rpow_zero, mul_one]
      have h1 : 1 ≤ M' + ‖c‖ + 1 := by dsimp [M']; linarith [le_max_right M 0, norm_nonneg c]
      have h2 : ‖radialT X p e i u‖ ≤
          ‖radialYStar X p e i‖ + ‖radialTStar X p e i‖ + ‖radialNStar X p e i‖ + 3 := by
        linarith [hu'.2.1, norm_nonneg (radialYStar X p e i), norm_nonneg (radialNStar X p e i)]
      calc
        ‖radialT X p e i u‖ = 1 * ‖radialT X p e i u‖ := (one_mul _).symm
        _ ≤ C := mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    with ⟨Ly, hLy, hbLy⟩
  rw [tendsto_nhds_unique hLy hconv.1] at hbLy
  rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₁_pos hCpos.le
    (by norm_num : (-1 : ℝ) < 0)
    (fun u hu => hasDerivAt_radialT he ht i ⟨hu.1, hu.2.trans_le hr₁_2R⟩)
    (fun u hu => by
      have hu' := hall u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      rw [Real.rpow_zero, mul_one]
      have he2 : ‖e ^ 2 * c * radialY X p e i u‖ = ‖c‖ * ‖radialY X p e i u‖ := by
        rw [norm_mul, norm_mul, norm_pow, he, one_pow, one_mul]
      have hK_le : ‖radialK k p e u‖ ≤ M' := hu'.1.1.trans (le_max_left _ _)
      calc
        ‖radialK k p e u * radialN X p e i u - e ^ 2 * c * radialY X p e i u‖
          ≤ ‖radialK k p e u‖ * ‖radialN X p e i u‖ + ‖c‖ * ‖radialY X p e i u‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul (radialK k p e u), he2]
        _ ≤ M' * (‖radialNStar X p e i‖ + 1) + ‖c‖ * (‖radialYStar X p e i‖ + 1) :=
            add_le_add
              (mul_le_mul hK_le hu'.2.2 (norm_nonneg _) (le_max_right M 0))
              (mul_le_mul_of_nonneg_left hu'.1.2 (norm_nonneg _))
        _ ≤ C := by
            dsimp [C]
            nlinarith [le_max_right M 0, norm_nonneg c,
              norm_nonneg (radialYStar X p e i),
              norm_nonneg (radialTStar X p e i),
              norm_nonneg (radialNStar X p e i)])
    with ⟨Lt, hLt, hbLt⟩
  rw [tendsto_nhds_unique hLt hconv.2.1] at hbLt
  rcases exists_tendsto_and_bound_of_hasDerivAt_le_rpow hr₁_pos hCpos.le
    (by norm_num : (-1 : ℝ) < 0)
    (fun u hu => hasDerivAt_radialN he ht i ⟨hu.1, hu.2.trans_le hr₁_2R⟩)
    (fun u hu => by
      have hu' := hall u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
      rw [Real.rpow_zero, mul_one, norm_mul, norm_neg]
      have hK_le : ‖radialK k p e u‖ ≤ M' := hu'.1.1.trans (le_max_left _ _)
      calc
        ‖radialK k p e u‖ * ‖radialT X p e i u‖
          ≤ M' * (‖radialTStar X p e i‖ + 1) :=
            mul_le_mul hK_le hu'.2.1 (norm_nonneg _) (le_max_right M 0)
        _ ≤ C := by
            dsimp [C]
            nlinarith [le_max_right M 0, norm_nonneg c,
              norm_nonneg (radialYStar X p e i),
              norm_nonneg (radialTStar X p e i),
              norm_nonneg (radialNStar X p e i)])
    with ⟨Ln, hLn, hbLn⟩
  rw [tendsto_nhds_unique hLn hconv.2.2.1] at hbLn
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with r hr
  have h1 := hbLy r hr
  have h2 := hbLt r hr
  have h3 := hbLn r hr
  simp only [zero_add, div_one, Real.rpow_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Under boundedness of `radialK` near `0⁺`, `‖w_i(r) - 1‖ = O(r)` for `i ∈ radialJ`. -/
theorem radialW_sub_one_le_of_bounded_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R M : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialW X p e i r - 1‖ ≤ C * r := by
  rcases radialW_sub_one_bound_trace hR he ht hd hi with ⟨C₀, hC₀, hevW⟩
  rcases exists_Ioo_of_eventually_nhdsGT hb with ⟨δ, hδ, hbK⟩
  set M' := max M 0
  set C := C₀ * M' + C₀
  have hCpos : 0 < C := by
    have : 0 ≤ C₀ * M' := mul_nonneg hC₀.le (le_max_right _ _)
    linarith
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hevW, Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with r hW hr
  have hr0 : 0 < r := hr.1
  have hrδ : r < δ := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hr1 : r ≤ 1 := (lt_of_lt_of_le hr.2 (min_le_right _ _)).le
  have hint_le : ∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖ ≤ M' * r ^ 2 := by
    have hpt_on : ∀ ρ ∈ Icc (0 : ℝ) r,
        (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖ ≤ M' * r := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
      · simp only [mul_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul]
        exact mul_nonneg (le_max_right _ _) hr0.le
      · have hKρ : ‖radialK k p e ρ‖ ≤ M' :=
          (hbK ρ ⟨hρ_pos, lt_of_le_of_lt hρ.2 hrδ⟩).trans (le_max_left _ _)
        have hrρ : (r * ρ) ^ (1 / 2 : ℝ) ≤ r := by
          have h1 : r * ρ ≤ r ^ 2 := by nlinarith [hρ.2]
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hr0.le)
        calc
          (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖
            ≤ r * M' := mul_le_mul hrρ hKρ (norm_nonneg _) hr0.le
          _ = M' * r := mul_comm _ _
    have h1 := intervalIntegral.integral_mono_on hr0.le hW.1 intervalIntegrable_const hpt_on
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    linarith [show r * (M' * r) = M' * r ^ 2 by ring]
  calc
    ‖radialW X p e i r - 1‖
      ≤ C₀ * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) + C₀ * r ^ 2 :=
        hW.2
    _ ≤ C₀ * r⁻¹ * (M' * r ^ 2) + C₀ * (r * 1) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hint_le (mul_nonneg hC₀.le (inv_nonneg.mpr hr0.le))) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 hr0.le) hC₀.le
    _ = C * r := by
        dsimp [C]
        field_simp [hr0.ne']

/-- Estimates for the `radialJ = ∅` case: `‖K r‖ = O(r^(-η))`, `K` is integrable near `0`,
and both the triples and `K` converge as `r → 0⁺`. -/
theorem radial_J_empty_K_bound_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (hempty : radialJ X p e = ∅) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ C * r ^ (-η) := by
  have hall : ∀ i : Fin m, ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r / radialY X p e i r‖ ≤ C * r ^ (-η) := by
    intro i
    have hi : i ∉ radialJ X p e := by simp [hempty]
    exact radial_not_mem_J_N_div_Y_bound_trace hR he ht hd hi hη
  choose C_i hC_i hev_i using hall
  set C := (∑ i, C_i i) / 3 + 1
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ i, C_i i := Finset.sum_nonneg fun i _ => (hC_i i).le
    positivity
  refine ⟨C, hCpos, ?_⟩
  have hev_all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ‖radialN X p e i r / radialY X p e i r‖ ≤ C_i i * r ^ (-η) :=
    Filter.eventually_all.mpr hev_i
  filter_upwards [hev_all, eventually_regular_radial_trace hR he ht hd,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * R)] with r hbi hreg hr
  have htr := radial_trace he ht hr hreg
  have h3K : ‖radialK k p e r‖ = ‖∑ i, radialN X p e i r / radialY X p e i r‖ / 3 := by
    have h1 := congrArg norm htr
    rw [norm_mul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num] at h1
    linarith
  rw [h3K]
  have hrpow_nn : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr.1.le _
  calc
    ‖∑ i, radialN X p e i r / radialY X p e i r‖ / 3
      ≤ (∑ i, ‖radialN X p e i r / radialY X p e i r‖) / 3 :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ (∑ i, C_i i * r ^ (-η)) / 3 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hbi i) (by positivity)
    _ = ((∑ i, C_i i) / 3) * r ^ (-η) := by rw [← Finset.sum_mul, mul_div_right_comm]
    _ ≤ C * r ^ (-η) := by dsimp [C]; nlinarith

theorem radial_J_empty_estimates_trace {m : ℕ} {c : ℂ} {k : ℂ → ℂ}
    {X : Fin m → Triple} {p e : ℂ} {R : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hd : RadialDecay k p e) (hempty : radialJ X p e = ∅) :
    (∃ r₀ ∈ Ioo (0 : ℝ) R, IntervalIntegrable (radialK k p e) volume 0 r₀) ∧
    (∀ i, radialYStar X p e i ≠ 0 ∧
      Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
      Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
      Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i))) ∧
    Tendsto (radialK k p e) (𝓝[>] 0)
      (𝓝 ((3 : ℂ)⁻¹ * ∑ i, radialNStar X p e i / radialYStar X p e i)) := by
  rcases radial_J_empty_K_bound_trace hR he ht hd hempty (by norm_num : (0 : ℝ) < 1 / 2) with
    ⟨C, _, hevK⟩
  rcases intervalIntegrable_radialK_of_rpow_bound_trace hR he ht
    (by norm_num : (1 / 2 : ℝ) < 1) hevK with ⟨r₀, hr₀, hint⟩
  have htriples : ∀ i, radialYStar X p e i ≠ 0 ∧
      Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
      Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
      Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) := by
    intro i
    have hi : i ∉ radialJ X p e := by simp [hempty]
    have hy_ne : radialYStar X p e i ≠ 0 := by rwa [mem_radialJ] at hi
    have hc := tendsto_radialTriple_of_intervalIntegrable_trace hR he ht hd hr₀.1 hint i
    exact ⟨hy_ne, hc.1, hc.2.1, hc.2.2.1⟩
  refine ⟨⟨r₀, hr₀, hint⟩, htriples, ?_⟩
  have hsum : Tendsto (fun r => (3 : ℂ)⁻¹ * ∑ i, radialN X p e i r / radialY X p e i r)
      (𝓝[>] 0) (𝓝 ((3 : ℂ)⁻¹ * ∑ i, radialNStar X p e i / radialYStar X p e i)) := by
    refine (tendsto_sum_finset fun i _ => ?_).const_mul (3 : ℂ)⁻¹
    exact (htriples i).2.2.2.div (htriples i).2.1 (htriples i).1
  refine hsum.congr' ?_
  filter_upwards [eventually_regular_radial_trace hR he ht hd,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * R)] with r hreg hr
  have htr := radial_trace he ht hr hreg
  rw [← htr, inv_mul_cancel_left₀ (by norm_num : (3 : ℂ) ≠ 0)]

/-!
## Public Top-Level Interface for `FullSystem c L k X (Metric.ball (p + e * R) R)`
-/

section FullSystemInterface

variable {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple} {p e : ℂ} {R : ℝ}

/-- Every radial triple is `O(r^(-η))` for all `η > 0`. -/
theorem radial_triple_rpow_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r‖ ≤ C * r ^ (-η) ∧
      ‖radialT X p e i r‖ ≤ C * r ^ (-η) ∧
      ‖radialN X p e i r‖ ≤ C * r ^ (-η) :=
  radialTriple_bound hR he h.toTraceSystem hd hη i

theorem radial_triple_isBigO
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {η : ℝ} (hη : 0 < η) (i : Fin m) :
    radialY X p e i =O[𝓝[>] (0 : ℝ)] (fun r => r ^ (-η)) ∧
    radialT X p e i =O[𝓝[>] (0 : ℝ)] (fun r => r ^ (-η)) ∧
    radialN X p e i =O[𝓝[>] (0 : ℝ)] (fun r => r ^ (-η)) := by
  rcases radial_triple_rpow_bound h hR he hd hη i with ⟨C, _, hev⟩
  refine ⟨IsBigO.of_bound C ?_, IsBigO.of_bound C ?_, IsBigO.of_bound C ?_⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact hr.1
  · filter_upwards [hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact hr.2.1
  · filter_upwards [hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact hr.2.2

/-- Existence of limits `y_i^* = radialYStar X p e i` as `r → 0⁺`, with `O(r^(1-η))` error. -/
theorem radial_tendsto_Y
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) :=
  tendsto_radialY hR he h.toTraceSystem hd i

theorem radial_Y_sub_YStar_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {η : ℝ} (hη : 0 < η) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r - radialYStar X p e i‖ ≤ C * r ^ (1 - η) :=
  norm_radialY_sub_radialYStar_bound hR he h.toTraceSystem hd hη i

/-- Eventually `Y_i(r) ≠ 0` and `Regular X (p + e * r)` for small `r > 0`. -/
theorem eventually_radialY_ne_zero
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) (i : Fin m) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), radialY X p e i r ≠ 0 :=
  eventually_radialY_ne_zero_trace hR he h.toTraceSystem hd i

theorem eventually_regular_radial
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ), Regular X (p + e * (r : ℂ)) :=
  eventually_regular_radial_trace hR he h.toTraceSystem hd

theorem eventually_radialT_ne_zero
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), radialT X p e i r ≠ 0 :=
  eventually_radialT_ne_zero_trace hR he h.toTraceSystem hd hi

/-- Key cancellation in Section 5.1: `α_i P + β_i P⁻¹` is bounded below by `η (‖α_i P‖ + ‖β_i P⁻¹‖)`. -/
theorem radial_ell_le_alpha_add_beta
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      η * radialEll k X p e R i r ≤
        ‖radialAlpha k X p e R i * radialPhase k p e R r +
          radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ :=
  radial_ell_le_alpha_add_beta_trace hR he h.toTraceSystem hd hi

/-- Lemma 5.1 (1): `w_i(r) → 1` as `r → 0⁺` for `i ∈ radialJ`. -/
theorem tendsto_radialW_one
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    Tendsto (radialW X p e i) (𝓝[>] 0) (𝓝 1) :=
  tendsto_radialW_one_trace hR he h.toTraceSystem hd hi

/-- Lemma 5.1 (2): `‖N_i(r)‖ + ‖α_i P(r)‖ + ‖β_i P(r)⁻¹‖ ≤ C ‖T_i(r)‖` on `radialJ`. -/
theorem radial_norm_N_add_ell_le_T
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r‖ +
        ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
        ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ ≤
      C * ‖radialT X p e i r‖ :=
  radial_norm_N_add_ell_le_T_trace hR he h.toTraceSystem hd hi

/-- Lemma 5.1 (3): integral bound on `‖w_i(r) - 1‖` for `i ∈ radialJ`. -/
theorem radialW_sub_one_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun ρ => (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) volume 0 r ∧
      ‖radialW X p e i r - 1‖ ≤
        C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) +
          C * r ^ 2 :=
  radialW_sub_one_bound_trace hR he h.toTraceSystem hd hi

/-- Combined statement of Lemma 5.1 (`lem:w`). -/
theorem radial_lemma_5_1
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    Tendsto (radialW X p e i) (𝓝[>] 0) (𝓝 1) ∧
    (∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r‖ +
        ‖radialAlpha k X p e R i * radialPhase k p e R r‖ +
        ‖radialBeta k X p e R i * (radialPhase k p e R r)⁻¹‖ ≤
      C * ‖radialT X p e i r‖ ∧
      IntervalIntegrable (fun ρ => (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) volume 0 r ∧
      ‖radialW X p e i r - 1‖ ≤
        C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖) +
          C * r ^ 2) := by
  refine ⟨tendsto_radialW_one h hR he hd hi, ?_⟩
  rcases radial_norm_N_add_ell_le_T h hR he hd hi with ⟨C₁, hC₁, hev₁⟩
  rcases radialW_sub_one_bound h hR he hd hi with ⟨C₂, hC₂, hev₂⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  filter_upwards [hev₁, hev₂, self_mem_nhdsWithin] with r h₁ h₂ (hr0 : 0 < r)
  have hint_nn : 0 ≤ ∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖radialK k p e ρ‖ :=
    intervalIntegral.integral_nonneg hr0.le fun ρ hρ =>
      mul_nonneg (Real.rpow_nonneg (mul_nonneg hr0.le hρ.1) _) (norm_nonneg _)
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), h₂.1, ?_⟩
  refine h₂.2.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hr0.le)) hint_nn

/-- Resulting `O(1/r)` bound for `N_i / Y_i` on `radialJ`. -/
theorem radial_norm_N_div_Y_le_inv_r
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r / radialY X p e i r‖ ≤ C * r⁻¹ :=
  radial_norm_N_div_Y_le_inv_r_trace hR he h.toTraceSystem hd hi

/-- Resulting `O(r^(-η))` and `O(r^(1-η))` bounds outside `radialJ`. -/
theorem radial_not_mem_J_N_div_Y_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialN X p e i r / radialY X p e i r‖ ≤ C * r ^ (-η) :=
  radial_not_mem_J_N_div_Y_bound_trace hR he h.toTraceSystem hd hi hη

theorem radial_not_mem_J_T_div_Y_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialT X p e i r / radialY X p e i r‖ ≤ C * r ^ (-η) :=
  radial_not_mem_J_T_div_Y_bound_trace hR he h.toTraceSystem hd hi hη

theorem radial_not_mem_J_W_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialW X p e i r‖ ≤ C * r ^ (1 - η) :=
  radial_not_mem_J_W_bound_trace hR he h.toTraceSystem hd hi hη

theorem tendsto_radialW_zero
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∉ radialJ X p e) :
    Tendsto (radialW X p e i) (𝓝[>] 0) (𝓝 0) :=
  tendsto_radialW_zero_trace hR he h.toTraceSystem hd hi

/-- Estimates for the `radialJ = ∅` case. -/
theorem radial_J_empty_K_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    (hempty : radialJ X p e = ∅) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ C * r ^ (-η) :=
  radial_J_empty_K_bound_trace hR he h.toTraceSystem hd hempty hη

theorem radial_J_empty_estimates
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    (hempty : radialJ X p e = ∅) :
    (∃ r₀ ∈ Ioo (0 : ℝ) R, IntervalIntegrable (radialK k p e) volume 0 r₀) ∧
    (∀ i, radialYStar X p e i ≠ 0 ∧
      Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
      Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
      Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i))) ∧
    Tendsto (radialK k p e) (𝓝[>] 0)
      (𝓝 ((3 : ℂ)⁻¹ * ∑ i, radialNStar X p e i / radialYStar X p e i)) :=
  radial_J_empty_estimates_trace hR he h.toTraceSystem hd hempty

/-- Convergent triple conclusions under `IntervalIntegrable K volume 0 r₀` (`r₀ > 0`). -/
theorem tendsto_radialTriple_of_intervalIntegrable
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hint : IntervalIntegrable (radialK k p e) volume 0 r₀) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) :=
  tendsto_radialTriple_of_intervalIntegrable_trace hR he h.toTraceSystem hd hr₀ hint i

/-- Convergent triple conclusions under `IntegrableOn K (Ioo 0 r₀) volume` (`r₀ > 0`). -/
theorem tendsto_radialTriple_of_integrableOn
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hint : IntegrableOn (radialK k p e) (Ioo 0 r₀) volume) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) :=
  tendsto_radialTriple_of_integrableOn_trace hR he h.toTraceSystem hd hr₀ hint i

/-- Convergent triple conclusions under `‖K r‖ ≤ C * r ^ (-θ)` with `θ < 1` (e.g. `θ = 1/2`). -/
theorem tendsto_radialTriple_of_rpow_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {C θ : ℝ} (hθ : θ < 1)
    (hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ C * r ^ (-θ)) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) := by
  rcases intervalIntegrable_radialK_of_rpow_bound_trace hR he h.toTraceSystem hθ hev with
    ⟨r₀, hr₀, hint⟩
  exact tendsto_radialTriple_of_intervalIntegrable h hR he hd hr₀.1 hint i

/-- Convergent triple conclusions under boundedness of `K` near `0⁺`, including `O(r)` rates. -/
theorem tendsto_radialTriple_of_bounded
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {M : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) :=
  tendsto_radialTriple_of_bounded_trace hR he h.toTraceSystem hd hb i

theorem radialTriple_sub_star_le_of_bounded
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {M : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M) (i : Fin m) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖radialY X p e i r - radialYStar X p e i‖ ≤ C * r ∧
      ‖radialT X p e i r - radialTStar X p e i‖ ≤ C * r ∧
      ‖radialN X p e i r - radialNStar X p e i‖ ≤ C * r :=
  radialTriple_sub_star_le_of_bounded_trace hR he h.toTraceSystem hd hb i

theorem radialW_sub_one_le_of_bounded
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {M : ℝ} (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialK k p e r‖ ≤ M)
    {i : Fin m} (hi : i ∈ radialJ X p e) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖radialW X p e i r - 1‖ ≤ C * r :=
  radialW_sub_one_le_of_bounded_trace hR he h.toTraceSystem hd hb hi

theorem tendsto_N_div_Y_not_mem_J_of_intervalIntegrable
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hint : IntervalIntegrable (radialK k p e) volume 0 r₀)
    {i : Fin m} (hi : i ∉ radialJ X p e) :
    Tendsto (fun r => radialN X p e i r / radialY X p e i r) (𝓝[>] 0)
      (𝓝 (radialNStar X p e i / radialYStar X p e i)) := by
  have hy_ne : radialYStar X p e i ≠ 0 := by rwa [mem_radialJ] at hi
  have hc := tendsto_radialTriple_of_intervalIntegrable h hR he hd hr₀ hint i
  exact hc.2.2.1.div hc.1 hy_ne

/-- Additional integrability (`Ioc`) and `IsBigO` boundedness wrappers for convergent triples. -/
theorem tendsto_radialTriple_of_integrableOn_Ioc
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hint : IntegrableOn (radialK k p e) (Ioc 0 r₀) volume) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) :=
  tendsto_radialTriple_of_intervalIntegrable h hR he hd hr₀
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.le).mpr hint) i

theorem tendsto_radialTriple_of_isBigO_one
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    (hb : radialK k p e =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ => (1 : ℝ))) (i : Fin m) :
    Tendsto (radialY X p e i) (𝓝[>] 0) (𝓝 (radialYStar X p e i)) ∧
    Tendsto (radialT X p e i) (𝓝[>] 0) (𝓝 (radialTStar X p e i)) ∧
    Tendsto (radialN X p e i) (𝓝[>] 0) (𝓝 (radialNStar X p e i)) ∧
    (radialYStar X p e i = 0 → radialTStar X p e i ≠ 0) := by
  rcases hb.bound with ⟨M, hM⟩
  refine tendsto_radialTriple_of_bounded h hR he hd (M := M) ?_ i
  filter_upwards [hM] with r hr
  simpa using hr

/-- Resulting Section 5.2 limits and bounds right before Section 5.3:
`∑ w_i → |J|`, `∑ w_i^2 → |J|`, eventual exact Euler equation `(5.6)`,
and `O(r^(1-η))` error for the outside-`J` Euler remainder `(w_i - 1)^2 (N_i / Y_i) - N_i / Y_i`. -/
theorem tendsto_sum_radialW
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) :
    Tendsto (fun r => ∑ i, radialW X p e i r) (𝓝[>] 0) (𝓝 ((radialJ X p e).card : ℂ)) := by
  have h1 : Tendsto (fun r => ∑ i, radialW X p e i r) (𝓝[>] 0)
      (𝓝 (∑ i : Fin m, if i ∈ radialJ X p e then (1 : ℂ) else 0)) := by
    refine tendsto_sum_finset fun i _ => ?_
    by_cases hi : i ∈ radialJ X p e
    · simpa [hi] using tendsto_radialW_one h hR he hd hi
    · simpa [hi] using tendsto_radialW_zero h hR he hd hi
  have hval : (∑ i : Fin m, if i ∈ radialJ X p e then (1 : ℂ) else 0) =
      ((radialJ X p e).card : ℂ) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_one]
  rwa [hval] at h1

theorem tendsto_sum_radialW_sq
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) :
    Tendsto (fun r => ∑ i, radialW X p e i r ^ 2) (𝓝[>] 0) (𝓝 ((radialJ X p e).card : ℂ)) := by
  have h1 : Tendsto (fun r => ∑ i, radialW X p e i r ^ 2) (𝓝[>] 0)
      (𝓝 (∑ i : Fin m, if i ∈ radialJ X p e then (1 : ℂ) else 0)) := by
    refine tendsto_sum_finset fun i _ => ?_
    by_cases hi : i ∈ radialJ X p e
    · simpa [hi] using (tendsto_radialW_one h hR he hd hi).pow 2
    · simpa [hi] using (tendsto_radialW_zero h hR he hd hi).pow 2
  have hval : (∑ i : Fin m, if i ∈ radialJ X p e then (1 : ℂ) else 0) =
      ((radialJ X p e).card : ℂ) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_one]
  rwa [hval] at h1

theorem radial_not_mem_J_euler_rem_bound
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e)
    {i : Fin m} (hi : i ∉ radialJ X p e) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖(radialW X p e i r - 1) ^ 2 * (radialN X p e i r / radialY X p e i r) -
        radialN X p e i r / radialY X p e i r‖ ≤ C * r ^ (1 - η) := by
  have hη3 : 0 < η / 3 := by positivity
  rcases radial_not_mem_J_W_bound h hR he hd hi hη3 with ⟨C₁, hC₁, hevW⟩
  rcases radial_not_mem_J_N_div_Y_bound h hR he hd hi hη3 with ⟨C₂, hC₂, hevNY⟩
  set C := (C₁ ^ 2 + 2 * C₁) * C₂
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hevW, hevNY, Ioo_mem_nhdsGT zero_lt_one] with r hW hNY hr
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.le
  have hid : (radialW X p e i r - 1) ^ 2 * (radialN X p e i r / radialY X p e i r) -
      radialN X p e i r / radialY X p e i r =
      (radialW X p e i r ^ 2 - 2 * radialW X p e i r) *
        (radialN X p e i r / radialY X p e i r) := by ring
  rw [hid, norm_mul]
  have hw_part : ‖radialW X p e i r ^ 2 - 2 * radialW X p e i r‖ ≤
      C₁ ^ 2 * r ^ (2 - 2 * (η / 3)) + 2 * C₁ * r ^ (1 - η / 3) := by
    have hsq : ‖radialW X p e i r‖ ^ 2 ≤ (C₁ * r ^ (1 - η / 3)) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (radialW X p e i r)]) hW
    have hrpow2 : (r ^ (1 - η / 3)) ^ 2 = r ^ (2 - 2 * (η / 3)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr0.le]
      ring_nf
    calc
      ‖radialW X p e i r ^ 2 - 2 * radialW X p e i r‖
        ≤ ‖radialW X p e i r ^ 2‖ + ‖(2 : ℂ) * radialW X p e i r‖ := norm_sub_le _ _
      _ = ‖radialW X p e i r‖ ^ 2 + 2 * ‖radialW X p e i r‖ := by
          rw [norm_pow, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      _ ≤ C₁ ^ 2 * (r ^ (1 - η / 3)) ^ 2 + 2 * (C₁ * r ^ (1 - η / 3)) := by
          nlinarith
      _ = C₁ ^ 2 * r ^ (2 - 2 * (η / 3)) + 2 * C₁ * r ^ (1 - η / 3) := by
          rw [hrpow2]; ring
  have hrpow_a : r ^ (2 - 2 * (η / 3)) * r ^ (-(η / 3)) ≤ r ^ (1 - η) := by
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  have hrpow_b : r ^ (1 - η / 3) * r ^ (-(η / 3)) ≤ r ^ (1 - η) := by
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  calc
    ‖radialW X p e i r ^ 2 - 2 * radialW X p e i r‖ * ‖radialN X p e i r / radialY X p e i r‖
      ≤ (C₁ ^ 2 * r ^ (2 - 2 * (η / 3)) + 2 * C₁ * r ^ (1 - η / 3)) * (C₂ * r ^ (-(η / 3))) :=
        mul_le_mul hw_part hNY (norm_nonneg _) (by positivity)
    _ = C₁ ^ 2 * C₂ * (r ^ (2 - 2 * (η / 3)) * r ^ (-(η / 3))) +
          2 * C₁ * C₂ * (r ^ (1 - η / 3) * r ^ (-(η / 3))) := by ring
    _ ≤ C₁ ^ 2 * C₂ * r ^ (1 - η) + 2 * C₁ * C₂ * r ^ (1 - η) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hrpow_a (by positivity))
          (mul_le_mul_of_nonneg_left hrpow_b (by positivity))
    _ = C * r ^ (1 - η) := by dsimp [C]; ring

theorem eventually_radial_exact_euler_eq
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hR : 0 < R) (he : ‖e‖ = 1) (hd : RadialDecay k p e) :
    ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      2 * (r : ℂ) ^ 2 * deriv (deriv (radialK k p e)) r +
        ((∑ i, radialW X p e i r) + 6) * ((r : ℂ) * deriv (radialK k p e) r) +
        (3 + 2 * (∑ i, radialW X p e i r) - (∑ i, radialW X p e i r ^ 2) +
          (r : ℂ) ^ 2 * radialK k p e r ^ 2 -
          ((((m : ℂ) + 3) * e ^ 2 * c - e ^ 2 * L) / 2) * (r : ℂ) ^ 2) * radialK k p e r =
      ∑ i, (radialW X p e i r - 1) ^ 2 * (radialN X p e i r / radialY X p e i r) := by
  filter_upwards [eventually_regular_radial h hR he hd,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * R)] with r hreg hr
  exact radial_exact_euler_eq he h hr hreg

end FullSystemInterface

end Biharmonic
