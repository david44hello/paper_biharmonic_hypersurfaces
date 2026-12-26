-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Bounded.Stable

@[expose] public section
noncomputable section

/-!
# Section 5.3, part 2: from bounds outside `J` to bounds for `K`

`stage_bound` is the common form of Step 1 (`θ = 1/2`) and Step 2 (`θ = 0`) of Section 5.3: if the
quotients `ν_i / y_i` with `i ∉ J` are `O(r^(-θ))`, then `K = O(r^(-θ))`. In place of the rescaling
and compactness argument of the paper we estimate the maximum `M` of `ρ ‖K ρ‖` on `[0, r]` directly.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Biharmonic.Bounded

/-- Constant of the pointwise estimate; it depends only on `m`, the constant of Lemma 5.1 and the
norm of the constant `((m + 3) c - Λ) / 2`. -/
def errConst (m : ℕ) (C d : ℝ) : ℝ :=
  (2 * m * C ^ 2 + m * (3 + 2 * m + 2 * m * C ^ 2) + 3 * m + 1 + d) +
    (m * C ^ 2 + 4 * m + m * (m * C ^ 2 + 2 * m))

lemma errConst_pos (m : ℕ) (C : ℝ) {d : ℝ} (hd : 0 ≤ d) : 0 < errConst m C d := by
  unfold errConst; positivity

lemma norm_sum_le_mul {m : ℕ} {f : Fin m → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, f i‖ ≤ m * B := by
  have h1 := norm_sum_le_of_le (Finset.univ : Finset (Fin m)) (fun i _ => h i)
  simpa using h1

/-- Estimate of the error terms of (5.7) at one point `ρ`, including the bound of `ρ² K'` from
(5.4). -/
lemma pointwise_estimate {m : ℕ} (J : Finset (Fin m)) {ρ ε M b C : ℝ} {κ κ' κ'' D : ℂ}
    {W Q : Fin m → ℂ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hε1 : ε ≤ 1) (hρb : ρ ^ 2 ≤ b)
    (hκM : ‖(ρ : ℂ) * κ‖ ≤ M) (hκε : ‖(ρ : ℂ) * κ‖ ≤ ε)
    (hJW : ∀ i ∈ J, ‖W i - 1‖ ≤ C * (2 * M + ρ ^ 2)) (hJε : ∀ i ∈ J, ‖W i - 1‖ ≤ ε)
    (hC : 0 ≤ C) (hJQ : ∀ i ∈ J, ‖Q i‖ ≤ C * ρ⁻¹)
    (hNW : ∀ i ∉ J, ‖W i‖ ≤ ε) (hNQ : ∀ i ∉ J, ρ * ‖Q i‖ ≤ b)
    (hfirst : 3 * (ρ : ℂ) * κ' = -κ * (3 + ∑ i, W i) - ∑ i, (W i - 1) * Q i)
    (heuler : 2 * (ρ : ℂ) ^ 2 * κ'' + ((∑ i, W i) + 6) * (ρ : ℂ) * κ' +
      (3 + 2 * (∑ i, W i) - (∑ i, W i ^ 2) + (ρ : ℂ) ^ 2 * κ ^ 2 - D * (ρ : ℂ) ^ 2) * κ =
        ∑ i, (W i - 1) ^ 2 * Q i) :
    ‖(ρ : ℂ) ^ 2 * κ'‖ ≤ (3 + 2 * m) * M + m * (C ^ 2 * (2 * M + b) + 2 * b) ∧
    ‖(ρ : ℂ) * (2 * (ρ : ℂ) ^ 2 * κ'' + ((J.card : ℂ) + 6) * (ρ : ℂ) * κ' +
      ((J.card : ℂ) + 3) * κ)‖ ≤ errConst m C ‖D‖ * (ε * M + b) := by
  classical
  have hε : 0 < ε := hρ.trans_le hρε
  have hM : 0 ≤ M := (norm_nonneg _).trans hκM
  have hb : 0 ≤ b := (sq_nonneg ρ).trans hρb
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  -- bounds for each index
  let δ : Fin m → ℂ := fun i => if i ∈ J then 1 else 0
  have hδ : ∑ i, δ i = (J.card : ℂ) := by simp [δ]
  have hW2 : ∀ i, ‖W i‖ ≤ 2 := by
    intro i
    by_cases hi : i ∈ J
    · calc ‖W i‖ = ‖(W i - 1) + 1‖ := by ring_nf
        _ ≤ ‖W i - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith [hJε i hi]
    · linarith [hNW i hi]
  have hW1 : ∀ i ∉ J, ‖W i - 1‖ ≤ 2 := by
    intro i hi
    calc ‖W i - 1‖ ≤ ‖W i‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hNW i hi]
  have ha : ∀ i, ‖W i - δ i‖ ≤ ε := by
    intro i
    by_cases hi : i ∈ J
    · simpa [δ, hi] using hJε i hi
    · simpa [δ, hi] using hNW i hi
  have hs : ∀ i, ‖2 * W i - W i ^ 2 - δ i‖ ≤ 3 * ε := by
    intro i
    by_cases hi : i ∈ J
    · have e : 2 * W i - W i ^ 2 - δ i = -((W i - 1) * (W i - 1)) := by simp [δ, hi]; ring
      rw [e, norm_neg, norm_mul]
      have h1 := hJε i hi
      nlinarith [norm_nonneg (W i - 1)]
    · have e : 2 * W i - W i ^ 2 - δ i = W i * (2 - W i) := by simp [δ, hi]; ring
      have h1 := hNW i hi
      have h2 : ‖2 - W i‖ ≤ 3 := by
        calc ‖2 - W i‖ ≤ ‖(2 : ℂ)‖ + ‖W i‖ := norm_sub_le _ _
          _ ≤ 3 := by rw [Complex.norm_two]; linarith
      rw [e, norm_mul]
      nlinarith [norm_nonneg (W i), norm_nonneg (2 - W i)]
  have hJρQ : ∀ i ∈ J, ρ * ‖Q i‖ ≤ C := by
    intro i hi
    calc ρ * ‖Q i‖ ≤ ρ * (C * ρ⁻¹) := mul_le_mul_of_nonneg_left (hJQ i hi) hρ.le
      _ = C := by field_simp
  have hJW' : ∀ i ∈ J, ‖W i - 1‖ ≤ C * (2 * M + b) := fun i hi =>
    (hJW i hi).trans (by gcongr)
  have hMb : 0 ≤ 2 * M + b := by positivity
  have ht : ∀ i, ‖(ρ : ℂ) * ((W i - 1) * Q i)‖ ≤ C ^ 2 * (2 * M + b) + 2 * b := by
    intro i
    have e : ‖(ρ : ℂ) * ((W i - 1) * Q i)‖ = ‖W i - 1‖ * (ρ * ‖Q i‖) := by
      rw [norm_mul, norm_mul, hnρ]; ring
    rw [e]
    by_cases hi : i ∈ J
    · calc ‖W i - 1‖ * (ρ * ‖Q i‖) ≤ (C * (2 * M + b)) * C :=
            mul_le_mul (hJW' i hi) (hJρQ i hi) (by positivity) (by positivity)
        _ ≤ C ^ 2 * (2 * M + b) + 2 * b := by nlinarith
    · calc ‖W i - 1‖ * (ρ * ‖Q i‖) ≤ 2 * b :=
            mul_le_mul (hW1 i hi) (hNQ i hi) (by positivity) (by norm_num)
        _ ≤ C ^ 2 * (2 * M + b) + 2 * b := by
            have : 0 ≤ C ^ 2 * (2 * M + b) := by positivity
            linarith
  have hq : ∀ i, ‖(ρ : ℂ) * ((W i - 1) ^ 2 * Q i)‖ ≤ ε * (C ^ 2 * (2 * M + b)) + 4 * b := by
    intro i
    have e : ‖(ρ : ℂ) * ((W i - 1) ^ 2 * Q i)‖ = ‖W i - 1‖ * (‖W i - 1‖ * (ρ * ‖Q i‖)) := by
      rw [norm_mul, norm_mul, norm_pow, hnρ]; ring
    rw [e]
    by_cases hi : i ∈ J
    · have h1 : ‖W i - 1‖ * (ρ * ‖Q i‖) ≤ (C * (2 * M + b)) * C :=
        mul_le_mul (hJW' i hi) (hJρQ i hi) (by positivity) (by positivity)
      calc ‖W i - 1‖ * (‖W i - 1‖ * (ρ * ‖Q i‖)) ≤ ε * ((C * (2 * M + b)) * C) :=
            mul_le_mul (hJε i hi) h1 (by positivity) hε.le
        _ ≤ ε * (C ^ 2 * (2 * M + b)) + 4 * b := by nlinarith
    · have h1 : ‖W i - 1‖ * (ρ * ‖Q i‖) ≤ 2 * b :=
        mul_le_mul (hW1 i hi) (hNQ i hi) (by positivity) (by norm_num)
      calc ‖W i - 1‖ * (‖W i - 1‖ * (ρ * ‖Q i‖)) ≤ 2 * (2 * b) :=
            mul_le_mul (hW1 i hi) h1 (by positivity) (by norm_num)
        _ ≤ ε * (C ^ 2 * (2 * M + b)) + 4 * b := by
            have : 0 ≤ ε * (C ^ 2 * (2 * M + b)) := by positivity
            linarith
  -- the first derivative
  let N₁ : ℝ := (3 + 2 * m) * M + m * (C ^ 2 * (2 * M + b) + 2 * b)
  have hN₁ : ‖(ρ : ℂ) ^ 2 * κ'‖ ≤ N₁ := by
    have e : 3 * ((ρ : ℂ) ^ 2 * κ') =
        -(((ρ : ℂ) * κ) * (3 + ∑ i, W i)) - ∑ i, (ρ : ℂ) * ((W i - 1) * Q i) := by
      rw [← Finset.mul_sum]
      linear_combination (ρ : ℂ) * hfirst
    have h1 : ‖3 + ∑ i, W i‖ ≤ 3 + 2 * m := by
      calc ‖3 + ∑ i, W i‖ ≤ ‖(3 : ℂ)‖ + ‖∑ i, W i‖ := norm_add_le _ _
        _ ≤ 3 + m * 2 := by
            have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
            rw [h3]; linarith [norm_sum_le_mul hW2]
        _ = 3 + 2 * m := by ring
    have h2 : ‖3 * ((ρ : ℂ) ^ 2 * κ')‖ ≤ N₁ := by
      rw [e]
      calc _ ≤ ‖-(((ρ : ℂ) * κ) * (3 + ∑ i, W i))‖ + ‖∑ i, (ρ : ℂ) * ((W i - 1) * Q i)‖ :=
            norm_sub_le _ _
        _ ≤ M * (3 + 2 * m) + m * (C ^ 2 * (2 * M + b) + 2 * b) := by
            gcongr
            · rw [norm_neg, norm_mul]
              exact mul_le_mul hκM h1 (norm_nonneg _) hM
            · exact norm_sum_le_mul ht
        _ = N₁ := by dsimp [N₁]; ring
    have h3 : ‖3 * ((ρ : ℂ) ^ 2 * κ')‖ = 3 * ‖(ρ : ℂ) ^ 2 * κ'‖ := by
      rw [norm_mul]; norm_num
    rw [h3] at h2
    linarith [norm_nonneg ((ρ : ℂ) ^ 2 * κ')]
  refine ⟨hN₁, ?_⟩
  have hN₁0 : 0 ≤ N₁ := (norm_nonneg _).trans hN₁
  -- the Euler operator
  have e : (ρ : ℂ) * (2 * (ρ : ℂ) ^ 2 * κ'' + ((J.card : ℂ) + 6) * (ρ : ℂ) * κ' +
      ((J.card : ℂ) + 3) * κ) =
      (∑ i, (ρ : ℂ) * ((W i - 1) ^ 2 * Q i)) - (∑ i, (W i - δ i)) * ((ρ : ℂ) ^ 2 * κ') -
        ((∑ i, (2 * W i - W i ^ 2 - δ i)) + ((ρ : ℂ) * κ) * ((ρ : ℂ) * κ) - D * (ρ : ℂ) ^ 2) *
          ((ρ : ℂ) * κ) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hδ]
    linear_combination (ρ : ℂ) * heuler
  have h1 : ‖∑ i, (ρ : ℂ) * ((W i - 1) ^ 2 * Q i)‖ ≤ m * (ε * (C ^ 2 * (2 * M + b)) + 4 * b) :=
    norm_sum_le_mul hq
  have h2 : ‖(∑ i, (W i - δ i)) * ((ρ : ℂ) ^ 2 * κ')‖ ≤ (m * ε) * N₁ := by
    rw [norm_mul]
    exact mul_le_mul (norm_sum_le_mul ha) hN₁ (norm_nonneg _) (by positivity)
  have h3 : ‖(∑ i, (2 * W i - W i ^ 2 - δ i)) + ((ρ : ℂ) * κ) * ((ρ : ℂ) * κ) -
      D * (ρ : ℂ) ^ 2‖ ≤ m * (3 * ε) + ε + ‖D‖ * ε := by
    have a1 : ‖((ρ : ℂ) * κ) * ((ρ : ℂ) * κ)‖ ≤ ε := by
      rw [norm_mul]; nlinarith [norm_nonneg ((ρ : ℂ) * κ)]
    have a2 : ‖D * (ρ : ℂ) ^ 2‖ ≤ ‖D‖ * ε := by
      rw [norm_mul, norm_pow, hnρ]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
    calc _ ≤ ‖(∑ i, (2 * W i - W i ^ 2 - δ i)) + ((ρ : ℂ) * κ) * ((ρ : ℂ) * κ)‖ +
          ‖D * (ρ : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖∑ i, (2 * W i - W i ^ 2 - δ i)‖ + ‖((ρ : ℂ) * κ) * ((ρ : ℂ) * κ)‖) +
          ‖D * (ρ : ℂ) ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith [norm_sum_le_mul hs]
  have h4 : ‖((∑ i, (2 * W i - W i ^ 2 - δ i)) + ((ρ : ℂ) * κ) * ((ρ : ℂ) * κ) -
      D * (ρ : ℂ) ^ 2) * ((ρ : ℂ) * κ)‖ ≤ (m * (3 * ε) + ε + ‖D‖ * ε) * M := by
    rw [norm_mul]
    exact mul_le_mul h3 hκM (norm_nonneg _) (by positivity)
  have htot : ‖(ρ : ℂ) * (2 * (ρ : ℂ) ^ 2 * κ'' + ((J.card : ℂ) + 6) * (ρ : ℂ) * κ' +
      ((J.card : ℂ) + 3) * κ)‖ ≤ m * (ε * (C ^ 2 * (2 * M + b)) + 4 * b) + (m * ε) * N₁ +
        (m * (3 * ε) + ε + ‖D‖ * ε) * M := by
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h4)
  refine htot.trans ?_
  let p₁ : ℝ := 2 * m * C ^ 2 + m * (3 + 2 * m + 2 * m * C ^ 2) + 3 * m + 1 + ‖D‖
  let p₂ : ℝ := m * C ^ 2 + 4 * m + m * (m * C ^ 2 + 2 * m)
  have hp₁ : 0 ≤ p₁ := by dsimp [p₁]; positivity
  have hp₂ : 0 ≤ p₂ := by dsimp [p₂]; positivity
  have hεb : ε * b ≤ b := by nlinarith
  have hεM : 0 ≤ ε * M := by positivity
  have hstep : m * (ε * (C ^ 2 * (2 * M + b)) + 4 * b) + (m * ε) * N₁ +
      (m * (3 * ε) + ε + ‖D‖ * ε) * M =
      p₁ * (ε * M) + (m * C ^ 2 + m * (m * C ^ 2 + 2 * m)) * (ε * b) + 4 * m * b := by
    dsimp [N₁, p₁]; ring
  have hcoef : 0 ≤ m * C ^ 2 + m * (m * C ^ 2 + 2 * m) := by positivity
  rw [hstep]
  calc _ ≤ p₁ * (ε * M) + (m * C ^ 2 + m * (m * C ^ 2 + 2 * m)) * b + 4 * m * b := by gcongr
    _ = p₁ * (ε * M) + p₂ * b := by dsimp [p₂]; ring
    _ ≤ (p₁ + p₂) * (ε * M + b) := by
        nlinarith [mul_nonneg hp₂ hεM, mul_nonneg hp₁ hb]
    _ = errConst m C ‖D‖ * (ε * M + b) := rfl

/-- Finitely many `O`-bounds have a common positive constant. -/
lemma exists_uniform_const {ι : Type*} (s : Finset ι) {l : Filter ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ᶠ r in l, 0 ≤ g r) (h : ∀ i ∈ s, ∃ C : ℝ, ∀ᶠ r in l, f i r ≤ C * g r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in l, ∀ i ∈ s, f i r ≤ C * g r := by
  classical
  choose! C hC using h
  have hpos : 0 ≤ ∑ i ∈ s, |C i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ i ∈ s, |C i|, by linarith, ?_⟩
  filter_upwards [hg, (Filter.eventually_all_finset s).2 hC] with r hr hi i his
  refine (hi i his).trans (mul_le_mul_of_nonneg_right ?_ hr)
  have h1 := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) his
  linarith [le_abs_self (C i)]

lemma integral_weight_nonneg (K : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    0 ≤ ∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖ :=
  intervalIntegral.integral_nonneg hr.le fun _ hρ =>
    mul_nonneg (Real.rpow_nonneg (mul_nonneg hr.le hρ.1) _) (norm_nonneg _)

/-- The integral estimate of Lemma 5.1 and `r K → 0` imply `w_i → 1`, uniformly in `i ∈ J`. -/
lemma eventually_norm_sub_one_le {ι : Type*} {J : Finset ι} {K : ℝ → ℂ} {W : ι → ℝ → ℂ} {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε)
    (hdecay : Tendsto (fun r : ℝ => (r : ℂ) * K r) (𝓝[>] 0) (𝓝 0))
    (hJW : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ J, ‖W i r - 1‖ ≤
      C * (r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖) + r ^ 2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ J, ‖W i r - 1‖ ≤ ε := by
  have hη : 0 < ε / (4 * C) := by positivity
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(r : ℂ) * K r‖ ≤ ε / (4 * C) := by
    filter_upwards [hdecay (Metric.closedBall_mem_nhds 0 hη)] with r hr
    simpa using hr
  obtain ⟨r₂, hr₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hsq : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ 2 < ε / (2 * C) := by
    have ht : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_pow 2 : Continuous fun r : ℝ => r ^ 2).tendsto 0
      simpa using tendsto_nhdsWithin_of_tendsto_nhds this
    exact ht.eventually_lt_const (by positivity)
  filter_upwards [hJW, hsq, Ioc_mem_nhdsGT hr₂] with r h1 h2 h3 i hi
  have h4 := inv_mul_integral_le (K := K) h3.1 fun ρ hρ => hsub ⟨hρ.1, hρ.2.trans h3.2⟩
  calc ‖W i r - 1‖ ≤ C * (2 * (ε / (4 * C)) + ε / (2 * C)) :=
        (h1 i hi).trans (by gcongr)
    _ = ε := by field_simp; norm_num

/-- For `K` continuous on `(0,r₁]` with `ρ K ρ → 0` at zero, the maximum of `ρ ‖K ρ‖` on `[0,r]` exists for `0 < r ≤ r₁`. -/
lemma exists_max_mul_norm {K : ℝ → ℂ} {r₁ : ℝ} (hK : ∀ x ∈ Ioc (0 : ℝ) r₁, ContinuousAt K x)
    (hdecay : Tendsto (fun r : ℝ => (r : ℂ) * K r) (𝓝[>] 0) (𝓝 0)) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) r₁) :
    ∃ x ∈ Icc (0 : ℝ) r, ∀ ρ ∈ Icc (0 : ℝ) r, ‖(ρ : ℂ) * K ρ‖ ≤ ‖(x : ℂ) * K x‖ := by
  have hcont : ContinuousOn (fun ρ : ℝ => ‖(ρ : ℂ) * K ρ‖) (Icc 0 r) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0
      have h1 : ContinuousWithinAt (fun ρ : ℝ => (ρ : ℂ) * K ρ) (Ioi 0) 0 := by
        simpa [ContinuousWithinAt] using hdecay
      exact ((continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self).norm
    · exact ((Complex.continuous_ofReal.continuousAt.mul
        (hK x ⟨h0, hx.2.trans hr.2⟩)).norm).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1.le⟩ hcont
  exact ⟨x, hx, fun ρ hρ => hmax hρ⟩

/-- Steps 1 and 2 of Section 5.3 in one statement, for nonempty `J`. Here `W i = r T_i / Y_i`,
`Q i = N_i / Y_i` and `D = ((m + 3) c - Λ) / 2` in the rotated variables. -/
theorem stage_bound {m : ℕ} {J : Finset (Fin m)} (hJ : J.Nonempty)
    {K K' K'' : ℝ → ℂ} {W Q : Fin m → ℝ → ℂ} {D : ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hK : ∀ᶠ r : ℝ in 𝓝[>] 0, HasDerivAt K (K' r) r)
    (hK' : ∀ᶠ r : ℝ in 𝓝[>] 0, HasDerivAt K' (K'' r) r)
    (hdecay : Tendsto (fun r : ℝ => (r : ℂ) * K r) (𝓝[>] 0) (𝓝 0))
    (hfirst : ∀ᶠ r : ℝ in 𝓝[>] 0,
      3 * (r : ℂ) * K' r = -K r * (3 + ∑ i, W i r) - ∑ i, (W i r - 1) * Q i r)
    (heuler : ∀ᶠ r : ℝ in 𝓝[>] 0,
      2 * (r : ℂ) ^ 2 * K'' r + ((∑ i, W i r) + 6) * (r : ℂ) * K' r +
        (3 + 2 * (∑ i, W i r) - (∑ i, W i r ^ 2) + (r : ℂ) ^ 2 * K r ^ 2 - D * (r : ℂ) ^ 2) * K r =
          ∑ i, (W i r - 1) ^ 2 * Q i r)
    (hJW : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖W i r - 1‖ ≤
      C * r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖) + C * r ^ 2)
    (hJQ : ∀ i ∈ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r⁻¹)
    (hNW : ∀ i ∉ J, Tendsto (W i) (𝓝[>] 0) (𝓝 0))
    (hNQ : ∀ i ∉ J, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Q i r‖ ≤ C * r ^ (-θ)) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖K r‖ ≤ C * r ^ (-θ) := by
  classical
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨A, hA, hAest⟩ := exists_euler_constant (Finset.card_pos.2 hJ)
  obtain ⟨C₁, hC₁, hW⟩ := exists_uniform_const (l := 𝓝[>] (0 : ℝ)) J
    (f := fun i r => ‖W i r - 1‖)
    (g := fun r : ℝ => r⁻¹ * (∫ ρ in (0 : ℝ)..r, (r * ρ) ^ (1 / 2 : ℝ) * ‖K ρ‖) + r ^ 2)
    (hpos.mono fun r hr => by have := integral_weight_nonneg K hr; positivity)
    (fun i hi => by
      obtain ⟨C, hC⟩ := hJW i hi
      exact ⟨C, hC.mono fun r hr => hr.trans_eq (by ring)⟩)
  obtain ⟨C₂, hC₂, hQ⟩ := exists_uniform_const (l := 𝓝[>] (0 : ℝ)) J
    (f := fun i r => ‖Q i r‖) (g := fun r : ℝ => r⁻¹)
    (hpos.mono fun r hr => by positivity) hJQ
  obtain ⟨C₃, hC₃, hQ'⟩ := exists_uniform_const (l := 𝓝[>] (0 : ℝ)) Jᶜ
    (f := fun i r => ‖Q i r‖) (g := fun r : ℝ => r ^ (-θ))
    (hpos.mono fun r hr => by positivity) (fun i hi => hNQ i (Finset.mem_compl.1 hi))
  let C : ℝ := C₁ + C₂
  have hC : 0 < C := by positivity
  let P : ℝ := errConst m C ‖D‖
  have hP : 0 < P := errConst_pos m C (norm_nonneg _)
  let B : ℝ := C₃ + 1
  have hB : 0 < B := by positivity
  let ε : ℝ := min 1 (1 / (2 * A * P))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : A * (P * ε) ≤ 1 / 2 := by
    calc A * (P * ε) ≤ A * (P * (1 / (2 * A * P))) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have hdec : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(r : ℂ) * K r‖ ≤ ε := by
    filter_upwards [hdecay (Metric.closedBall_mem_nhds 0 hε)] with r hr
    simpa using hr
  have hWε := eventually_norm_sub_one_le hC₁ hε hdecay hW
  have hW0 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ Jᶜ, ‖W i r‖ ≤ ε := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    filter_upwards [hNW i (Finset.mem_compl.1 hi) (Metric.closedBall_mem_nhds 0 hε)] with r hr
    simpa using hr
  have hrε : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ ε :=
    (eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨r₁, hr₁, hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hK.and (hK'.and (hfirst.and (heuler.and (hW.and (hQ.and (hQ'.and
      (hdec.and (hWε.and (hW0.and hrε))))))))))
  have hr₁0 : 0 < r₁ := hr₁
  have hKd : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt K (K' x) x := fun x hx => (hall hx).1
  have hKd' : ∀ x ∈ Ioc (0 : ℝ) r₁, HasDerivAt K' (K'' x) x := fun x hx => (hall hx).2.1
  -- the main estimate
  have hclaim : ∀ r ∈ Ioc (0 : ℝ) r₁, ‖(r : ℂ) * K r‖ ≤ 2 * A * P * (B * r ^ (1 - θ)) := by
    intro r hr
    let b : ℝ := B * r ^ (1 - θ)
    have hb : 0 ≤ b := by have := hr.1; positivity
    obtain ⟨x, hx, hmax⟩ := exists_max_mul_norm (fun x hx => (hKd x hx).continuousAt) hdecay hr
    let M : ℝ := ‖(x : ℂ) * K x‖
    have hrM : ‖(r : ℂ) * K r‖ ≤ M := hmax r ⟨hr.1.le, le_rfl⟩
    have hMb : M ≤ 2 * A * P * b := by
      rcases hx.1.eq_or_lt with h0 | h0
      · have : M = 0 := by simp [M, ← h0]
        rw [this]; positivity
      have hpt : ∀ ρ ∈ Ioc (0 : ℝ) x,
          ‖(ρ : ℂ) ^ 2 * K' ρ‖ ≤ (3 + 2 * m) * M + m * (C ^ 2 * (2 * M + b) + 2 * b) ∧
          ‖(ρ : ℂ) * (2 * (ρ : ℂ) ^ 2 * K'' ρ + ((J.card : ℂ) + 6) * (ρ : ℂ) * K' ρ +
            ((J.card : ℂ) + 3) * K ρ)‖ ≤ P * (ε * M + b) := by
        intro ρ hρ
        have hρ0 : 0 < ρ := hρ.1
        have hρr : ρ ≤ r := hρ.2.trans hx.2
        obtain ⟨-, -, hf, he, hw, hq, hq', hd, hwε, hw0, hρε⟩ := hall ⟨hρ0, hρr.trans hr.2⟩
        have hρ1 : ρ ≤ 1 := hρε.trans hε1
        have hpow : ρ ^ (1 - θ) ≤ r ^ (1 - θ) :=
          Real.rpow_le_rpow hρ0.le hρr (by linarith)
        have hpow2 : ρ ^ 2 ≤ ρ ^ (1 - θ) := by
          rw [← Real.rpow_natCast ρ 2]
          exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (by push_cast; linarith)
        have hr0 : 0 ≤ r ^ (1 - θ) := Real.rpow_nonneg hr.1.le _
        have hint := inv_mul_integral_le (K := K) hρ0 (M := M)
          fun s hs => hmax s ⟨hs.1.le, hs.2.trans hρr⟩
        refine pointwise_estimate J hρ0 hρε hε1 ?_ (hmax ρ ⟨hρ0.le, hρr⟩) hd ?_ hwε hC.le ?_
          (fun i hi => hw0 i (Finset.mem_compl.2 hi)) ?_ hf he
        · calc ρ ^ 2 ≤ r ^ (1 - θ) := hpow2.trans hpow
            _ = 1 * r ^ (1 - θ) := (one_mul _).symm
            _ ≤ b := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hr0
        · intro i hi
          refine (hw i hi).trans ?_
          have h1 : C₁ ≤ C := by dsimp [C]; linarith
          have h2 := integral_weight_nonneg K hρ0
          exact mul_le_mul h1 (by linarith) (by positivity) hC.le
        · intro i hi
          refine (hq i hi).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          dsimp [C]; linarith
        · intro i hi
          have h1 := hq' i (Finset.mem_compl.2 hi)
          calc ρ * ‖Q i ρ‖ ≤ ρ * (C₃ * ρ ^ (-θ)) := mul_le_mul_of_nonneg_left h1 hρ0.le
            _ = C₃ * ρ ^ (1 - θ) := by
                rw [sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_one]; ring
            _ ≤ b := mul_le_mul (by dsimp [B]; linarith) hpow (Real.rpow_nonneg hρ0.le _) hB.le
      have hsub : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) r₁ := fun y hy =>
        ⟨hy.1, hy.2.trans (hx.2.trans hr.2)⟩
      have hfin := hAest x M _ (P * (ε * M + b)) K K' K''
        (fun y hy => hKd y (hsub hy)) (fun y hy => hKd' y (hsub hy))
        (fun y hy => hmax y ⟨hy.1.le, hy.2.trans hx.2⟩)
        (fun y hy => (hpt y hy).1) (fun y hy => (hpt y hy).2) x ⟨h0, le_rfl⟩
      have hM0 : 0 ≤ M := norm_nonneg _
      have h5 : M ≤ A * (P * ε) * M + A * P * b := by
        calc M ≤ A * (P * (ε * M + b)) := hfin
          _ = _ := by ring
      have h6 : A * (P * ε) * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hεA hM0
      linarith
    exact hrM.trans hMb
  refine ⟨2 * A * P * B, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr₁0] with r hr
  have h1 := hclaim r hr
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) hr.1
  rw [sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_one]; ring

end Biharmonic.Bounded
