-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Orbit.Defs
public import Biharmonic.Orbit.Leading
public import Biharmonic.Orbit.Moves

@[expose] public section
noncomputable section

open Matrix Filter
open scoped Topology

namespace Biharmonic.Orbit

variable {m : ℕ}

/-- Nonvanishing on a curve in the group along which the first component of `x_{i₀}`, and of its
multiples, tends to zero. -/
theorem exists_P_ne_zero_of_general (c L : ℂ) {j : ℂ} (hj : j ^ 2 = -1) (X : Fin m → Fin 3 → ℂ)
    (i₀ : Fin m) (hp : pr j (X i₀) ≠ 0)
    (hX : ∀ k, IsMultiple (X i₀) (X k) ∨ X k 0 * pr j (X i₀) - X i₀ 0 * pr j (X k) ≠ 0) :
    ∃ G, InGroup c G ∧ (∀ i, (G *ᵥ X i) 0 ≠ 0) ∧
      P c L (fun i => ratioA (G *ᵥ X i)) (fun i => ratioL (G *ᵥ X i)) ≠ 0 := by
  classical
  set s₀ : ℂ := -X i₀ 0 / pr j (X i₀) with hs₀
  have hx : X i₀ ≠ 0 := by rintro h; exact hp (by simp [h, pr])
  have hv0 : (shear c j s₀ *ᵥ X i₀) 0 = 0 := by
    rw [shear_zero, hs₀]; field_simp; ring
  obtain ⟨H, hH, hH0, hgood⟩ := exists_rot c ((shear_mem c hj s₀).mulVec_ne_zero hx) hv0
  -- the curve in the group
  let G : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun s => H * shear c j s
  have hG : ∀ s, InGroup c (G s) := fun s => hH.mul (shear_mem c hj s)
  have hGv : ∀ s v, G s *ᵥ v = H *ᵥ (shear c j s *ᵥ v) := fun s v => by
    simp [G, Matrix.mulVec_mulVec]
  have hG0 : ∀ s v, (G s *ᵥ v) 0 = v 0 + s * pr j v := fun s v => by
    rw [hGv, hH0, shear_zero]
  have hcont : ∀ v i, Continuous fun s => (G s *ᵥ v) i := by
    intro v i
    have hsh : Continuous fun s => shear c j s := by
      refine continuous_matrix fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [shear] <;> fun_prop
    have hGc : Continuous G := continuous_const.matrix_mul hsh
    exact (continuous_apply i).comp (hGc.matrix_mulVec continuous_const)
  let y : ℂ → ℂ := fun s => (G s *ᵥ X i₀) 0
  have hy0 : y s₀ = 0 := by simp only [y, hGv, hH0, hv0]
  have hyne : ∀ s, s ≠ s₀ → y s ≠ 0 := by
    intro s hs h0
    apply hs
    simp only [y, hG0] at h0
    rw [hs₀]; field_simp; linear_combination h0
  let S : Finset (Fin m) := Finset.univ.filter fun k => IsMultiple (X i₀) (X k)
  have hS : S.Nonempty := ⟨i₀, by simpa [S] using ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩
  have hoff : ∀ k, k ∉ S → (G s₀ *ᵥ X k) 0 ≠ 0 := by
    intro k hk h0
    have hk' : ¬IsMultiple (X i₀) (X k) := by simpa [S] using hk
    rcases hX k with h | h
    · exact hk' h
    · apply h
      rw [hG0, hs₀] at h0
      field_simp at h0
      linear_combination h0
  -- the rescaled ratios
  let A : ℂ → Fin m → ℂ := fun s k => if k ∈ S then -(G s *ᵥ X i₀) 1 else y s * ratioA (G s *ᵥ X k)
  let B : ℂ → Fin m → ℂ := fun s k => if k ∈ S then -(G s *ᵥ X i₀) 2 else y s * ratioL (G s *ᵥ X k)
  have hA : ∀ k, ContinuousAt (fun s => A s k) s₀ := by
    intro k
    by_cases hk : k ∈ S
    · simp only [A, hk, ite_true]; exact (hcont _ _).neg.continuousAt
    · simp only [A, hk, ite_false, ratioA]
      exact (hcont _ _).continuousAt.mul
        ((hcont _ _).neg.continuousAt.div (hcont _ _).continuousAt (hoff k hk))
  have hB : ∀ k, ContinuousAt (fun s => B s k) s₀ := by
    intro k
    by_cases hk : k ∈ S
    · simp only [B, hk, ite_true]; exact (hcont _ _).neg.continuousAt
    · simp only [B, hk, ite_false, ratioL]
      exact (hcont _ _).continuousAt.mul
        ((hcont _ _).neg.continuousAt.div (hcont _ _).continuousAt (hoff k hk))
  have hycont : ContinuousAt y s₀ := (hcont _ _).continuousAt
  have hF : ContinuousAt
      (fun s => defect (3⁻¹ : ℂ) (y s ^ 2 * c) (y s ^ 2 * L) (A s) (B s)) s₀ :=
    continuousAt_defect _ ((hycont.pow 2).mul continuousAt_const)
      ((hycont.pow 2).mul continuousAt_const) hA hB
  have hF0 : defect (3⁻¹ : ℂ) (y s₀ ^ 2 * c) (y s₀ ^ 2 * L) (A s₀) (B s₀) ≠ 0 := by
    have hA0 : A s₀ = fun k => if k ∈ S then -(G s₀ *ᵥ X i₀) 1 else 0 := by
      ext k; simp [A, hy0]
    have hB0 : B s₀ = fun k => if k ∈ S then -(G s₀ *ᵥ X i₀) 2 else 0 := by
      ext k; simp [B, hy0]
    rw [hA0, hB0, hy0, zero_pow two_ne_zero, zero_mul, zero_mul]
    rw [← hGv] at hgood
    rcases hgood with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
    · rw [h1, neg_zero]
      exact defect_cubic_ne_zero_of_zero hS (neg_ne_zero.2 h2)
    · rw [h2, ← mul_neg]
      exact defect_cubic_ne_zero_of_null hS (neg_ne_zero.2 h1) hi
  have hev1 := hF.eventually_ne hF0
  have hev2 : ∀ᶠ s in 𝓝 s₀, ∀ k, k ∉ S → (G s *ᵥ X k) 0 ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k ∈ S
    · exact Eventually.of_forall fun _ h => absurd hk h
    · exact ((hcont _ _).continuousAt.eventually_ne (hoff k hk)).mono fun _ h _ => h
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ :=
    (((hev1.and hev2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {s₀}ᶜ ∈ 𝓝[≠] s₀)).exists
  have hys : y s ≠ 0 := hyne s hs
  have hprop : ∀ k, k ∈ S → ∃ μ : ℂ, μ ≠ 0 ∧ G s *ᵥ X k = μ • (G s *ᵥ X i₀) := by
    intro k hk
    obtain ⟨μ, hμ, h⟩ : IsMultiple (X i₀) (X k) := by simpa [S] using hk
    exact ⟨μ, hμ, by rw [h, Matrix.mulVec_smul]⟩
  refine ⟨G s, hG s, fun k => ?_, fun h0 => hs1 ?_⟩
  · by_cases hk : k ∈ S
    · obtain ⟨μ, hμ, h⟩ := hprop k hk
      rw [h]; exact mul_ne_zero hμ hys
    · exact hs2 k hk
  · have hAs : A s = fun k => y s * ratioA (G s *ᵥ X k) := by
      ext k
      by_cases hk : k ∈ S
      · obtain ⟨μ, hμ, h⟩ := hprop k hk
        simp only [A, hk, ite_true, h, ratioA, Pi.smul_apply, smul_eq_mul]
        change _ = y s * (-(μ * _) / (μ * y s))
        field_simp
      · simp only [A, hk, ite_false]
    have hBs : B s = fun k => y s * ratioL (G s *ᵥ X k) := by
      ext k
      by_cases hk : k ∈ S
      · obtain ⟨μ, hμ, h⟩ := hprop k hk
        simp only [B, hk, ite_true, h, ratioL, Pi.smul_apply, smul_eq_mul]
        change _ = y s * (-(μ * _) / (μ * y s))
        field_simp
      · simp only [B, hk, ite_false]
    rw [hAs, hBs, defect_scale]
    rw [P] at h0
    rw [h0, mul_zero]

/-- **Lemma 4.2.** Given regular initial denominators and some nonzero transverse component, `P ∘ Ψ` does not vanish identically on `𝒢`. -/
theorem exists_P_ne_zero (c L : ℂ) (X : Fin m → Fin 3 → ℂ) (hy : ∀ i, X i 0 ≠ 0)
    (hx : ∃ i, X i 1 ≠ 0 ∨ X i 2 ≠ 0) :
    ∃ G, InGroup c G ∧ (∀ i, (G *ᵥ X i) 0 ≠ 0) ∧
      P c L (fun i => ratioA (G *ᵥ X i)) (fun i => ratioL (G *ᵥ X i)) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hx
  have hI : ∃ j : ℂ, j ^ 2 = -1 ∧ pr j (X i₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon Complex.I Complex.I_sq
    have h2 := hcon (-Complex.I) (by rw [neg_sq, Complex.I_sq])
    simp only [pr] at h1 h2
    have h3 : X i₀ 1 = 0 := by linear_combination (h1 + h2) / 2
    have h4 : X i₀ 2 = 0 := by
      have : Complex.I * X i₀ 2 = 0 := by linear_combination (h1 - h2) / 2
      simpa using this
    rcases hi₀ with h | h
    · exact h h3
    · exact h h4
  obtain ⟨j, hj, hp⟩ := hI
  obtain ⟨H, hH, hHp, hHX⟩ := exists_general c hj X hy i₀ hp
  have hX' : ∀ k, IsMultiple (H *ᵥ X i₀) (H *ᵥ X k) ∨
      (H *ᵥ X k) 0 * pr j (H *ᵥ X i₀) - (H *ᵥ X i₀) 0 * pr j (H *ᵥ X k) ≠ 0 := by
    intro k
    refine (hHX k).imp_left ?_
    rintro ⟨μ, hμ, h⟩
    exact ⟨μ, hμ, by rw [h, Matrix.mulVec_smul]⟩
  obtain ⟨G, hG, hG0, hGP⟩ :=
    exists_P_ne_zero_of_general c L hj (fun k => H *ᵥ X k) i₀ hHp hX'
  refine ⟨G * H, hG.mul hH, fun i => ?_, ?_⟩
  · simpa [Matrix.mulVec_mulVec] using hG0 i
  · simpa [Matrix.mulVec_mulVec] using hGP

end Biharmonic.Orbit
