-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Orbit.Defs

@[expose] public section
noncomputable section

open Matrix Filter
open scoped Topology

namespace Biharmonic.Orbit

/-! ### Unipotent elements and rotations

For `j² = -1` the matrices `shear c j s` are the operators `exp (s 𝒟)` of the proof of Lemma 4.2.
They lie in the group for every `c`, also for `c = 0`. -/

/-- `exp (s 𝒟)` with `𝒟 v = (v₁ + j v₂) w - c v₀ e`, `w = (1,0,0)`, `e = (0,1,j)`. -/
def shear (c j s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, s, s * j;
     -(c * s), 1 - c * s ^ 2 / 2, -(c * s ^ 2 * j / 2);
     -(c * s * j), -(c * s ^ 2 * j / 2), 1 + c * s ^ 2 / 2]

/-- Rotation in the last two coordinates. -/
def rot (C S : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, C, S; 0, -S, C]

theorem shear_mem (c : ℂ) {j : ℂ} (hj : j ^ 2 = -1) (s : ℂ) : InGroup c (shear c j s) where
  gram_eq := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [shear, gram, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
    · linear_combination (c ^ 2 * s ^ 2) * hj
    · linear_combination (c ^ 2 * s ^ 3 / 2) * hj
    · ring
    · linear_combination (c ^ 2 * s ^ 3 / 2) * hj
    · linear_combination (c ^ 2 * s ^ 4 / 4) * hj
    · ring
    · ring
    · ring
    · linear_combination (c * s ^ 2 * (c * s ^ 2 + 4) / 4) * hj
  det_eq := by
    simp [shear, Matrix.det_fin_three]
    linear_combination (c * s ^ 2 * (c * s ^ 2 + 4) / 4) * hj
  col_zero := by
    rintro rfl i
    fin_cases i <;> simp [shear, Matrix.one_apply]

theorem rot_mem (c : ℂ) {C S : ℂ} (h : C ^ 2 + S ^ 2 = 1) : InGroup c (rot C S) where
  gram_eq := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rot, gram, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  det_eq := by
    simp [rot, Matrix.det_fin_three]
    linear_combination h
  col_zero := by
    rintro - i
    fin_cases i <;> simp [rot, Matrix.one_apply]

/-- The linear function `v₁ + j v₂`. -/
def pr (j : ℂ) (v : Fin 3 → ℂ) : ℂ := v 1 + j * v 2

theorem shear_zero (c j s : ℂ) (v : Fin 3 → ℂ) :
    (shear c j s *ᵥ v) 0 = v 0 + s * pr j v := by
  simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pr]; ring

/-- The opposite shear in the coordinate `v₁ + j v₂`. -/
theorem pr_shear_neg (c : ℂ) {j : ℂ} (hj : j ^ 2 = -1) (r : ℂ) (v : Fin 3 → ℂ) :
    pr j (shear c (-j) r *ᵥ v) = pr j v - 2 * c * r * v 0 - c * r ^ 2 * pr (-j) v := by
  simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pr]
  linear_combination (c * r * v 0 + c * r ^ 2 * v 1 / 2) * hj

theorem rot_zero (C S : ℂ) (v : Fin 3 → ℂ) : (rot C S *ᵥ v) 0 = v 0 := by
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_one (C S : ℂ) (v : Fin 3 → ℂ) : (rot C S *ᵥ v) 1 = C * v 1 + S * v 2 := by
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_two (C S : ℂ) (v : Fin 3 → ℂ) : (rot C S *ᵥ v) 2 = -S * v 1 + C * v 2 := by
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem InGroup.mulVec_ne_zero {c : ℂ} {G : Matrix (Fin 3) (Fin 3) ℂ} (h : InGroup c G)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) : G *ᵥ v ≠ 0 := by
  intro h0
  have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 (by simp [h.det_eq])
  exact hv (Matrix.mulVec_injective_of_isUnit hu (by simpa using h0))

/-- After a rotation a nonzero vector `(0, t, n)` has `t = 0`, or it is null. -/
theorem exists_rot (c : ℂ) {v : Fin 3 → ℂ} (hv : v ≠ 0) (h0 : v 0 = 0) :
    ∃ H, InGroup c H ∧ (∀ w : Fin 3 → ℂ, (H *ᵥ w) 0 = w 0) ∧
      (((H *ᵥ v) 1 = 0 ∧ (H *ᵥ v) 2 ≠ 0) ∨
        ∃ j : ℂ, j ^ 2 = -1 ∧ (H *ᵥ v) 1 ≠ 0 ∧ (H *ᵥ v) 2 = j * (H *ᵥ v) 1) := by
  by_cases hg : v 1 ^ 2 + v 2 ^ 2 = 0
  · refine ⟨1, InGroup.one c, fun w => by simp, Or.inr ?_⟩
    have h1 : v 1 ≠ 0 := by
      intro h1
      have h2 : v 2 = 0 := by simpa [h1] using hg
      exact hv (by ext i; fin_cases i <;> simp [h0, h1, h2])
    refine ⟨v 2 / v 1, ?_, by simpa using h1, ?_⟩
    · field_simp
      linear_combination hg
    · simp only [Matrix.one_mulVec]
      field_simp
  · obtain ⟨g, hg'⟩ := IsAlgClosed.exists_pow_nat_eq (v 1 ^ 2 + v 2 ^ 2) (n := 2) (by norm_num)
    have hg0 : g ≠ 0 := by rintro rfl; exact hg (by simpa using hg'.symm)
    refine ⟨rot (v 2 / g) (-v 1 / g), rot_mem c ?_, rot_zero _ _, Or.inl ⟨?_, ?_⟩⟩
    · field_simp
      linear_combination -hg'
    · rw [rot_one]; field_simp; ring
    · rw [rot_two]
      have : -(-v 1 / g) * v 1 + v 2 / g * v 2 = g := by
        field_simp
        linear_combination -hg'
      rw [this]; exact hg0

/-! ### Moving the other vectors off the plane `y = 0` -/

/-- `z` is a nonzero multiple of `x`. -/
def IsMultiple (x z : Fin 3 → ℂ) : Prop := ∃ μ : ℂ, μ ≠ 0 ∧ z = μ • x

theorem eventually_quad_ne_zero {a b d e : ℂ} (h : ¬(a = 0 ∧ b = 0)) :
    ∀ᶠ r in cofinite, a + b * r + d * r ^ 2 + e * r ^ 3 ≠ 0 := by
  let p : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X
    + Polynomial.C d * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X ^ 3
  have hp : p ≠ 0 := by
    intro hp
    apply h
    constructor
    · simpa [p] using congrArg (Polynomial.eval 0) hp
    · simpa [p] using congrArg (fun q => Polynomial.eval 0 (Polynomial.derivative q)) hp
  have hfin : {r | p.IsRoot r}.Finite := Polynomial.finite_setOfPred_isRoot hp
  filter_upwards [hfin.compl_mem_cofinite] with r hr h0
  exact hr (by simpa [p, Polynomial.IsRoot] using h0)

/-- If `x₁ + j x₂ ≠ 0`, one element of the group moves all vectors into general position. -/
theorem exists_general {m : ℕ} (c : ℂ) {j : ℂ} (hj : j ^ 2 = -1) (X : Fin m → Fin 3 → ℂ)
    (hy : ∀ i, X i 0 ≠ 0) (i₀ : Fin m) (hp : pr j (X i₀) ≠ 0) :
    ∃ H, InGroup c H ∧ pr j (H *ᵥ X i₀) ≠ 0 ∧ ∀ k, IsMultiple (X i₀) (X k) ∨
      (H *ᵥ X k) 0 * pr j (H *ᵥ X i₀) - (H *ᵥ X i₀) 0 * pr j (H *ᵥ X k) ≠ 0 := by
  have hj' : (-j) ^ 2 = -1 := by rw [neg_sq, hj]
  have h1 : ∀ᶠ r in cofinite, pr j (shear c (-j) r *ᵥ X i₀) ≠ 0 := by
    refine (eventually_quad_ne_zero (a := pr j (X i₀)) (b := -(2 * c * X i₀ 0))
      (d := -(c * pr (-j) (X i₀))) (e := 0) (fun h => hp h.1)).mono fun r hr => ?_
    rw [pr_shear_neg c hj]
    intro h0; apply hr; linear_combination h0
  have h2 : ∀ k, ∀ᶠ r in cofinite, IsMultiple (X i₀) (X k) ∨
      (shear c (-j) r *ᵥ X k) 0 * pr j (shear c (-j) r *ᵥ X i₀)
        - (shear c (-j) r *ᵥ X i₀) 0 * pr j (shear c (-j) r *ᵥ X k) ≠ 0 := by
    intro k
    by_cases hk : IsMultiple (X i₀) (X k)
    · exact Eventually.of_forall fun _ => Or.inl hk
    refine (eventually_quad_ne_zero
      (a := X k 0 * pr j (X i₀) - X i₀ 0 * pr j (X k))
      (b := pr (-j) (X k) * pr j (X i₀) - pr (-j) (X i₀) * pr j (X k))
      (d := c * (X k 0 * pr (-j) (X i₀) - X i₀ 0 * pr (-j) (X k))) (e := 0)
      ?_).mono fun r hr => Or.inr ?_
    · rintro ⟨ha, hb⟩
      apply hk
      have hμ : X k 0 = pr j (X k) / pr j (X i₀) * X i₀ 0 := by
        field_simp; linear_combination ha
      have hν : pr (-j) (X k) = pr j (X k) / pr j (X i₀) * pr (-j) (X i₀) := by
        field_simp; linear_combination hb
      have hπ : pr j (X k) = pr j (X k) / pr j (X i₀) * pr j (X i₀) := by field_simp
      refine ⟨pr j (X k) / pr j (X i₀), fun h0 => hy k (by rw [hμ, h0, zero_mul]), ?_⟩
      set μ := pr j (X k) / pr j (X i₀)
      simp only [pr] at hν hπ
      ext i
      fin_cases i
      · simpa using hμ
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]
        linear_combination (hν + hπ) / 2
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk]
        linear_combination (j / 2) * (hν - hπ) + (X k 2 - μ * X i₀ 2) * hj
    · rw [pr_shear_neg c hj, pr_shear_neg c hj, shear_zero, shear_zero]
      intro h0; apply hr; linear_combination h0
  obtain ⟨r, hr1, hr2⟩ := (h1.and (eventually_all.2 h2)).exists
  exact ⟨shear c (-j) r, shear_mem c hj' r, hr1, hr2⟩

end Biharmonic.Orbit
