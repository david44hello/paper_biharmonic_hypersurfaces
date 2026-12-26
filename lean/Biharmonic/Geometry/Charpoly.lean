-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Topology Module Polynomial
open scoped ContDiff

/-! # derivatives of the coefficients of the characteristic polynomial
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coefficient `i` of the characteristic polynomial. -/
def cf (i : ℕ) (T : E →L[ℝ] E) : ℝ := (LinearMap.charpoly (T : E →ₗ[ℝ] E)).coeff i

theorem cf_contDiff (i : ℕ) : ContDiff ℝ ∞ (cf (E := E) i) := by
  let b := finBasis ℝ (E →L[ℝ] E)
  let ψ : (E →L[ℝ] E) →ₗ[ℝ] Module.End ℝ E := ContinuousLinearMap.coeLM ℝ
  have h1 : ContDiff ℝ ∞ (fun x : Fin _ → ℝ => MvPolynomial.eval x ((ψ.polyCharpoly b).coeff i)) :=
    ((AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℝ) ((ψ.polyCharpoly b).coeff i)).contDiff)
  let L : (E →L[ℝ] E) →L[ℝ] (Fin (finrank ℝ (E →L[ℝ] E)) → ℝ) :=
    LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have h2 : ContDiff ℝ ∞ L := L.contDiff
  have h3 : cf (E := E) i =
      fun T => MvPolynomial.eval (L T) ((ψ.polyCharpoly b).coeff i) := by
    funext T
    exact (LinearMap.polyCharpoly_coeff_eval ψ b T i).symm
  rw [h3]
  exact h1.comp h2

theorem cf_curve (i : ℕ) {γ : ℝ → E →L[ℝ] E} {M N : E →L[ℝ] E} (h0 : γ 0 = N)
    (hγ : HasDerivAt γ M 0) : HasDerivAt (fun t => cf i (γ t)) (fderiv ℝ (cf i) N M) 0 := by
  subst h0
  have h := (((cf_contDiff (E := E) i).differentiable (by simp)) (γ 0)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h hγ

/-- Translation. -/
theorem fderiv_cf_one (i : ℕ) (N : E →L[ℝ] E) :
    fderiv ℝ (cf i) N (-1) = (i + 1) * cf (i + 1) N := by
  have h1 : HasDerivAt (fun t : ℝ => N - t • (1 : E →L[ℝ] E)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : E →L[ℝ] E)).const_sub N
  have h2 := cf_curve i (N := N) (by simp) h1
  have h3 : ∀ t : ℝ, cf i (N - t • (1 : E →L[ℝ] E)) =
      (hasseDeriv i (LinearMap.charpoly (N : E →ₗ[ℝ] E))).eval t := by
    intro t
    have : ((N - t • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (N : E →ₗ[ℝ] E) - t • (1 : Module.End ℝ E) := by ext; simp
    rw [cf, this, LinearMap.charpoly_sub_smul, ← taylor_apply, taylor_coeff]
  simp only [h3] at h2
  have h4 := (hasseDeriv i (LinearMap.charpoly (N : E →ₗ[ℝ] E))).hasDerivAt 0
  rw [h2.unique h4, ← coeff_zero_eq_eval_zero, coeff_derivative, hasseDeriv_coeff, cf]
  rw [zero_add, add_comm 1 i, Nat.choose_succ_self_right]
  push_cast
  ring

/-- Rank one perturbation along the kernel. -/
theorem cf_rankOne (i : ℕ) (N : E →L[ℝ] E) {e : E} {η : E →L[ℝ] ℝ} (hη : η e = 1)
    (he : N e = 0) (t : ℝ) :
    cf i (N + t • η.smulRight e) = cf i N - t * cf (i + 1) N := by
  have key : X * LinearMap.charpoly ((N + t • η.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.charpoly (N : E →ₗ[ℝ] E) * (X - C t) := by
    refine mul_left_cancel₀ (X_ne_zero (R := ℝ)) (Polynomial.funext fun x => ?_)
    by_cases hx : x = 0
    · simp [hx]
    have h1 : algebraMap ℝ (Module.End ℝ E) x -
        ((N + t • η.smulRight e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (algebraMap ℝ (Module.End ℝ E) x - (N : E →ₗ[ℝ] E)) ∘ₗ
          LinearMap.transvection (η : E →ₗ[ℝ] ℝ) ((-(t / x)) • e) := by
      ext v
      simp [LinearMap.transvection, he, Module.algebraMap_end_apply, smul_smul]
      field_simp
      module
    simp only [eval_mul, eval_X, LinearMap.eval_charpoly, h1, LinearMap.det_comp,
      LinearMap.transvection.det, eval_sub, eval_C]
    have h2 : 1 + -(t / x) = (x - t) / x := by field_simp; ring
    simp only [map_smul, ContinuousLinearMap.coe_coe, hη, smul_eq_mul, mul_one, h2]
    field_simp
  have := congrArg (fun p => p.coeff (i + 1)) key
  simp only [coeff_X_mul, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at this
  rw [cf, this, cf, cf]; ring

theorem fderiv_cf_rankOne (i : ℕ) (N : E →L[ℝ] E) {e : E} {η : E →L[ℝ] ℝ} (hη : η e = 1)
    (he : N e = 0) : fderiv ℝ (cf i) N (η.smulRight e) = -cf (i + 1) N := by
  have h1 : HasDerivAt (fun t : ℝ => N + t • η.smulRight e) (η.smulRight e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η.smulRight e)).const_add N
  have h2 := cf_curve i (N := N) (by simp) h1
  simp only [cf_rankOne i N hη he] at h2
  have h3 : HasDerivAt (fun t : ℝ => cf i N - t * cf (i + 1) N) (-cf (i + 1) N) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (cf (i + 1) N)).const_sub (cf i N)
  exact h2.unique h3

theorem cf_comm (i : ℕ) (S T : E →L[ℝ] E) : cf i (S * T) = cf i (T * S) := by
  let b := finBasis ℝ E
  have h : ∀ S T : E →L[ℝ] E, LinearMap.charpoly ((S * T : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (LinearMap.toMatrix b b (S : E →ₗ[ℝ] E) * LinearMap.toMatrix b b (T : E →ₗ[ℝ] E)).charpoly := by
    intro S T
    rw [← LinearMap.toMatrix_mul, LinearMap.charpoly_toMatrix]; rfl
  rw [cf, cf, h, h, Matrix.charpoly_mul_comm]

/-- Conjugation invariance, infinitesimally. -/
theorem fderiv_cf_commutator (i : ℕ) (N G : E →L[ℝ] E) :
    fderiv ℝ (cf i) N (G * N - N * G) = 0 := by
  have hp : HasDerivAt (fun t : ℝ => 1 + t • G) G 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const G).const_add (1 : E →L[ℝ] E)
  have hm : HasDerivAt (fun t : ℝ => 1 - t • G) (-G) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const G).const_sub (1 : E →L[ℝ] E)
  have hN := (hasDerivAt_const (0 : ℝ) N).mul hm
  have h1 : HasDerivAt (fun t : ℝ => (1 + t • G) * (N * (1 - t • G))) (G * N - N * G) 0 := by
    convert hp.mul hN using 1
    simp; abel
  have h2 : HasDerivAt (fun t : ℝ => (N * (1 - t • G)) * (1 + t • G)) 0 0 := by
    convert hN.mul hp using 1
    simp
  have e1 := cf_curve i (N := N) (by simp) h1
  have e2 := cf_curve i (N := N) (by simp) h2
  have e3 : (fun t : ℝ => cf i ((1 + t • G) * (N * (1 - t • G)))) =
      fun t : ℝ => cf i ((N * (1 - t • G)) * (1 + t • G)) := funext fun t => cf_comm i _ _
  rw [e3] at e1
  rw [e1.unique e2, map_zero]

theorem cf_low_iff (J : ℕ) (N : E →L[ℝ] E) :
    (∀ i < J, cf i N = 0) ↔ J ≤ finrank ℝ (Module.End.maxGenEigenspace (N : E →ₗ[ℝ] E) 0) := by
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
  constructor
  · intro h
    exact le_natTrailingDegree (LinearMap.charpoly_monic _).ne_zero h
  · intro h i hi
    exact coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le h)

/-- Multiplying by a commuting map does not lower the multiplicity of the eigenvalue zero. -/
theorem cf_mul_commute {J : ℕ} {N S : E →L[ℝ] E} (hc : N * S = S * N)
    (hlow : ∀ i < J, cf i N = 0) : ∀ i < J, cf i (N * S) = 0 := by
  rw [cf_low_iff] at hlow ⊢
  refine hlow.trans (Submodule.finrank_mono fun x hx => ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  simp only [zero_smul, sub_zero] at hk ⊢
  have h1 : (((N * S : E →L[ℝ] E) : E →ₗ[ℝ] E)) ^ k =
      ((S : E →ₗ[ℝ] E)) ^ k * ((N : E →ₗ[ℝ] E)) ^ k := by
    have : ((N * S : E →L[ℝ] E) : E →ₗ[ℝ] E) = (N : E →ₗ[ℝ] E) * (S : E →ₗ[ℝ] E) := rfl
    have hc' : Commute (N : E →ₗ[ℝ] E) (S : E →ₗ[ℝ] E) :=
      congrArg (ContinuousLinearMap.toLinearMap) hc
    rw [this, hc'.mul_pow, (hc'.pow_pow k k).eq]
  rw [h1, mul_apply_eq_comp, hk, map_zero]

theorem fderiv_cf_commute {J : ℕ} {N S : E →L[ℝ] E} (hc : N * S = S * N)
    (hlow : ∀ i < J + 1, cf i N = 0) : fderiv ℝ (cf J) N (N * S) = 0 := by
  have hp : HasDerivAt (fun t : ℝ => 1 + t • S) S 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const S).const_add (1 : E →L[ℝ] E)
  have h1 : HasDerivAt (fun t : ℝ => N * (1 + t • S)) (N * S) 0 := by
    convert (hasDerivAt_const (0 : ℝ) N).mul hp using 1
    simp
  have h2 := cf_curve J (N := N) (by simp) h1
  have h3 : ∀ t : ℝ, cf J (N * (1 + t • S)) = 0 := fun t =>
    cf_mul_commute (J := J + 1) (by simp [mul_add, add_mul, hc]) hlow J (Nat.lt_succ_self J)
  simp only [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- The derivative needed in Lemma 2.2. It replaces the smooth spectral projection. -/
theorem fderiv_cf_total {J : ℕ} {N S G : E →L[ℝ] E} {e : E} {η : E →L[ℝ] ℝ} (hη : η e = 1)
    (he : N e = 0) (hc : N * S = S * N) (hlow : ∀ i < J + 1, cf i N = 0) (r : ℝ) :
    fderiv ℝ (cf J) N (r • (η.smulRight e - 1) + N * S + (G * N - N * G)) =
      r * J * cf (J + 1) N := by
  have h1 := fderiv_cf_one J N
  rw [map_neg] at h1
  rw [map_add, map_add, map_smul, map_sub, fderiv_cf_rankOne J N hη he,
    fderiv_cf_commute hc hlow, fderiv_cf_commutator, smul_eq_mul]
  linear_combination r * h1

/-- Simple eigenvalue zero. -/
theorem ker_of_cf_one {N : E →L[ℝ] E} (h : cf 1 N ≠ 0) {e x : E} (he0 : e ≠ 0) (he : N e = 0)
    (hx : N x = 0) : ∃ a : ℝ, x = a • e := by
  have h1 : finrank ℝ (Module.End.maxGenEigenspace (N : E →ₗ[ℝ] E) 0) ≤ 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
    exact natTrailingDegree_le_of_ne_zero h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h1
  have mem : ∀ y, N y = 0 → y ∈ Module.End.maxGenEigenspace (N : E →ₗ[ℝ] E) 0 := fun y hy =>
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hy]⟩
  obtain ⟨a, ha⟩ := hv ⟨e, mem e he⟩
  obtain ⟨b, hb⟩ := hv ⟨x, mem x hx⟩
  have ha' : a • (v : E) = e := congrArg Subtype.val ha
  have hb' : b • (v : E) = x := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := by rintro rfl; exact he0 (by rw [← ha', zero_smul])
  exact ⟨b / a, by rw [← ha', ← hb', smul_smul, div_mul_cancel₀ _ ha0]⟩

theorem cf_zero_of_ker {N : E →L[ℝ] E} {e : E} (he0 : e ≠ 0) (he : N e = 0) : cf 0 N = 0 := by
  have : Module.End.HasEigenvalue (N : E →ₗ[ℝ] E) 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := e) ⟨by simp [he], he0⟩
  have h2 := (LinearMap.hasEigenvalue_zero_tfae (N : E →ₗ[ℝ] E)).out 1 3
  exact h2.1 this

theorem cf_top (N : E →L[ℝ] E) : cf (finrank ℝ E) N = 1 := by
  have h := LinearMap.charpoly_monic (N : E →ₗ[ℝ] E)
  rw [Monic, leadingCoeff, LinearMap.charpoly_natDegree] at h
  exact h

end Biharmonic
