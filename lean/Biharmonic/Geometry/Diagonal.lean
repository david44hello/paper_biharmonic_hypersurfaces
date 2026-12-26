-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Core

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # null gradients and diagonalizable shape operators (end of Theorem 1.3)
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The quotient `s` of the characteristic polynomial by `X ^ J`, evaluated at `N`. -/
def quot (J : ℕ) (N : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑ i ∈ Finset.range (finrank ℝ E + 1 - J), cf (J + i) N • N ^ i

theorem quot_eigen {J : ℕ} {N : E →L[ℝ] E} {b : E} {μ : ℝ} (hb : N b = μ • b) :
    quot J N b = (∑ i ∈ Finset.range (finrank ℝ E + 1 - J), cf (J + i) N * μ ^ i) • b := by
  have hp : ∀ i : ℕ, (N ^ i) b = μ ^ i • b := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_apply_eq_comp, hb, map_smul, ih, smul_smul, pow_succ, mul_comm]
  simp [quot, hp, Finset.sum_smul, smul_smul, sum_apply]

theorem quot_mem_ker {J : ℕ} {N : E →L[ℝ] E} (hd : Diagonalizable N) (hJ : J ≤ finrank ℝ E)
    (hlow : ∀ i < J, cf i N = 0) (v : E) : N (quot J N v) = 0 := by
  obtain ⟨b, d, hb⟩ := hd
  have : (N * quot J N : E →L[ℝ] E).toLinearMap = 0 := by
    refine b.ext fun i => ?_
    change N (quot J N (b i)) = 0
    rw [quot_eigen (hb i), map_smul, hb, smul_smul]
    set σ := ∑ j ∈ Finset.range (finrank ℝ E + 1 - J), cf (J + j) N * d i ^ j with hσ
    have hroot : (LinearMap.charpoly (N : E →ₗ[ℝ] E)).eval (d i) = 0 := by
      have h1 : Module.End.HasEigenvalue (N : E →ₗ[ℝ] E) (d i) :=
        Module.End.hasEigenvalue_of_hasEigenvector (x := b i)
          ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1 h1
    have h2 : d i ^ J * σ = 0 := by
      rw [Polynomial.eval_eq_sum_range, LinearMap.charpoly_natDegree] at hroot
      have h3 : finrank ℝ E + 1 = J + (finrank ℝ E + 1 - J) := by omega
      rw [h3, Finset.sum_range_add] at hroot
      have h4 : ∑ x ∈ Finset.range J,
          (LinearMap.charpoly (N : E →ₗ[ℝ] E)).coeff x * d i ^ x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := hlow x (Finset.mem_range.1 hx)
          rw [cf] at this
          rw [this, zero_mul]
      rw [h4, zero_add] at hroot
      rw [hσ, Finset.mul_sum, ← hroot]
      exact Finset.sum_congr rfl fun x _ => by rw [cf, pow_add]; ring
    rcases mul_eq_zero.1 h2 with h5 | h5
    · rw [eq_zero_of_pow_eq_zero h5, mul_zero, zero_smul]
    · rw [h5, zero_mul, zero_smul]
  exact congrArg (fun f : E →ₗ[ℝ] E => f v) this

variable {c ε : ℝ} {L : Option ℝ} {Ω : Set E} {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {κ : E → ℝ} {G : E → E}

/-- `(∇_X A) V = X(κ) V + (κ - A) ∇_X V` for a section `V` of the eigenbundle of `κ`. -/
theorem Intrinsic.covA_eigen (I : Intrinsic c ε L Ω h Γ A κ G) {u : E} (hu : u ∈ Ω) {V : E → E}
    (hV : DifferentiableAt ℝ V u) (hA : ∀ᶠ v in 𝓝 u, A v (V v) = κ v • V v) (X : E) :
    covEnd Γ A u X (V u) =
      fderiv ℝ κ u X • V u - (A u - κ u • 1) (covVec Γ V u X) := by
  have dA := smooth_diff I.isOpen I.sA hu
  have dk := smooth_diff I.isOpen I.sκ hu
  have e1 := congrArg (fun L : E →L[ℝ] E => L X)
    (Filter.EventuallyEq.fderiv_eq (f₁ := fun v => A v (V v)) (f := fun v => κ v • V v) hA)
  rw [(dA.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv,
    (dk.hasFDerivAt.fun_smul hV.hasFDerivAt).fderiv] at e1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply] at e1
  have e2 : fderiv ℝ A u X (V u) = κ u • fderiv ℝ V u X + fderiv ℝ κ u X • V u -
      A u (fderiv ℝ V u X) := by rw [← e1]; abel
  rw [covEnd_apply, e2, covVec_apply, hA.self_of_nhds]
  simp only [map_smul, sub_apply, smul_apply, one_apply_eq_self, map_add]
  abel

/-- Under the intrinsic equations, an everywhere-null curvature gradient vanishes if the shape operator is real diagonalizable everywhere. -/
theorem Intrinsic.gradient_zero_of_diagonalizable (I : Intrinsic c ε L Ω h Γ A κ G)
    (hnull : ∀ u ∈ Ω, h u (G u) (G u) = 0) (hdiag : ∀ u ∈ Ω, Diagonalizable (A u))
    {u : E} (hu : u ∈ Ω) : G u = 0 := by
  classical
  by_contra hne
  set O : Set E := Ω ∩ G ⁻¹' {0}ᶜ with hOdef
  have hO : IsOpen O := I.sG.continuousOn.isOpen_inter_preimage I.isOpen isOpen_compl_singleton
  have huO : u ∈ O := ⟨hu, hne⟩
  have I' := I.mono hO inter_subset_left
  have hex : ∃ j, ∃ v ∈ O, cf j (A v - κ v • 1) ≠ 0 :=
    ⟨finrank ℝ E, u, huO, by rw [cf_top]; exact one_ne_zero⟩
  obtain ⟨w, hw, hcf⟩ := Nat.find_spec hex
  have hlow : ∀ v ∈ O, ∀ i < Nat.find hex, cf i (A v - κ v • 1) = 0 := by
    intro v hv i hi
    by_contra hc
    exact Nat.find_min hex hi ⟨v, hv, hc⟩
  have hJ : Nat.find hex ≤ finrank ℝ E :=
    Nat.find_min' hex ⟨u, huO, by rw [cf_top]; exact one_ne_zero⟩
  set J := Nat.find hex
  have hdN : ∀ v ∈ O, Diagonalizable (A v - κ v • 1) := by
    intro v hv
    obtain ⟨b, d, hb⟩ := hdiag v hv.1
    exact ⟨b, fun i => d i - κ v, fun i => by simp [hb, sub_smul]⟩
  have sN : ContDiffOn ℝ ∞ (fun v => A v - κ v • (1 : E →L[ℝ] E)) O :=
    I'.sA.sub (I'.sκ.smul contDiffOn_const)
  have sq : ContDiffOn ℝ ∞ (fun v => quot J (A v - κ v • 1)) O :=
    ContDiffOn.sum fun i _ => ((cf_contDiff (J + i)).comp_contDiffOn sN).smul (sN.pow i)
  have hNG : ∀ v ∈ O, (A v - κ v • 1) (G v) = 0 := fun v hv => by simp [I'.eig v hv]
  have hNself : ∀ X Y, h w ((A w - κ w • 1) X) Y = h w X ((A w - κ w • 1) Y) := by
    intro X Y; simp [I'.self w hw]
  -- the gradient is orthogonal to the kernel
  have hker : ∀ Z, (A w - κ w • 1) Z = 0 → h w (G w) Z = 0 := by
    intro Z hZ
    set V : E → E := fun v => quot J (A v - κ v • 1) Z with hVdef
    have sV : ContDiffOn ℝ ∞ V O := sq.clm_apply contDiffOn_const
    have hVA : ∀ v ∈ O, A v (V v) = κ v • V v := by
      intro v hv
      have := quot_mem_ker (hdN v hv) hJ (hlow v hv) Z
      rw [sub_apply, sub_eq_zero] at this
      simpa using this
    have hVw : V w = cf J (A w - κ w • 1) • Z := by
      rw [hVdef]
      simp only
      rw [quot_eigen (μ := 0) (by rw [hZ, zero_smul])]
      congr 1
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
      · simp
      · intro i _ hi; simp [hi]
    have ev : ∀ᶠ v in 𝓝 w, v ∈ O := hO.mem_nhds hw
    have c1 := I'.covA_eigen hw (smooth_diff hO sV hw) (ev.mono hVA) (G w)
    have c2 := I'.covA_eigen hw (smooth_diff hO I'.sG hw) (ev.mono I'.eig) (V w)
    have c3 := I'.codazzi w hw (G w) (V w)
    rw [c1, c2] at c3
    have c4 := congrArg (fun x => h w x Z) c3
    simp only [map_sub, map_smul, sub_apply (F := E →L[ℝ] ℝ), smul_apply (F := E →L[ℝ] ℝ),
      hNself, hZ, map_zero, sub_zero, smul_eq_mul, ← I'.grad w hw, hnull w hw.1, zero_mul, hVw] at c4
    have c6 : cf J (A w - κ w • 1) * (h w (G w) Z * h w (G w) Z) = 0 := by
      linear_combination -c4
    have c5 : h w (G w) Z * h w (G w) Z = 0 := (mul_eq_zero.1 c6).resolve_left hcf
    exact mul_self_eq_zero.1 c5
  obtain ⟨b, d, hb⟩ := hdN w hw
  refine hw.2 (I'.nondeg w hw _ fun Y => ?_)
  have hz : (h w (G w) : E →ₗ[ℝ] ℝ) = 0 := by
    refine b.ext fun i => ?_
    change h w (G w) (b i) = 0
    by_cases hdi : d i = 0
    · exact hker _ (by rw [hb, hdi, zero_smul])
    · have h1 := hNself (G w) (b i)
      rw [hNG w hw, hb, map_smul] at h1
      have h2 : d i * h w (G w) (b i) = 0 := by simpa using h1.symm
      exact (mul_eq_zero.1 h2).resolve_left hdi
  exact congrArg (fun f : E →ₗ[ℝ] ℝ => f Y) hz

end Biharmonic
