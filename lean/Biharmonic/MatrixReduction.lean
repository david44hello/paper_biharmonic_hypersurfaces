-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.MatrixDefs
public import Biharmonic.MatrixReduction.HolomorphicODE
public import Biharmonic.MatrixReduction.Characters
@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology Matrix.Norms.Operator

namespace Biharmonic

/-! ### The polynomial system -/

/-- The first two equations of Lemma 2.2 in an algebra with a trace, after insertion of
`k = -trace / 3`. -/
def blockField {A : Type*} [Ring A] [Algebra ℂ A] (τ : A → ℂ) (ε ε₀ c : ℂ) (p : A × A) : A × A :=
  ((p.1 - (-τ p.1 / 3) • (1 : A)) * p.2,
    p.2 ^ 2 + ε₀ • (c • (1 : A) + (ε * (-τ p.1 / 3)) • p.1))

theorem contDiff_blockField {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (τ : A →L[ℂ] ℂ)
    (ε ε₀ c : ℂ) : ContDiff ℂ 1 (blockField (fun x => τ x) ε ε₀ c) := by
  unfold blockField
  fun_prop

theorem hasDerivAt_comp_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ => f s) f' t := by
  simpa [Function.comp_def] using hf.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))

/-- A real solution of the polynomial system extends to complex time, inside of every
subalgebra that contains the initial values. -/
theorem exists_complex_solution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] (τ : A →L[ℂ] ℂ) (ε ε₀ c : ℂ) {B W : ℝ → A} (S : Subalgebra ℂ A)
    (hB : B 0 ∈ S) (hW : W 0 ∈ S)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => (B t, W t))
      (blockField (fun x => τ x) ε ε₀ c (B t, W t)) t) :
    ∃ r : ℝ, 0 < r ∧ ∃ b w : ℂ → S,
      (∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt b ((b z - (-τ (b z) / 3) • (1 : S)) * w z) z ∧
        HasDerivAt w (w z ^ 2 + ε₀ • (c • (1 : S) + (ε * (-τ (b z) / 3)) • b z)) z) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), B t = (b t : A) ∧ W t = (w t : A) := by
  let ι : S →L[ℂ] A := LinearMap.toContinuousLinearMap S.val.toLinearMap
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  obtain ⟨r, hr, u, hu0, hu⟩ := exists_holomorphic_solution
    (contDiff_blockField (τ.comp ι) ε ε₀ c) (⟨B 0, hB⟩, ⟨W 0, hW⟩)
  refine ⟨r, hr, fun z => (u z).1, fun z => (u z).2, fun z hz => ?_, ?_⟩
  · have h1 := (ContinuousLinearMap.fst ℂ S S).hasFDerivAt.comp_hasDerivAt z (hu z hz)
    have h2 := (ContinuousLinearMap.snd ℂ S S).hasFDerivAt.comp_hasDerivAt z (hu z hz)
    exact ⟨h1, h2⟩
  have hsmooth := contDiff_blockField τ ε ε₀ c
  obtain ⟨K, s, hs, hK⟩ := (hsmooth.contDiffAt (x := (B 0, W 0))).exists_lipschitzOnWith
  let g : ℝ → A × A := fun t => (ι (u t).1, ι (u t).2)
  have hball : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ ball (0 : ℂ) r :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually
      (ball_mem_nhds 0 hr)
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g
      (blockField (fun x => τ x) ε ε₀ c (g t)) t := by
    filter_upwards [hball] with t ht
    have h1 := ((ι.prodMap ι).hasFDerivAt (x := u t)).comp_hasDerivAt _ (hu t ht)
    exact hasDerivAt_comp_ofReal h1
  have h0 : ((fun t => (B t, W t)) 0) = g 0 := by
    simp only [g, Complex.ofReal_zero, hu0]
    rfl
  have hfs : ∀ᶠ t in 𝓝 (0 : ℝ), (B t, W t) ∈ s :=
    hf.self_of_nhds.continuousAt.eventually hs
  have hgs : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ s := by
    have h1 : s ∈ 𝓝 (g 0) := h0 ▸ hs
    exact hg.self_of_nhds.continuousAt.eventually h1
  have huniq := ODE_solution_unique_of_eventually
    (v := fun _ => blockField (fun x => τ x) ε ε₀ c) (s := fun _ => s)
    (Eventually.of_forall fun _ => hK) (hf.and hfs) (hg.and hgs) h0
  filter_upwards [huniq] with t ht
  exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩

/-- The same extension after application of characters whose sum is the trace: a system of
scalar functions on a disc. -/
theorem exists_scalar_solution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] {m : ℕ} (τ : A →L[ℂ] ℂ) (ε ε₀ c : ℂ) {B W : ℝ → A}
    (S : Subalgebra ℂ A) (hB : B 0 ∈ S) (hW : W 0 ∈ S)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => (B t, W t))
      (blockField (fun x => τ x) ε ε₀ c (B t, W t)) t)
    (χ : Fin m → (S →ₐ[ℂ] ℂ)) (hχ : ∀ x : S, τ (x : A) = ∑ i, χ i x) :
    ∃ r : ℝ, 0 < r ∧ ∃ l a : Fin m → ℂ → ℂ,
      (∀ i, ∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt (l i) ((l i z - -(∑ j, l j z) / 3) * a i z) z) ∧
      (∀ i, ∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt (a i) (a i z ^ 2 + ε₀ * (c + ε * (-(∑ j, l j z) / 3) * l i z)) z) ∧
      ∀ᶠ t : ℝ in 𝓝 0, τ (B t) = ∑ i, l i t ∧ τ (W t) = ∑ i, a i t ∧
        τ (B t ^ 2) = ∑ i, l i t ^ 2 ∧
        ∃ x y : S, B t = (x : A) ∧ W t = (y : A) ∧
          ∀ i, l i t = χ i x ∧ a i t = χ i y := by
  obtain ⟨r, hr, b, w, hd, hreal⟩ := exists_complex_solution τ ε ε₀ c S hB hW hf
  let φ : Fin m → (S →L[ℂ] ℂ) := fun i => LinearMap.toContinuousLinearMap (χ i).toLinearMap
  refine ⟨r, hr, fun i z => χ i (b z), fun i z => χ i (w z), fun i z hz => ?_,
    fun i z hz => ?_, ?_⟩
  · have h1 := (φ i).hasFDerivAt.comp_hasDerivAt z (hd z hz).1
    refine h1.congr_deriv ?_
    change χ i _ = _
    rw [← hχ (b z)]
    simp
  · have h1 := (φ i).hasFDerivAt.comp_hasDerivAt z (hd z hz).2
    refine h1.congr_deriv ?_
    change χ i _ = _
    rw [← hχ (b z)]
    simp only [map_add, map_pow, map_smul, map_one, smul_eq_mul, mul_one]
  · filter_upwards [hreal] with t ht
    refine ⟨by rw [ht.1, hχ], by rw [ht.2, hχ], ?_,
      b t, w t, ht.1, ht.2, fun _ => ⟨rfl, rfl⟩⟩
    rw [ht.1, ← S.coe_pow, hχ]
    simp

/-! ### The scalar system -/

/-- Theorem 2.3 for a scalar system on a disc which satisfies the second order equation only
at real times: the identity theorem and the change of signs by a square root of `ε * ε₀`. -/
theorem deriv_eq_zero_of_scalar (ode : ODERigidity) {m : ℕ} (hm : 1 ≤ m) {ε ε₀ c L : ℂ}
    (hε : ε ^ 2 = 1) (hε₀ : ε₀ ^ 2 = 1) {k : ℝ → ℂ} {l a : Fin m → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hl : ∀ i, ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt (l i) ((l i z - -(∑ j, l j z) / 3) * a i z) z)
    (ha : ∀ i, ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt (a i) (a i z ^ 2 + ε₀ * (c + ε * (-(∑ j, l j z) / 3) * l i z)) z)
    (hk : ∀ᶠ t : ℝ in 𝓝 0, k t = -(∑ i, l i t) / 3)
    (hdd : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (deriv k)
      (deriv k t * (∑ i, a i t) + ε₀ * k t * (ε * (k t ^ 2 + ∑ i, l i t ^ 2) - L)) t) :
    deriv k 0 = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = ε * ε₀ := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    have h1 : (ε * ε₀) ^ 2 = 1 := by rw [mul_pow, hε, hε₀, one_mul]
    rw [← hs] at h1
    norm_num at h1
  let K : ℂ → ℂ := fun z => -(∑ i, l i z) / 3
  have hlD : ∀ i, DifferentiableOn ℂ (l i) (ball 0 r) := fun i z hz =>
    (hl i z hz).differentiableAt.differentiableWithinAt
  have haD : ∀ i, DifferentiableOn ℂ (a i) (ball 0 r) := fun i z hz =>
    (ha i z hz).differentiableAt.differentiableWithinAt
  have hK : DifferentiableOn ℂ K (ball 0 r) :=
    ((DifferentiableOn.fun_sum fun i _ => hlD i).fun_neg).div_const 3
  have hK1 : DifferentiableOn ℂ (deriv K) (ball 0 r) := hK.deriv isOpen_ball
  have hK2 : DifferentiableOn ℂ (deriv (deriv K)) (ball 0 r) := hK1.deriv isOpen_ball
  have hat : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball 0 r) → ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt f (deriv f z) z := fun hf z hz =>
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  let G : ℂ → ℂ := fun z => deriv (deriv K) z -
    (deriv K z * (∑ i, a i z) + ε₀ * K z * (ε * (K z ^ 2 + ∑ i, l i z ^ 2) - L))
  have hG : DifferentiableOn ℂ G (ball 0 r) := by
    have h1 : DifferentiableOn ℂ (fun z => ∑ i, a i z) (ball 0 r) :=
      DifferentiableOn.fun_sum fun i _ => haD i
    have h2 : DifferentiableOn ℂ (fun z => ∑ i, l i z ^ 2) (ball 0 r) :=
      DifferentiableOn.fun_sum fun i _ => (hlD i).pow 2
    exact hK2.sub ((hK1.mul h1).add
      ((hK.const_mul ε₀).mul ((((hK.pow 2).add h2).const_mul ε).sub_const L)))
  have hball : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ ball (0 : ℂ) r :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually
      (ball_mem_nhds 0 hr)
  have hk1 : ∀ᶠ t : ℝ in 𝓝 0, deriv k t = deriv K t := by
    filter_upwards [hk.eventually_nhds, hball] with t h1 h2
    exact (EventuallyEq.deriv_eq h1).trans (hasDerivAt_comp_ofReal (hat hK t h2)).deriv
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, G t = 0 := by
    filter_upwards [hk1.eventually_nhds, hball, hdd, hk, hk1] with t h1 h2 h3 h4 h5
    have h6 := (hasDerivAt_comp_ofReal (hat hK1 t h2)).congr_of_eventuallyEq h1
    have h7 := h6.unique h3
    rw [h5, h4] at h7
    exact sub_eq_zero.mpr h7
  have hpunct : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), G z = 0 :=
    (hG.analyticAt (ball_mem_nhds 0 hr)).frequently_zero_iff_eventually_zero.mp
      (hpunct.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently)
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.mp (hzero.and (ball_mem_nhds 0 hr))
  have hsol : Solves m (ε₀ * c) (ε₀ * L) (fun z => s * K z) (fun i z => s * l i z) a V := by
    refine ⟨(hK.mono fun z hz => (hV z hz).2).const_mul s, fun i z hz => ?_, fun i z hz => ?_,
      fun z hz => ?_, fun z hz => ?_⟩
    · refine ((hl i z (hV z hz).2).const_mul s).congr_deriv ?_
      simp only [K]
      ring
    · refine (ha i z (hV z hz).2).congr_deriv ?_
      simp only [K]
      linear_combination -(-(∑ j, l j z) / 3) * l i z * hs
    · simp only [K, ← Finset.mul_sum]
      ring
    · have h1 : deriv (fun z => s * K z) = fun z => s * deriv K z :=
        funext fun z => deriv_const_mul_field s
      rw [h1]
      refine ((hat hK1 z (hV z hz).2).const_mul s).congr_deriv ?_
      have h2 : deriv (deriv K) z = _ := sub_eq_zero.mp (hV z hz).1
      rw [h2]
      simp only [mul_pow, ← Finset.mul_sum]
      linear_combination -s * K z * (K z ^ 2 + ∑ i, l i z ^ 2) * hs
  have hconst := ode m hm (ε₀ * c) (ε₀ * L) _ _ a V hVo 0 h0V hsol
  have hkc : k =ᶠ[𝓝 0] fun _ => K 0 := by
    filter_upwards [hk, (Complex.continuous_ofReal.tendsto' 0 0
      Complex.ofReal_zero).eventually hconst] with t h1 h2
    exact h1.trans (mul_left_cancel₀ hs0 h2)
  exact hkc.deriv_eq.trans (deriv_const 0 (K 0))

/-! ### The matrix path -/

/-- The trace as a continuous linear map. -/
def blockTrace (m : ℕ) : Block m →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin m) ℂ ℂ)

theorem blockTrace_apply {m : ℕ} (x : Block m) : blockTrace m x = x.trace := rfl

theorem TracePath.hasDerivAt_blockField {m : ℕ} {ε ε₀ c : ℂ} {k : ℝ → ℂ} {B W : ℝ → Block m}
    (h : TracePath m ε ε₀ c k B W) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => (B t, W t))
      (blockField (fun x => blockTrace m x) ε ε₀ c (B t, W t)) t := by
  filter_upwards [h.tr, h.dB, h.dW] with t h1 h2 h3
  have hk : k t = -blockTrace m (B t) / 3 := by
    rw [blockTrace_apply, h1]; ring
  rw [hk] at h2 h3
  exact h2.prodMk h3

/-- The algebra generated by the two initial values. -/
def initialAlgebra {m : ℕ} (B W : ℝ → Block m) : Subalgebra ℂ (Block m) :=
  Algebra.adjoin ℂ {B 0, W 0}

theorem initialAlgebra_comm {m : ℕ} {B W : ℝ → Block m} (h : Commute (B 0) (W 0)) :
    ∀ x ∈ initialAlgebra B W, ∀ y ∈ initialAlgebra B W, x * y = y * x := by
  have h1 : ({B 0, W 0} : Set (Block m)).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact h
    · exact h.symm
    · exact Commute.refl _
  have h2 := Algebra.isMulCommutative_adjoin ℂ h1
  intro x hx y hy
  exact setLike_mul_comm (s := Algebra.adjoin ℂ {B 0, W 0}) hx hy

/-- The reduction after Lemma 2.2: Theorem 2.3 excludes matrix paths with `k' ≠ 0`. -/
theorem noMatrixPath_of_odeRigidity (ode : ODERigidity) : NoMatrixPath := by
  intro m hm ε ε₀ c L k B W h
  obtain ⟨χ, hχ⟩ := exists_characters (initialAlgebra B W) (initialAlgebra_comm h.commute)
  obtain ⟨r, hr, l, a, hl, ha, hreal⟩ := exists_scalar_solution (blockTrace m) ε ε₀ c
    (initialAlgebra B W) (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
    h.hasDerivAt_blockField χ hχ
  refine deriv_eq_zero_of_scalar ode hm h.normal h.tangent (L := L) hr hl ha ?_ ?_
  · filter_upwards [hreal, h.tr] with t h1 h2
    have h3 : (B t).trace = ∑ i, l i t := h1.1
    rw [← h3, h2]
    ring
  · filter_upwards [hreal, h.dd] with t h1 h2
    have h3 : (W t).trace = ∑ i, a i t := h1.2.1
    have h4 : (B t ^ 2).trace = ∑ i, l i t ^ 2 := h1.2.2.1
    rw [← h3, ← h4]
    exact h2

/-! ### Constant paths -/

/-- A constant path: the block is a multiple of the identity and `W = 0`. -/
theorem matrixPath_constant {m : ℕ} (hm : 1 ≤ m) {ε ε₀ : ℂ} (hε : ε ^ 2 = 1) (hε₀ : ε₀ ^ 2 = 1)
    (κ : ℂ) :
    MatrixPath m ε ε₀ (3 * ε * κ ^ 2 / m) (ε * (κ ^ 2 + 9 * κ ^ 2 / m)) (fun _ => κ)
      (fun _ => (-3 * κ / m) • (1 : Block m)) (fun _ => 0) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨hε, hε₀, Commute.zero_right _, Eventually.of_forall fun t => ?_,
    Eventually.of_forall fun t => differentiableAt_const κ, Eventually.of_forall fun t => ?_,
    Eventually.of_forall fun t => ?_⟩, Eventually.of_forall fun t => ?_⟩
  · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  · rw [mul_zero]
    exact hasDerivAt_const t _
  · have h1 : 3 * ε * κ ^ 2 / m + ε * κ * (-3 * κ / m) = 0 := by ring
    rw [smul_smul, ← add_smul, h1, zero_smul, smul_zero, add_zero, zero_pow two_ne_zero]
    exact hasDerivAt_const t _
  · have h1 : deriv (fun _ : ℝ => κ) = fun _ => 0 := funext fun x => deriv_const x κ
    have h2 : (((-3 * κ / m) • (1 : Block m)) ^ 2).trace = 9 * κ ^ 2 / m := by
      rw [smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp
      ring
    rw [h1, h2]
    simpa using hasDerivAt_const t (0 : ℂ)

/-- The hypotheses of `NoMatrixPath` have solutions with `k ≠ 0`, for every size and all signs. -/
theorem exists_matrixPath_ne_zero {m : ℕ} (hm : 1 ≤ m) {ε ε₀ : ℂ} (hε : ε ^ 2 = 1)
    (hε₀ : ε₀ ^ 2 = 1) :
    ∃ (c L : ℂ) (k : ℝ → ℂ) (B W : ℝ → Block m), MatrixPath m ε ε₀ c L k B W ∧ k 0 ≠ 0 :=
  ⟨_, _, _, _, _, matrixPath_constant hm hε hε₀ 1, one_ne_zero⟩

end Biharmonic
