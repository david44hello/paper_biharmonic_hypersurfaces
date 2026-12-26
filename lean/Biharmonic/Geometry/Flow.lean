-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Geometry.Core

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # integral curves, parallel frames and the matrix system (2.5)
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem const_of_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {δ : ℝ}
    (hf : ∀ t ∈ Ioo (-δ) δ, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : f t = f 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith [ht.1, ht.2]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv) ht h0

/-- Chain rule along a curve. -/
theorem along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → W} {γ : ℝ → E}
    {t : ℝ} {v : E} (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) v) t :=
  hf.hasFDerivAt.comp_hasDerivAt t hγ

variable [FiniteDimensional ℝ E]

/-- Integral curve of `e` with a parallel frame `P` and its inverse `Q`. -/
theorem exists_flow {O : Set E} (hO : IsOpen O) {u₁ : E} (hu : u₁ ∈ O) {e : E → E}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (se : ContDiffOn ℝ ∞ e O) (sΓ : ContDiffOn ℝ ∞ Γ O) :
    ∃ δ > (0 : ℝ), ∃ (γ : ℝ → E) (P Q : ℝ → E →L[ℝ] E), γ 0 = u₁ ∧ P 0 = 1 ∧ Q 0 = 1 ∧
      ∀ t ∈ Ioo (-δ) δ, γ t ∈ O ∧ HasDerivAt γ (e (γ t)) t ∧
        HasDerivAt P (-(Γ (γ t) (e (γ t)) * P t)) t ∧
        HasDerivAt Q (Q t * Γ (γ t) (e (γ t))) t ∧ Q t * P t = 1 ∧ P t * Q t = 1 := by
  let V : E × (E →L[ℝ] E) × (E →L[ℝ] E) → E × (E →L[ℝ] E) × (E →L[ℝ] E) := fun z =>
    (e z.1, -(Γ z.1 (e z.1) * z.2.1), z.2.2 * Γ z.1 (e z.1))
  have hV : ContDiffAt ℝ 1 V (u₁, 1, 1) := by
    have c1 : ContDiffAt ℝ 1 (fun z : E × (E →L[ℝ] E) × (E →L[ℝ] E) => e z.1) (u₁, 1, 1) :=
      ((se.contDiffAt (hO.mem_nhds hu)).of_le (by simp)).comp (u₁, 1, 1) contDiffAt_fst
    have c2 : ContDiffAt ℝ 1 (fun z : E × (E →L[ℝ] E) × (E →L[ℝ] E) => Γ z.1) (u₁, 1, 1) :=
      ((sΓ.contDiffAt (hO.mem_nhds hu)).of_le (by simp)).comp (u₁, 1, 1) contDiffAt_fst
    have c3 := c2.clm_apply c1
    exact c1.prodMk (((c3.clm_comp (contDiffAt_fst.comp _ contDiffAt_snd)).neg).prodMk
      ((contDiffAt_snd.comp _ contDiffAt_snd).clm_comp c3))
  obtain ⟨α, hα0, δ₁, hδ₁, hα⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  have h0 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := by constructor <;> linarith
  have hγ : ∀ t ∈ Ioo (-δ₁) δ₁, HasDerivAt (fun s => (α s).1) (e (α t).1) t := fun t ht =>
    ((ContinuousLinearMap.fst ℝ E ((E →L[ℝ] E) × (E →L[ℝ] E))).hasFDerivAt
      (x := α t)).comp_hasDerivAt t (hα t ht)
  have hP : ∀ t ∈ Ioo (-δ₁) δ₁, HasDerivAt (fun s => (α s).2.1)
      (-(Γ (α t).1 (e (α t).1) * (α t).2.1)) t := fun t ht =>
    (((ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.snd ℝ E ((E →L[ℝ] E) × (E →L[ℝ] E)))).hasFDerivAt
      (x := α t)).comp_hasDerivAt t (hα t ht)
  have hQ : ∀ t ∈ Ioo (-δ₁) δ₁, HasDerivAt (fun s => (α s).2.2)
      ((α t).2.2 * Γ (α t).1 (e (α t).1)) t := fun t ht =>
    (((ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.snd ℝ E ((E →L[ℝ] E) × (E →L[ℝ] E)))).hasFDerivAt
      (x := α t)).comp_hasDerivAt t (hα t ht)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ∈ O := by
    refine (hγ 0 h0).continuousAt.eventually_mem (hO.mem_nhds ?_)
    rw [hα0]; exact hu
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  have hQP : ∀ t ∈ Ioo (-δ₁) δ₁, (α t).2.2 * (α t).2.1 = 1 := by
    intro t ht
    have := const_of_deriv (f := fun s => (α s).2.2 * (α s).2.1) (δ := δ₁) (fun s hs => by
      have := (hQ s hs).fun_mul (hP s hs)
      convert this using 1
      noncomm_ring) ht
    simpa [hα0] using this
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t => (α t).1, fun t => (α t).2.1, fun t => (α t).2.2,
    by simp [hα0], by simp [hα0], by simp [hα0], fun t ht => ?_⟩
  have ht1 : t ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [ht.1, min_le_left δ₁ δ₂], ht.2.trans_le (min_le_left _ _)⟩
  have ht2 : dist t 0 < δ₂ := by
    rw [Real.dist_0_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right δ₁ δ₂], ht.2.trans_le (min_le_right _ _)⟩
  refine ⟨hball ht2, hγ t ht1, hP t ht1, hQ t ht1, hQP t ht1, ?_⟩
  have h1 := congrArg (ContinuousLinearMap.toLinearMap) (hQP t ht1)
  have h2 := mul_eq_one_comm.1 (h1 : ((α t).2.2 : E →ₗ[ℝ] E) * ((α t).2.1 : E →ₗ[ℝ] E) = 1)
  ext x
  exact congrArg (fun f : E →ₗ[ℝ] E => f x) h2

/-- Coordinates on the kernel of `η`. -/
theorem exists_split {m : ℕ} (hm : finrank ℝ E = m + 1) {η : E →L[ℝ] ℝ} {e : E} (hη : η e = 1) :
    ∃ (ι : (Fin m → ℝ) →ₗ[ℝ] E) (ρ : E →ₗ[ℝ] (Fin m → ℝ)), ρ ∘ₗ ι = LinearMap.id ∧
      (∀ x, ι (ρ x) = x - η x • e) ∧ ∀ y, η (ι y) = 0 := by
  let f : E →ₗ[ℝ] ℝ := η
  have hf : f ≠ 0 := by
    intro h0
    have : f e = 0 := by rw [h0]; rfl
    exact one_ne_zero (hη.symm.trans this)
  have hdim : finrank ℝ (LinearMap.ker f) = finrank ℝ (Fin m → ℝ) := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := f) hf
    simp; omega
  let φ : LinearMap.ker f ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _ hdim
  let π : E →ₗ[ℝ] LinearMap.ker f :=
    LinearMap.codRestrict _ (LinearMap.id - f.smulRight e) fun x => by
      simp [f, hη]
  refine ⟨(LinearMap.ker f).subtype ∘ₗ φ.symm.toLinearMap, φ.toLinearMap ∘ₗ π, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    have h1 : f (φ.symm y : E) = 0 := (φ.symm y).2
    have h2 : π (φ.symm y : E) = φ.symm y := Subtype.ext (by
      change (φ.symm y : E) - f (φ.symm y : E) • e = _
      rw [h1, zero_smul, sub_zero])
    change φ (π (φ.symm y : E)) = y
    rw [h2, LinearEquiv.apply_symm_apply]
  · intro x
    change ((φ.symm (φ (π x)) : LinearMap.ker f) : E) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  · intro y; exact (φ.symm y).2

section Mat
variable {m : ℕ} (ι : (Fin m → ℝ) →ₗ[ℝ] E) (ρ : E →ₗ[ℝ] (Fin m → ℝ))

/-- Complex matrix of the compression of `T` to the complementary block. -/
def mat (T : E →L[ℝ] E) : Block m :=
  (Complex.ofRealHom).mapMatrix (LinearMap.toMatrix' (ρ ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ ι))

/-- `mat` as a linear map over the reals. -/
def matL : (E →L[ℝ] E) →ₗ[ℝ] Block m where
  toFun := mat ι ρ
  map_add' S T := by ext i j; simp [mat, LinearMap.toMatrix'_apply]
  map_smul' r T := by ext i j; simp [mat, LinearMap.toMatrix'_apply]

theorem mat_add (S T : E →L[ℝ] E) : mat ι ρ (S + T) = mat ι ρ S + mat ι ρ T :=
  (matL ι ρ).map_add S T

theorem mat_smul (r : ℝ) (T : E →L[ℝ] E) : mat ι ρ (r • T) = (r : ℂ) • mat ι ρ T := by
  ext i j; simp [mat, LinearMap.toMatrix'_apply]

theorem mat_deriv {f : ℝ → E →L[ℝ] E} {f' : E →L[ℝ] E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => mat ι ρ (f s)) (mat ι ρ f') t := by
  let _ : NormedAddCommGroup (Block m) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Block m) := Matrix.normedSpace
  exact (LinearMap.toContinuousLinearMap (matL ι ρ)).hasFDerivAt.comp_hasDerivAt t hf

variable {ι ρ} {η : E →L[ℝ] ℝ} {e : E} (h1 : ρ ∘ₗ ι = LinearMap.id)
  (h2 : ∀ x, ι (ρ x) = x - η x • e) (h3 : ∀ y, η (ι y) = 0)

include h1 in
theorem mat_one : mat ι ρ 1 = 1 := by
  have : ρ ∘ₗ ((1 : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ ι = LinearMap.id := h1
  rw [mat, this, LinearMap.toMatrix'_id, map_one]

include h3 in
theorem mat_congr {S T : E →L[ℝ] E} (h : ∀ x, η x = 0 → S x = T x) : mat ι ρ S = mat ι ρ T := by
  have : ρ ∘ₗ (S : E →ₗ[ℝ] E) ∘ₗ ι = ρ ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ ι :=
    LinearMap.ext fun y => congrArg ρ (h _ (h3 y))
  rw [mat, mat, this]

include h2 h3 in
theorem mat_mul (S : E →L[ℝ] E) {T : E →L[ℝ] E} (h : ∀ x, η x = 0 → η (T x) = 0) :
    mat ι ρ S * mat ι ρ T = mat ι ρ (S * T) := by
  rw [mat, mat, mat, ← map_mul, ← LinearMap.toMatrix'_comp]
  congr 2
  refine LinearMap.ext fun y => ?_
  simp [h2, h _ (h3 y)]

include h2 in
theorem mat_trace (T : E →L[ℝ] E) : (mat ι ρ T).trace = ((tr T - η (T e) : ℝ) : ℂ) := by
  have e1 : (mat ι ρ T).trace =
      Complex.ofRealHom (LinearMap.toMatrix' (ρ ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ ι)).trace :=
    (AddMonoidHom.map_trace Complex.ofRealHom _).symm
  have e2 : (LinearMap.toMatrix' (ρ ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ ι)).trace =
      LinearMap.trace ℝ (Fin m → ℝ) (ρ ∘ₗ (T : E →ₗ[ℝ] E) ∘ₗ ι) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m)),
      LinearMap.toMatrix_eq_toMatrix']
  have e3 : ((T : E →ₗ[ℝ] E) ∘ₗ ι) ∘ₗ ρ =
      ((T - η.smulRight (T e) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    ext x; simp [h2]
  rw [e1, e2, LinearMap.trace_comp_comm', e3]
  change Complex.ofRealHom (tr (T - η.smulRight (T e))) = _
  rw [tr_sub, tr_smulRight]; rfl

end Mat

variable {c ε L : ℝ} {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {κ : E → ℝ} {G : E → E}

/-- Complexification of a real endomorphism symmetric for some positive inner product. -/
def SymmetricBlock {m : ℕ} (M : Block m) : Prop :=
  ∃ (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : (Fin m → ℝ) → (Fin m → ℝ) → ℝ),
    M = Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' T) ∧
    (∀ x y z, b (x+y) z = b x z + b y z) ∧
    (∀ (a : ℝ) x y, b (a • x) y = a * b x y) ∧
    (∀ x y, b x y = b y x) ∧ (∀ x, x ≠ 0 → 0 < b x x) ∧
    ∀ x y, b (T x) y = b x (T y)

theorem symmetric_mat {m : ℕ} (ι : (Fin m → ℝ) →ₗ[ℝ] E) (ρ : E →ₗ[ℝ] (Fin m → ℝ))
    (hρι : ρ ∘ₗ ι = LinearMap.id) (P Q : E →L[ℝ] E) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (b : Bil E) (hs : ∀ x y, b x y = b y x) (hp : ∀ x, x ≠ 0 → 0 < b x x)
    (T : E →L[ℝ] E)
    (hst : ∀ x, ι (ρ ((Q * T * P) (ι x))) = (Q * T * P) (ι x))
    (hT : ∀ x y, b (T (P (ι x))) (P (ι y)) = b (P (ι x)) (T (P (ι y)))) :
    SymmetricBlock (mat ι ρ (Q * T * P)) := by
  refine ⟨ρ ∘ₗ ((Q*T*P) : E →L[ℝ] E).toLinearMap ∘ₗ ι,
    fun x y => b (P (ι x)) (P (ι y)), rfl, ?_, ?_, fun _ _ => hs _ _, ?_, ?_⟩
  · intros; simp
  · intros; simp
  · intro x hx
    apply hp
    intro h0
    have h1 := congrArg Q h0
    rw [← mul_apply_eq_comp, hQP, one_apply_eq_self, map_zero] at h1
    have h2 := congrArg ρ h1
    rw [← LinearMap.comp_apply, hρι, LinearMap.id_apply, map_zero] at h2
    exact hx h2
  · intro x y
    have hv (v) : P (ι (ρ ((Q*T*P) (ι v)))) = T (P (ι v)) := by
      rw [hst, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp P Q, hPQ, one_apply_eq_self]
    change b (P (ι (ρ ((Q*T*P) (ι x))))) (P (ι y)) = b (P (ι x)) (P (ι (ρ ((Q*T*P) (ι y)))))
    rw [hv, hv, hT]

/-- A gradient curve gives a first-order system. When the normal equation is
present as well, the same curve satisfies the second-order equation. -/
theorem Frame.matrixCurve {Λ : Option ℝ} {ε₀ : ℝ} {O : Set E} {e : E → E} {r : E → ℝ}
    (F : Frame c ε Λ ε₀ O h Γ A κ G e r) (hgeo : ∀ v ∈ O, covVec Γ e v (e v) = 0)
    {u₁ : E} (hu : u₁ ∈ O) {m : ℕ} (hm : finrank ℝ E = m + 1) :
    ∃ (γ : ℝ → E) (B W : ℝ → Block m),
      let k := fun t => (κ (γ t) : ℂ)
      γ 0 = u₁ ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ O ∧ HasDerivAt γ (e (γ t)) t) ∧
      deriv k 0 ≠ 0 ∧
      ((∀ u ∈ O, ∀ x, x ≠ 0 → 0 < h u x x) →
        ∀ᶠ t in 𝓝 (0 : ℝ), SymmetricBlock (B t) ∧ SymmetricBlock (W t)) ∧
      TracePath m ε ε₀ c k B W ∧
      ∀ l : ℝ, Λ = some l → MatrixPath m ε ε₀ c l k B W := by
  obtain ⟨δ, hδ, γ, P, Q, hγ0, hP0, hQ0, hall⟩ := exists_flow F.isOpen hu F.se F.sΓ
  have h00 : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have e0sq : ε₀ * ε₀ = 1 := by rw [← sq, F.eps0]
  set e₁ := e u₁ with he₁
  set η : E →L[ℝ] ℝ := ε₀ • h u₁ e₁ with hηdef
  have hη : η e₁ = 1 := by simp [hηdef, he₁, F.unit u₁ hu, e0sq]
  -- transport of `e`
  have Qe : ∀ t ∈ Ioo (-δ) δ, Q t (e (γ t)) = e₁ := by
    intro t ht
    have := const_of_deriv (f := fun s => Q s (e (γ s))) (δ := δ) (fun s hs => by
      obtain ⟨m1, d1, -, d3, -, -⟩ := hall s hs
      have d4 := along (smooth_diff F.isOpen F.se m1) d1
      have d5 : HasDerivAt (fun s => Q s (e (γ s))) (Q s (covVec Γ e (γ s) (e (γ s)))) s := by
        convert d3.clm_apply d4 using 1
        rw [covVec_apply, map_add, add_comm]; rfl
      rwa [hgeo _ m1, map_zero] at d5) ht
    simpa [hγ0, hQ0] using this
  have Pe : ∀ t ∈ Ioo (-δ) δ, P t e₁ = e (γ t) := by
    intro t ht
    obtain ⟨-, -, -, -, -, hPQ⟩ := hall t ht
    rw [← Qe t ht, ← mul_apply_eq_comp, hPQ]; rfl
  have hPη : ∀ t ∈ Ioo (-δ) δ, ∀ x, h (γ t) (e (γ t)) (P t x) = h u₁ e₁ x := by
    intro t ht x
    have := const_of_deriv (f := fun s => h (γ s) (e (γ s)) (P s x)) (δ := δ) (fun s hs => by
      obtain ⟨m1, d1, d2, -, -, -⟩ := hall s hs
      have d4 := along (smooth_diff F.isOpen F.se m1) d1
      have d6 := along (smooth_diff F.isOpen F.sh m1) d1
      have d5 := (d6.clm_apply d4).clm_apply (d2.clm_apply (hasDerivAt_const s x))
      convert d5 using 1
      have := hgeo _ m1
      rw [covVec_apply] at this
      have h9 := congrArg (fun v => h (γ s) v (P s x)) this
      simp only [map_add, add_apply, map_zero, zero_apply] at h9
      simp only [F.compat _ m1, add_apply, neg_apply, mul_apply_eq_comp,
        map_neg, map_zero, add_zero]
      linarith) ht
    simpa [hγ0, hP0] using this
  -- conjugated operators
  have conj : ∀ {T : E → E →L[ℝ] E}, ContDiffOn ℝ ∞ T O → ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun s => Q s * T (γ s) * P s)
        (Q t * covEnd Γ T (γ t) (e (γ t)) * P t) t := by
    intro T hT t ht
    obtain ⟨m1, d1, d2, d3, -, -⟩ := hall t ht
    have d4 := along (smooth_diff F.isOpen hT m1) d1
    convert (d3.fun_mul d4).fun_mul d2 using 1
    simp only [covEnd, ← ContinuousLinearMap.mul_def]
    noncomm_ring
  have sS : ContDiffOn ℝ ∞ (fun v => -covVec Γ e v) O := F.smooth_covE.neg
  have covS : ∀ v ∈ O, covEnd Γ (fun v => -covVec Γ e v) v (e v) =
      -covEnd Γ (covVec Γ e) v (e v) := by
    intro v hv
    have : fderiv ℝ (fun v => -covVec Γ e v) v = -fderiv ℝ (covVec Γ e) v := by
      rw [fderiv_fun_neg]
    ext x
    simp [covEnd_apply, this]
    abel
  obtain ⟨ι, ρ, i1, i2, i3⟩ := exists_split hm hη
  set Ah : ℝ → E →L[ℝ] E := fun s => Q s * A (γ s) * P s with hAh
  set Sh : ℝ → E →L[ℝ] E := fun s => Q s * (-covVec Γ e (γ s)) * P s with hSh
  -- block structure
  have perp : ∀ t ∈ Ioo (-δ) δ, ∀ x, η (Q t x) = ε₀ * h (γ t) (e (γ t)) x := by
    intro t ht x
    obtain ⟨-, -, -, -, -, hPQ⟩ := hall t ht
    rw [hηdef, smul_apply, ← hPη t ht, ← mul_apply_eq_comp, hPQ]; rfl
  have perp' : ∀ t ∈ Ioo (-δ) δ, ∀ x, η x = 0 → h (γ t) (e (γ t)) (P t x) = 0 := by
    intro t ht x hx
    rw [hPη t ht]
    exact (mul_eq_zero.1 (by simpa [hηdef] using hx)).resolve_left F.eps0ne
  have Aη : ∀ t ∈ Ioo (-δ) δ, ∀ x, η x = 0 → η (Ah t x) = 0 := by
    intro t ht x hx
    have m1 := (hall t ht).1
    change η (Q t (A (γ t) (P t x))) = 0
    rw [perp t ht, ← F.self _ m1, F.Ae m1, map_smul, smul_apply, perp' t ht x hx]; simp
  have Sη : ∀ t ∈ Ioo (-δ) δ, ∀ x, η (Sh t x) = 0 := by
    intro t ht x
    have m1 := (hall t ht).1
    change η (Q t (-(covVec Γ e (γ t) (P t x)))) = 0
    rw [perp t ht, F.symm _ m1, map_neg, neg_apply, F.covE_e m1]; simp
  have Ahe : ∀ t ∈ Ioo (-δ) δ, Ah t e₁ = κ (γ t) • e₁ := by
    intro t ht
    change Q t (A (γ t) (P t e₁)) = _
    rw [Pe t ht, F.Ae (hall t ht).1, map_smul, Qe t ht]
  have She : ∀ t ∈ Ioo (-δ) δ, Sh t e₁ = 0 := by
    intro t ht
    change Q t (-(covVec Γ e (γ t) (P t e₁))) = _
    rw [Pe t ht, hgeo _ (hall t ht).1]; simp
  have trc : ∀ t ∈ Ioo (-δ) δ, ∀ T : E →L[ℝ] E, tr (Q t * T * P t) = tr T := by
    intro t ht T
    obtain ⟨-, -, -, -, -, hPQ⟩ := hall t ht
    have := tr_comm (Q t * T) (P t)
    simp only [← ContinuousLinearMap.mul_def] at this
    rw [this, ← mul_assoc, hPQ, one_mul]
  have AhAh : ∀ t ∈ Ioo (-δ) δ, ∀ S T : E →L[ℝ] E,
      (Q t * S * P t) * (Q t * T * P t) = Q t * (S * T) * P t := by
    intro t ht S T
    obtain ⟨-, -, -, -, -, hPQ⟩ := hall t ht
    calc _ = Q t * S * (P t * Q t) * T * P t := by noncomm_ring
      _ = _ := by rw [hPQ]; noncomm_ring
  have trB : ∀ t ∈ Ioo (-δ) δ, (mat ι ρ (Ah t)).trace = -3 * (κ (γ t) : ℂ) := by
    intro t ht
    rw [mat_trace i2, Ahe t ht, map_smul, hη, trc t ht, F.trace _ (hall t ht).1]
    push_cast; simp; ring
  have trW : ∀ t ∈ Ioo (-δ) δ, (mat ι ρ (Sh t)).trace = ((-tr (covVec Γ e (γ t)) : ℝ) : ℂ) := by
    intro t ht
    rw [mat_trace i2, She t ht, map_zero, trc t ht, tr_neg, sub_zero]
  have trBB : ∀ t ∈ Ioo (-δ) δ, ((mat ι ρ (Ah t)) ^ 2).trace =
      ((tr ((A (γ t)).comp (A (γ t))) - κ (γ t) ^ 2 : ℝ) : ℂ) := by
    intro t ht
    have e2 : (Ah t * Ah t) e₁ = (κ (γ t) * κ (γ t)) • e₁ := by
      rw [mul_apply_eq_comp, Ahe t ht, map_smul, Ahe t ht, smul_smul]
    rw [sq, mat_mul i2 i3 _ (Aη t ht), mat_trace i2, e2, map_smul, hη, AhAh t ht, trc t ht]
    simp [sq, ContinuousLinearMap.mul_def]
  -- derivative of `κ`
  have dk : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun s => (κ (γ s) : ℂ)) ((r (γ t) * ε₀ : ℝ) : ℂ) t := by
    intro t ht
    obtain ⟨m1, d1, -, -, -, -⟩ := hall t ht
    have := along (smooth_diff F.isOpen F.sκ m1) d1
    rw [F.dκ m1, F.unit _ m1] at this
    exact this.ofReal_comp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-δ) δ := isOpen_Ioo.mem_nhds h00
  have hderivk : ∀ t ∈ Ioo (-δ) δ, deriv (fun s => (κ (γ s) : ℂ)) t = ((r (γ t) * ε₀ : ℝ) : ℂ) :=
    fun t ht => (dk t ht).deriv
  refine ⟨γ, fun s => mat ι ρ (Ah s), fun s => mat ι ρ (Sh s), hγ0,
    hev.mono fun t ht => ⟨(hall t ht).1, (hall t ht).2.1⟩, ?_, ?_, ?_⟩
  · rw [hderivk 0 h00]
    exact_mod_cast mul_ne_zero (F.rne _ (hall 0 h00).1) F.eps0ne
  · intro hp
    filter_upwards [hev] with t ht
    obtain ⟨m1, -, -, -, hQP, hPQ⟩ := hall t ht
    constructor
    · refine symmetric_mat ι ρ i1 (P t) (Q t) hQP hPQ (h (γ t)) (F.symm _ m1) (hp _ m1)
        (A (γ t)) ?_ (fun _ _ => F.self _ m1 _ _)
      intro x
      change ι (ρ (Ah t (ι x))) = Ah t (ι x)
      rw [i2, Aη t ht _ (i3 x), zero_smul, sub_zero]
    · refine symmetric_mat ι ρ i1 (P t) (Q t) hQP hPQ (h (γ t)) (F.symm _ m1) (hp _ m1)
        (-covVec Γ e (γ t)) ?_ ?_
      · intro x
        change ι (ρ (Sh t (ι x))) = Sh t (ι x)
        rw [i2, Sη t ht, zero_smul, sub_zero]
      · intro x y
        have hs := F.hess m1 (P t (ι x)) (P t (ι y))
        simp only [F.covG m1, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
          perp' t ht _ (i3 x), perp' t ht _ (i3 y), mul_zero, zero_add] at hs
        have hs' := mul_left_cancel₀ (F.rne _ m1) hs
        rw [neg_apply, neg_apply, map_neg, neg_apply, map_neg, hs', F.symm _ m1]
  suffices path : TracePath m ε ε₀ c (fun s => (κ (γ s) : ℂ))
      (fun s => mat ι ρ (Ah s)) (fun s => mat ι ρ (Sh s)) by
    refine ⟨path, fun l hl => ⟨path, hev.mono fun t ht => ?_⟩⟩
    obtain ⟨m1, d1, -, -, -, -⟩ := hall t ht
    have hk : deriv (fun s => (κ (γ s) : ℂ)) =ᶠ[𝓝 t] fun s => ((r (γ s) * ε₀ : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hderivk s hs
    have d2 := ((along (smooth_diff F.isOpen F.sr m1) d1).mul_const ε₀).ofReal_comp
    refine HasDerivAt.congr_of_eventuallyEq ?_ hk
    convert d2 using 1
    rw [trW t ht, trBB t ht, hderivk t ht, F.dr_dir hl m1]
    push_cast; ring
  refine
    { normal := by exact_mod_cast F.epsq
      tangent := by exact_mod_cast F.eps0
      commute := ?_
      tr := hev.mono trB
      dk := hev.mono fun t ht => (dk t ht).differentiableAt
      dB := hev.mono fun t ht => ?_
      dW := hev.mono fun t ht => ?_ }
  · change mat ι ρ (Ah 0) * mat ι ρ (Sh 0) = mat ι ρ (Sh 0) * mat ι ρ (Ah 0)
    rw [mat_mul i2 i3 _ (fun x _ => Sη 0 h00 x), mat_mul i2 i3 _ (Aη 0 h00), AhAh 0 h00,
      AhAh 0 h00]
    have h9 := F.NS_comm (hall 0 h00).1
    have h10 : A (γ 0) * covVec Γ e (γ 0) = covVec Γ e (γ 0) * A (γ 0) := by
      simpa [sub_mul, mul_sub] using h9
    rw [mul_neg, neg_mul, h10]
  · have m1 := (hall t ht).1
    have d := mat_deriv ι ρ (conj F.sA t ht)
    convert d using 1
    have e1 : mat ι ρ (Ah t) - ((κ (γ t) : ℝ) : ℂ) • (1 : Block m) =
        mat ι ρ (Ah t + (-κ (γ t)) • 1) := by
      rw [mat_add, mat_smul, mat_one i1]; push_cast; rw [neg_smul, sub_eq_add_neg]
    rw [e1, mat_mul i2 i3 _ (fun x _ => Sη t ht x)]
    refine mat_congr i3 fun x hx => ?_
    have h9 := F.covA_dir m1
    change (Ah t + (-κ (γ t)) • 1) (Q t (-(covVec Γ e (γ t) (P t x)))) =
      Q t (covEnd Γ A (γ t) (e (γ t)) (P t x))
    rw [h9]
    simp only [add_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
      ContinuousLinearMap.smulRight_apply, perp' t ht x hx, zero_smul, smul_zero, zero_add,
      sub_apply, neg_apply]
    change Q t (A (γ t) (P t (Q t _))) + _ = _
    rw [← mul_apply_eq_comp (P t), (hall t ht).2.2.2.2.2]
    simp only [one_apply_eq_self, map_neg, map_sub, map_smul]
    module
  · have m1 := (hall t ht).1
    have d := mat_deriv ι ρ (conj sS t ht)
    convert d using 1
    have e1 : mat ι ρ (Sh t) ^ 2 + (ε₀ : ℂ) • ((c : ℂ) • (1 : Block m) +
        ((ε : ℂ) * (κ (γ t) : ℂ)) • mat ι ρ (Ah t)) =
        mat ι ρ (Sh t * Sh t + ε₀ • (c • 1 + (ε * κ (γ t)) • Ah t)) := by
      rw [mat_add, mat_smul, mat_add, mat_smul, mat_smul, mat_one i1, sq,
        mat_mul i2 i3 _ (fun x _ => Sη t ht x)]
      push_cast; rfl
    rw [e1]
    refine mat_congr i3 fun x hx => ?_
    have hPx := perp' t ht x hx
    have h9 := F.riccati hgeo m1 hPx
    have h11 : (Sh t * Sh t) x = Q t (covVec Γ e (γ t) (covVec Γ e (γ t) (P t x))) := by
      rw [hSh]; simp only; rw [AhAh t ht]; simp
    have h12 : Q t (P t x) = x := by
      rw [← mul_apply_eq_comp, (hall t ht).2.2.2.2.1]; rfl
    change (Sh t * Sh t) x + ε₀ • (c • x + (ε * κ (γ t)) • Q t (A (γ t) (P t x))) =
      Q t (covEnd Γ (fun v => -covVec Γ e v) (γ t) (e (γ t)) (P t x))
    rw [covS _ m1, neg_apply, h9, h11]
    simp only [map_neg, map_sub, map_smul, map_add, h12]
    module

/-- Lemma 2.2 for the full system. -/
theorem Frame.matrixPath {ε₀ : ℝ} {O : Set E} {e : E → E} {r : E → ℝ}
    (F : Frame c ε (some L) ε₀ O h Γ A κ G e r) (hgeo : ∀ v ∈ O, covVec Γ e v (e v) = 0)
    {u₁ : E} (hu : u₁ ∈ O) {m : ℕ} (hm : finrank ℝ E = m + 1) :
    ∃ (k : ℝ → ℂ) (B W : ℝ → Block m), MatrixPath m ε ε₀ c L k B W ∧ deriv k 0 ≠ 0 := by
  obtain ⟨γ, B, W, -, -, hd, -, -, he⟩ := F.matrixCurve hgeo hu hm
  exact ⟨_, B, W, he L rfl, hd⟩

/-- Lemma 2.2 with the matrix theorem: the gradient is null everywhere. -/
theorem Intrinsic.null_gradient (hNo : NoMatrixPath) {Ω : Set E}
    (I : Intrinsic c ε (some L) Ω h Γ A κ G) (hn : 2 ≤ finrank ℝ E) {u : E} (hu : u ∈ Ω) :
    h u (G u) (G u) = 0 := by
  by_contra hne
  obtain ⟨ε₀, O, e, r, huO, -, F⟩ := I.exists_frame hu hne
  obtain ⟨u₁, hu₁, hs⟩ := F.exists_simple ⟨u, huO⟩
  set O₁ : Set E := O ∩ (fun v => cf 1 (A v - κ v • 1)) ⁻¹' {0}ᶜ with hO₁
  have hc : ContinuousOn (fun v => cf 1 (A v - κ v • (1 : E →L[ℝ] E))) O :=
    (cf_contDiff (E := E) 1).continuous.comp_continuousOn
      (F.sA.continuousOn.sub (F.sκ.continuousOn.smul continuousOn_const))
  have hO₁o : IsOpen O₁ := hc.isOpen_inter_preimage F.isOpen isOpen_compl_singleton
  have F₁ := F.mono hO₁o inter_subset_left
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ E = m + 1 := ⟨finrank ℝ E - 1, by omega⟩
  obtain ⟨k, B, W, hp, hd⟩ := F₁.matrixPath (fun v hv => F.geodesic hv.1 hv.2)
    (u₁ := u₁) ⟨hu₁, hs⟩ hm
  exact hd (hNo m (by omega) _ _ _ _ k B W hp)

end Biharmonic
