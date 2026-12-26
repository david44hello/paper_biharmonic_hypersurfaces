-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.SphereWitness.Umbilic

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Clifford: hypersurfaces of the unit sphere with constant shape operator, in coordinates

`ψ` parametrizes an open set of the unit sphere of `V`, `f` is an immersion of codimension one and
`ν : E → V` is a unit normal of `ψ ∘ f` in the sphere with `dν = -d(ψ ∘ f) ∘ A`, for a fixed
endomorphism `A` of the coordinate space. Then `A` is the shape operator, and the hypersurface is
biharmonic exactly if `tr A = 0` or `tr A² = n`. -/

namespace Biharmonic
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At each point two unit normals of sign ε = 1 and their shape operators agree up to the same sign. -/
theorem Hypersurface.shape_sign {c₀ : ℝ} {g : F → Bil F} {U : Set F} {f ξ ξ₀ : E → F}
    {Ω O : Set E} (H : Hypersurface c₀ g U f Ω) (N₀ : UnitNormal 1 g f Ω ξ₀)
    (N : UnitNormal 1 g f O ξ) (hO : O ⊆ Ω) {u : E} (hu : u ∈ O) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ shape g f ξ u = c • shape g f ξ₀ u := by
  obtain ⟨c, hc⟩ : ∃ c : E → ℝ, ∀ v, c v = g (f v) (ξ v) (ξ₀ v) := ⟨_, fun _ => rfl⟩
  have sc : ContDiffOn ℝ ∞ c O :=
    (((H.sg.mono hO).clm_apply N.smooth).clm_apply (N₀.smooth.mono hO)).congr fun v _ => hc v
  have h0 : ∀ v ∈ O, ξ v = c v • ξ₀ v := by
    intro v hv
    have h2 := N₀.unit v (hO hv)
    have hne : ξ₀ v ≠ 0 := by
      intro hz
      rw [hz, map_zero] at h2
      exact zero_ne_one h2
    refine sub_eq_zero.1 (H.complete (hO hv) (N₀.normal v (hO hv)) hne (fun Y => ?_) ?_)
    · simp [N.normal v hv Y, N₀.normal v (hO hv) Y]
    · simp [h2, hc]
  have hsq : ∀ v ∈ O, c v ^ 2 = 1 := by
    intro v hv
    have h1 := N.unit v hv
    rw [h0 v hv] at h1
    simp only [map_smul, smul_apply, N₀.unit v (hO hv), smul_eq_mul, mul_one] at h1
    rw [sq]; exact h1
  have dc := (smooth_diff N.isOpen sc hu).hasFDerivAt
  have hne : c u ≠ 0 := by
    intro hz; have := hsq u hu; rw [hz] at this; norm_num at this
  have hd : fderiv ℝ c u = 0 := by
    have e0 : (fun w => c w ^ 2) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [N.isOpen.mem_nhds hu] with w hw using hsq w hw
    have h1 := (dc.pow 2).unique ((hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq e0)
    ext X
    have h5 := congrArg (fun L : E →L[ℝ] ℝ => L X) h1
    simp only [Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, zero_apply] at h5
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero hne)
  refine ⟨c u, hsq u hu, ?_⟩
  have hcov : ∀ X, covAlong g f ξ u X = c u • covAlong g f ξ₀ u X := by
    intro X
    have e0 : ξ =ᶠ[𝓝 u] fun w => c w • ξ₀ w := by
      filter_upwards [N.isOpen.mem_nhds hu] with w hw using h0 w hw
    have d0 := (smooth_diff H.openΩ N₀.smooth (hO hu)).hasFDerivAt
    have d1 : fderiv ℝ (fun w => c w • ξ₀ w) u = _ := (dc.smul d0).fderiv
    rw [covAlong_apply, covAlong_apply, e0.fderiv_eq, d1, hd, h0 u hu]
    simp [smul_add]
  have hnd := H.nondeg u (hO hu)
  ext X
  refine hnd.ext fun Y => ?_
  have h1 := shape_spec (ξ := ξ₀) hnd X Y
  rw [shape_spec hnd, hcov]
  simp only [map_smul, smul_apply, h1, smul_neg]

/-- A piece of hypersurface of the unit sphere whose shape operator is `A` in the coordinates,
with the unit normal `ν`, a vector of `V`. -/
structure ConstShape (ψ : F → V) (U : Set F) (f : E → F) (Ω : Set E) (ν : E → V)
    (A : E →L[ℝ] E) : Prop where
  patch : SpherePatch ψ U
  imm : IsoImm (induced (flat V) ψ) U f Ω
  codim : finrank ℝ F = finrank ℝ E + 1
  smooth : ContDiffOn ℝ ∞ ν Ω
  perp : ∀ u ∈ Ω, inner ℝ (ν u) (ψ (f u)) = (0 : ℝ)
  normal : ∀ u ∈ Ω, ∀ X, inner ℝ (ν u) (fderiv ℝ ψ (f u) (fderiv ℝ f u X)) = (0 : ℝ)
  unit : ∀ u ∈ Ω, inner ℝ (ν u) (ν u) = (1 : ℝ)
  wein : ∀ u ∈ Ω, HasFDerivAt ν (-((fderiv ℝ ψ (f u)).comp ((fderiv ℝ f u).comp A))) u

namespace ConstShape
variable {ψ : F → V} {U : Set F} {f : E → F} {Ω : Set E} {ν : E → V} {A : E →L[ℝ] E}
  (S : ConstShape ψ U f Ω ν A) {u : E}
include S

theorem hyper : Hypersurface 1 (induced (flat V) ψ) U f Ω :=
  { S.imm with
    codim := S.codim
    curvature := S.patch.curvature_one.curvature }

theorem lift_xi (hu : u ∈ Ω) : fderiv ℝ ψ (f u) (sphLift ψ (f u) (ν u)) = ν u :=
  S.patch.fderiv_sphLift (S.imm.maps hu) (S.perp u hu)

theorem smooth_xi : ContDiffOn ℝ ∞ (fun v => sphLift ψ (f v) (ν v)) Ω := by
  have h1 := (smooth_inverse S.patch.toIsoImm.sind S.patch.nondeg).comp S.imm.smooth S.imm.maps
  have h2 := S.patch.toIsoImm.sθ.comp S.imm.smooth S.imm.maps
  have h3 : ContDiffOn ℝ ∞ (fun v => innerSL ℝ (ν v)) Ω :=
    (innerSL ℝ (E := V)).contDiff.comp_contDiffOn S.smooth
  exact h1.clm_apply (h3.clm_comp h2)

/-- The unit normal field in coordinates. -/
theorem unitNormal :
    UnitNormal 1 (induced (flat V) ψ) f Ω (fun v => sphLift ψ (f v) (ν v)) where
  isOpen := S.imm.openΩ
  epsq := by norm_num
  smooth := S.smooth_xi
  normal u hu X := by
    rw [induced_apply, flat_apply, S.lift_xi hu, S.normal u hu]
  unit u hu := by
    rw [induced_apply, flat_apply, S.lift_xi hu, S.unit u hu]

/-- The shape operator is `A`. -/
theorem shape_eq (hu : u ∈ Ω) :
    shape (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v)) u = A := by
  have hv := S.imm.maps hu
  set ξ : E → F := fun v => sphLift ψ (f v) (ν v) with hξ
  -- `dψ (∇̃_X ξ) = -dψ (df (A X)) + ⟨df X, ξ⟩ ψ`
  have key : ∀ X, fderiv ℝ ψ (f u) (covAlong (induced (flat V) ψ) f ξ u X) =
      -fderiv ℝ ψ (f u) (fderiv ℝ f u (A X)) +
        induced (flat V) ψ (f u) (fderiv ℝ f u X) (ξ u) • ψ (f u) := by
    intro X
    have d1 := (smooth_diff S.patch.openΩ S.patch.toIsoImm.sθ hv).hasFDerivAt.comp u
      (smooth_diff S.imm.openΩ S.imm.smooth hu).hasFDerivAt
    have d2 := d1.clm_apply (smooth_diff S.imm.openΩ S.smooth_xi hu).hasFDerivAt
    have e0 : (fun v => (fderiv ℝ ψ ∘ f) v (ξ v)) =ᶠ[𝓝 u] ν := by
      filter_upwards [S.imm.openΩ.mem_nhds hu] with v hv using S.lift_xi hv
    have e1 := congrArg (fun L : E →L[ℝ] V => L X)
      (d2.unique ((S.wein u hu).congr_of_eventuallyEq e0))
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      neg_apply, Function.comp_apply] at e1
    rw [S.patch.second hv] at e1
    rw [covAlong_apply, map_add, ← e1]
    simp only [pull, ContinuousLinearMap.comp_apply, hξ]
    abel
  ext X
  refine (S.imm.nondeg u hu).ext fun Y => ?_
  have h1 := S.patch.normal.normal _ hv (fderiv ℝ f u Y)
  rw [flat_apply] at h1
  rw [shape_spec (S.imm.nondeg u hu), induced_apply (flat V), flat_apply, key, inner_add_left,
    inner_neg_left, inner_smul_left, h1]
  simp [induced_apply]

theorem meanCurv_eq (hu : u ∈ Ω) :
    meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v)) u =
      (finrank ℝ E : ℝ)⁻¹ * tr A := by
  rw [meanCurv, S.shape_eq hu, one_mul]

theorem grad_zero (hu : u ∈ Ω) : grad (induced (induced (flat V) ψ) f)
    (meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v))) u = 0 := by
  have e0 : meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v)) =ᶠ[𝓝 u]
      fun _ => (finrank ℝ E : ℝ)⁻¹ * tr A := by
    filter_upwards [S.imm.openΩ.mem_nhds hu] with w hw using S.meanCurv_eq hw
  rw [grad, e0.fderiv_eq]; simp

theorem lapl_zero (hu : u ∈ Ω) : lapl (induced (induced (flat V) ψ) f)
    (meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v))) u = 0 := by
  have e0 : grad (induced (induced (flat V) ψ) f)
      (meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v))) =ᶠ[𝓝 u]
        fun _ => (0 : E) := by
    filter_upwards [S.imm.openΩ.mem_nhds hu] with v hv using S.grad_zero hv
  have : covVec (christoffel (induced (induced (flat V) ψ) f))
      (grad (induced (induced (flat V) ψ) f)
        (meanCurv 1 (induced (flat V) ψ) f (fun v => sphLift ψ (f v) (ν v)))) u = 0 := by
    ext X
    rw [covVec_apply, e0.fderiv_eq, S.grad_zero hu]; simp
  rw [lapl, this]; simp [tr]

/-- Equation (1.1): `tr A = 0` or `tr A² = L`. -/
theorem meanEq_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) (L : ℝ) :
    roughLap (induced (flat V) ψ) f (meanVec (induced (flat V) ψ) f) u =
        L • meanVec (induced (flat V) ψ) f u ↔ tr A = 0 ∨ tr (A.comp A) = L := by
  have hn1 : (finrank ℝ E : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  rw [S.hyper.split_iff S.unitNormal subset_rfl hu hn, S.grad_zero hu, S.lapl_zero hu,
    S.meanCurv_eq hu, S.shape_eq hu]
  constructor
  · rintro ⟨-, h⟩
    by_cases h0 : tr A = 0
    · exact Or.inl h0
    · right
      have h1 : (finrank ℝ E : ℝ)⁻¹ * tr A ≠ 0 := mul_ne_zero hn1 h0
      exact mul_left_cancel₀ h1 (by linear_combination h)
  · rintro (h | h)
    · simp [h]
    · refine ⟨by simp, ?_⟩
      rw [h]; ring

/-- The bitension field vanishes exactly if `tr A = 0` or `tr A² = n`. -/
theorem bitension_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    bitension (induced (flat V) ψ) f u = 0 ↔ tr A = 0 ∨ tr (A.comp A) = finrank ℝ E := by
  rw [S.hyper.biharmonic_iff hn hu, S.meanEq_iff hn hu, mul_one]

/-- `⟨H⃗, H⃗⟩ = (tr A / n)²`. -/
theorem sqMean_eq (hu : u ∈ Ω) :
    sqMean (induced (flat V) ψ) f u = ((finrank ℝ E : ℝ)⁻¹ * tr A) ^ 2 := by
  rw [S.hyper.sqMean_eq S.unitNormal subset_rfl hu, S.meanCurv_eq hu, one_mul]

theorem minimal_iff (hn : finrank ℝ E ≠ 0) (hu : u ∈ Ω) :
    meanVec (induced (flat V) ψ) f u = 0 ↔ tr A = 0 := by
  have hn1 : (finrank ℝ E : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  constructor
  · intro h
    have h1 := S.sqMean_eq hu
    rw [sqMean, h, map_zero] at h1
    exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero h1.symm)).resolve_left hn1
  · intro h
    refine S.hyper.meanVec_zero hu ?_
    rw [S.sqMean_eq hu, h]; simp

/-- At each point any other local unit normal is `± ν`, and its shape operator is `± A` with the same sign. -/
theorem shape_normal {ε : ℝ} {ξ : E → F} {O : Set E}
    (N : UnitNormal ε (induced (flat V) ψ) f O ξ) (hO : O ⊆ Ω) (hu : u ∈ O) :
    ε = 1 ∧ ∃ c : ℝ, c ^ 2 = 1 ∧ shape (induced (flat V) ψ) f ξ u = c • A := by
  have hε : ε = 1 := by
    have h1 := N.unit u hu
    rw [induced_apply, flat_apply] at h1
    have h2 : 0 ≤ ε := h1 ▸ real_inner_self_nonneg
    exact (pow_eq_one_iff_of_nonneg h2 two_ne_zero).1 N.epsq
  subst hε
  obtain ⟨c, hc, h⟩ := S.hyper.shape_sign S.unitNormal N hO hu
  exact ⟨rfl, c, hc, by rw [h, S.shape_eq (hO hu)]⟩

/-- `|A|²` for each local unit normal field. -/
theorem trace_sq_normal {ε : ℝ} {ξ : E → F} {O : Set E}
    (N : UnitNormal ε (induced (flat V) ψ) f O ξ) (hO : O ⊆ Ω) (hu : u ∈ O) :
    tr ((shape (induced (flat V) ψ) f ξ u).comp (shape (induced (flat V) ψ) f ξ u)) =
      tr (A.comp A) := by
  obtain ⟨-, c, hc, h⟩ := S.shape_normal N hO hu
  have e : (c • A).comp (c • A) = c ^ 2 • A.comp A := by
    ext X; simp [smul_smul, sq]
  rw [h, e, hc, one_smul]

/-- `H²` for each local unit normal field. -/
theorem meanCurv_sq_normal {ε : ℝ} {ξ : E → F} {O : Set E}
    (N : UnitNormal ε (induced (flat V) ψ) f O ξ) (hO : O ⊆ Ω) (hu : u ∈ O) :
    meanCurv ε (induced (flat V) ψ) f ξ u ^ 2 = ((finrank ℝ E : ℝ)⁻¹ * tr A) ^ 2 := by
  obtain ⟨hε, c, hc, h⟩ := S.shape_normal N hO hu
  rw [meanCurv, h, hε, tr_smul]
  linear_combination ((finrank ℝ E : ℝ)⁻¹ * tr A) ^ 2 * hc

end ConstShape

section Product
variable {E₁ E₂ V₁ V₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]

variable (E₁ E₂) in
/-- The endomorphism `a ⊕ b`. -/
def splitOp (a b : ℝ) : E₁ × E₂ →L[ℝ] E₁ × E₂ :=
  (a • ContinuousLinearMap.id ℝ E₁).prodMap (b • ContinuousLinearMap.id ℝ E₂)

theorem splitOp_apply (a b : ℝ) (X : E₁ × E₂) : splitOp E₁ E₂ a b X = (a • X.1, b • X.2) := rfl

theorem tr_splitOp (a b : ℝ) :
    tr (splitOp E₁ E₂ a b) = a * finrank ℝ E₁ + b * finrank ℝ E₂ := by
  have h : ((splitOp E₁ E₂ a b : E₁ × E₂ →L[ℝ] E₁ × E₂) : E₁ × E₂ →ₗ[ℝ] E₁ × E₂) =
      LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id) := by ext <;> rfl
  rw [tr, h, LinearMap.trace_prodMap']
  simp

theorem splitOp_comp (a b : ℝ) :
    (splitOp E₁ E₂ a b).comp (splitOp E₁ E₂ a b) = splitOp E₁ E₂ (a ^ 2) (b ^ 2) := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp only [ContinuousLinearMap.comp_apply, splitOp_apply, smul_smul, sq]

/-- A piece of the product of the spheres of radius `s` and `t`, `s² + t² = 1`, in the unit sphere.
The factors lie in the orthogonal subspaces `α V₁` and `β V₂` of `V`. -/
structure ProductPatch (ψ₁ : E₁ → V₁) (U₁ : Set E₁) (ψ₂ : E₂ → V₂) (U₂ : Set E₂) (ψ : F → V)
    (U : Set F) (α : V₁ →ₗᵢ[ℝ] V) (β : V₂ →ₗᵢ[ℝ] V) (f : E₁ × E₂ → F) (Ω : Set (E₁ × E₂))
    (s t : ℝ) : Prop where
  p₁ : SpherePatch ψ₁ U₁
  p₂ : SpherePatch ψ₂ U₂
  patch : SpherePatch ψ U
  imm : IsoImm (induced (flat V) ψ) U f Ω
  codim : finrank ℝ F = finrank ℝ (E₁ × E₂) + 1
  orth : ∀ x y, inner ℝ (α x) (β y) = (0 : ℝ)
  m₁ : ∀ u ∈ Ω, u.1 ∈ U₁
  m₂ : ∀ u ∈ Ω, u.2 ∈ U₂
  eq : ∀ u ∈ Ω, ψ (f u) = s • α (ψ₁ u.1) + t • β (ψ₂ u.2)
  circle : s ^ 2 + t ^ 2 = 1
  s0 : s ≠ 0
  t0 : t ≠ 0

/-- The map `u ↦ a α ψ₁(u₁) + b β ψ₂(u₂)`. -/
def combo (ψ₁ : E₁ → V₁) (ψ₂ : E₂ → V₂) (α : V₁ →ₗᵢ[ℝ] V) (β : V₂ →ₗᵢ[ℝ] V) (a b : ℝ)
    (u : E₁ × E₂) : V := a • α (ψ₁ u.1) + b • β (ψ₂ u.2)

/-- The derivative of `combo`. -/
def comboD (ψ₁ : E₁ → V₁) (ψ₂ : E₂ → V₂) (α : V₁ →ₗᵢ[ℝ] V) (β : V₂ →ₗᵢ[ℝ] V) (a b : ℝ)
    (u : E₁ × E₂) : E₁ × E₂ →L[ℝ] V :=
  a • α.toContinuousLinearMap.comp ((fderiv ℝ ψ₁ u.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
    b • β.toContinuousLinearMap.comp ((fderiv ℝ ψ₂ u.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂))

theorem comboD_apply (ψ₁ : E₁ → V₁) (ψ₂ : E₂ → V₂) (α : V₁ →ₗᵢ[ℝ] V) (β : V₂ →ₗᵢ[ℝ] V) (a b : ℝ)
    (u X : E₁ × E₂) : comboD ψ₁ ψ₂ α β a b u X =
      a • α (fderiv ℝ ψ₁ u.1 X.1) + b • β (fderiv ℝ ψ₂ u.2 X.2) := rfl

/-- Inner products of combinations. -/
theorem inner_combo {α : V₁ →ₗᵢ[ℝ] V} {β : V₂ →ₗᵢ[ℝ] V}
    (h : ∀ x y, inner ℝ (α x) (β y) = (0 : ℝ)) (a b a' b' : ℝ) (x x' : V₁) (y y' : V₂) :
    inner ℝ (a • α x + b • β y) (a' • α x' + b' • β y') =
      a * a' * inner ℝ x x' + b * b' * inner ℝ y y' := by
  have h' : ∀ x y, inner ℝ (β y) (α x) = (0 : ℝ) := fun x y => by rw [real_inner_comm, h]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    LinearIsometry.inner_map_map, h, h']
  ring

namespace ProductPatch
variable {ψ₁ : E₁ → V₁} {U₁ : Set E₁} {ψ₂ : E₂ → V₂} {U₂ : Set E₂} {ψ : F → V} {U : Set F}
  {α : V₁ →ₗᵢ[ℝ] V} {β : V₂ →ₗᵢ[ℝ] V} {f : E₁ × E₂ → F} {Ω : Set (E₁ × E₂)} {s t : ℝ}
  (P : ProductPatch ψ₁ U₁ ψ₂ U₂ ψ U α β f Ω s t) {u : E₁ × E₂}
include P

theorem hasFDerivAt_combo (a b : ℝ) (hu : u ∈ Ω) :
    HasFDerivAt (combo ψ₁ ψ₂ α β a b) (comboD ψ₁ ψ₂ α β a b u) u := by
  have d1 := (smooth_diff P.p₁.openΩ P.p₁.smooth (P.m₁ u hu)).hasFDerivAt.comp u
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E₁) (F := E₂))
  have d2 := (smooth_diff P.p₂.openΩ P.p₂.smooth (P.m₂ u hu)).hasFDerivAt.comp u
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E₁) (F := E₂))
  exact ((α.toContinuousLinearMap.hasFDerivAt.comp u d1).const_smul a).add
    ((β.toContinuousLinearMap.hasFDerivAt.comp u d2).const_smul b)

theorem smooth_combo (a b : ℝ) : ContDiffOn ℝ ∞ (combo ψ₁ ψ₂ α β a b) Ω := by
  have h1 : ContDiffOn ℝ ∞ (fun u : E₁ × E₂ => ψ₁ u.1) Ω :=
    P.p₁.smooth.comp contDiff_fst.contDiffOn fun u hu => P.m₁ u hu
  have h2 : ContDiffOn ℝ ∞ (fun u : E₁ × E₂ => ψ₂ u.2) Ω :=
    P.p₂.smooth.comp contDiff_snd.contDiffOn fun u hu => P.m₂ u hu
  exact ((α.toContinuousLinearMap.contDiff.comp_contDiffOn h1).const_smul a).add
    ((β.toContinuousLinearMap.contDiff.comp_contDiffOn h2).const_smul b)

/-- `d(ψ ∘ f)`. -/
theorem fderiv_comp_eq (hu : u ∈ Ω) :
    (fderiv ℝ ψ (f u)).comp (fderiv ℝ f u) = comboD ψ₁ ψ₂ α β s t u := by
  have h1 : HasFDerivAt (fun v => ψ (f v)) ((fderiv ℝ ψ (f u)).comp (fderiv ℝ f u)) u :=
    (smooth_diff P.patch.openΩ P.patch.smooth (P.imm.maps hu)).hasFDerivAt.comp u
      (smooth_diff P.imm.openΩ P.imm.smooth hu).hasFDerivAt
  refine h1.unique ((P.hasFDerivAt_combo s t hu).congr_of_eventuallyEq ?_)
  filter_upwards [P.imm.openΩ.mem_nhds hu] with v hv using P.eq v hv

theorem fderiv_apply (hu : u ∈ Ω) (X : E₁ × E₂) : fderiv ℝ ψ (f u) (fderiv ℝ f u X) =
    s • α (fderiv ℝ ψ₁ u.1 X.1) + t • β (fderiv ℝ ψ₂ u.2 X.2) :=
  congrArg (fun L : E₁ × E₂ →L[ℝ] V => L X) (P.fderiv_comp_eq hu)

/-- The induced metric is the product metric of the spheres of radius `s` and `t`. -/
theorem metric_eq (hu : u ∈ Ω) (X Y : E₁ × E₂) : induced (induced (flat V) ψ) f u X Y =
    s ^ 2 * induced (flat V₁) ψ₁ u.1 X.1 Y.1 + t ^ 2 * induced (flat V₂) ψ₂ u.2 X.2 Y.2 := by
  rw [induced_apply, induced_apply, flat_apply, P.fderiv_apply hu, P.fderiv_apply hu,
    inner_combo P.orth, induced_apply, induced_apply, flat_apply, flat_apply]
  ring

/-- The shape operator is `-t/s` on the first factor and `s/t` on the second one. The normal is
`t α ψ₁ - s β ψ₂`. -/
theorem constShape : ConstShape ψ U f Ω (combo ψ₁ ψ₂ α β t (-s))
    (splitOp E₁ E₂ (-(t / s)) (s / t)) where
  patch := P.patch
  imm := P.imm
  codim := P.codim
  smooth := P.smooth_combo t (-s)
  perp u hu := by
    rw [combo, P.eq u hu, inner_combo P.orth, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, P.p₁.norm_one _ (P.m₁ u hu), P.p₂.norm_one _ (P.m₂ u hu)]
    ring
  normal u hu X := by
    have h1 := P.p₁.normal.normal _ (P.m₁ u hu) X.1
    have h2 := P.p₂.normal.normal _ (P.m₂ u hu) X.2
    rw [flat_apply] at h1 h2
    rw [combo, P.fderiv_apply hu, inner_combo P.orth, h1, h2]
    ring
  unit u hu := by
    rw [combo, inner_combo P.orth, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, P.p₁.norm_one _ (P.m₁ u hu), P.p₂.norm_one _ (P.m₂ u hu)]
    linear_combination P.circle
  wein u hu := by
    have hs := P.s0
    have ht := P.t0
    have h1 := P.hasFDerivAt_combo t (-s) hu
    have h2 : comboD ψ₁ ψ₂ α β t (-s) u = -((fderiv ℝ ψ (f u)).comp
        ((fderiv ℝ f u).comp (splitOp E₁ E₂ (-(t / s)) (s / t)))) := by
      refine ContinuousLinearMap.ext fun X => ?_
      rw [comboD_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        P.fderiv_apply hu, splitOp_apply]
      simp only [map_smul, smul_smul, neg_add]
      rw [← neg_smul, ← neg_smul]
      congr 2 <;> field_simp
    rw [← h2]; exact h1

end ProductPatch
end Product
end Biharmonic
