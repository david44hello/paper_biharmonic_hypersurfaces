-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.SphereWitness
public import Biharmonic.Clifford.Local

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Clifford: the products `S^k(1/√2) × S^d(1/√2)` in `S^(k+d+1)`

The standard examples of the introduction. `cliffordMap k d s t : S^k × S^d → S^(k+d+1)`,
`(x, y) ↦ (s x, t y)`, `s² + t² = 1`, `s, t ≠ 0`, is an injective immersion of the product manifold of
Mathlib. It is minimal exactly if `k t² = d s²` and biharmonic exactly if it is minimal or
`t² = s²`. For `s = t = 1/√2` and `k ≠ d` it is biharmonic and not minimal. -/

namespace Biharmonic

section Manifold

/-- The model space of `S^k × S^d`. -/
abbrev PairSpace (k d : ℕ) := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d)

/-- The product atlas of Mathlib, with the model space written as a product of normed spaces. -/
instance sphProdCharted (k d : ℕ) : ChartedSpace (PairSpace k d) (Sph k × Sph d) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin k)) (Sph k) (EuclideanSpace ℝ (Fin d)) (Sph d)

theorem pair_model (k d : ℕ) : 𝓘(ℝ, PairSpace k d) = (𝓡 k).prod (𝓡 d) :=
  modelWithCornersSelf_prod

instance sphProdManifold (k d : ℕ) : IsManifold 𝓘(ℝ, PairSpace k d) ∞ (Sph k × Sph d) := by
  rw [pair_model]
  exact IsManifold.prod (Sph k) (Sph d)

theorem finrank_pair (k d : ℕ) : finrank ℝ (PairSpace k d) = k + d := by
  simp [PairSpace, Module.finrank_prod]

end Manifold

section Join
variable (k d : ℕ)

/-- The first `k + 1` coordinates of `ℝ^(k+d+2)`, then the last `d + 1` ones. -/
def splitIdx : Fin (k + 1) ⊕ Fin (d + 1) ≃ Fin (k + d + 1 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- `x ↦ (x, 0)`. -/
def inLeft : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + d + 1 + 1)) where
  toFun x := WithLp.toLp 2 fun i =>
    Sum.elim (fun a => x a) (fun _ => (0 : ℝ)) ((splitIdx k d).symm i)
  map_add' x y := by
    ext i
    obtain ⟨j, rfl⟩ := (splitIdx k d).surjective i
    rcases j with a | b <;> simp
  map_smul' r x := by
    ext i
    obtain ⟨j, rfl⟩ := (splitIdx k d).surjective i
    rcases j with a | b <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 fun i => Sum.elim (fun a => x a) (fun _ => (0 : ℝ))
      ((splitIdx k d).symm i)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← (splitIdx k d).sum_comp,
      Fintype.sum_sum_type]
    simp

/-- `y ↦ (0, y)`. -/
def inRight : EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + d + 1 + 1)) where
  toFun y := WithLp.toLp 2 fun i =>
    Sum.elim (fun _ => (0 : ℝ)) (fun b => y b) ((splitIdx k d).symm i)
  map_add' x y := by
    ext i
    obtain ⟨j, rfl⟩ := (splitIdx k d).surjective i
    rcases j with a | b <;> simp
  map_smul' r x := by
    ext i
    obtain ⟨j, rfl⟩ := (splitIdx k d).surjective i
    rcases j with a | b <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 fun i => Sum.elim (fun _ => (0 : ℝ)) (fun b => x b)
      ((splitIdx k d).symm i)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← (splitIdx k d).sum_comp,
      Fintype.sum_sum_type]
    simp

variable {k d}

@[simp] theorem inLeft_inl (x : EuclideanSpace ℝ (Fin (k + 1))) (a : Fin (k + 1)) :
    inLeft k d x (splitIdx k d (Sum.inl a)) = x a := by
  change Sum.elim (fun a => x a) (fun _ => (0 : ℝ))
    ((splitIdx k d).symm (splitIdx k d (Sum.inl a))) = x a
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem inLeft_inr (x : EuclideanSpace ℝ (Fin (k + 1))) (b : Fin (d + 1)) :
    inLeft k d x (splitIdx k d (Sum.inr b)) = 0 := by
  change Sum.elim (fun a => x a) (fun _ => (0 : ℝ))
    ((splitIdx k d).symm (splitIdx k d (Sum.inr b))) = 0
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem inRight_inl (y : EuclideanSpace ℝ (Fin (d + 1))) (a : Fin (k + 1)) :
    inRight k d y (splitIdx k d (Sum.inl a)) = 0 := by
  change Sum.elim (fun _ => (0 : ℝ)) (fun b => y b)
    ((splitIdx k d).symm (splitIdx k d (Sum.inl a))) = 0
  rw [Equiv.symm_apply_apply]; rfl

@[simp] theorem inRight_inr (y : EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (d + 1)) :
    inRight k d y (splitIdx k d (Sum.inr b)) = y b := by
  change Sum.elim (fun _ => (0 : ℝ)) (fun b => y b)
    ((splitIdx k d).symm (splitIdx k d (Sum.inr b))) = y b
  rw [Equiv.symm_apply_apply]; rfl

theorem inner_inLeft_inRight (x : EuclideanSpace ℝ (Fin (k + 1)))
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    inner ℝ (inLeft k d x) (inRight k d y) = (0 : ℝ) := by
  rw [PiLp.inner_apply, ← (splitIdx k d).sum_comp, Fintype.sum_sum_type]
  simp

/-- `(x, y) ↦ (s x, t y)`. -/
def join (k d : ℕ) (s t : ℝ)
    (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (k + d + 1 + 1)) := s • inLeft k d p.1 + t • inRight k d p.2

variable {s t : ℝ}

@[simp] theorem join_inl (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (d + 1)))
    (a : Fin (k + 1)) : join k d s t p (splitIdx k d (Sum.inl a)) = s * p.1 a := by
  simp [join]

@[simp] theorem join_inr (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (d + 1)))
    (b : Fin (d + 1)) : join k d s t p (splitIdx k d (Sum.inr b)) = t * p.2 b := by
  simp [join]

theorem join_smooth : ContDiff ℝ ∞ (join k d s t) :=
  (((inLeft k d).toContinuousLinearMap.contDiff.comp contDiff_fst).const_smul s).add
    (((inRight k d).toContinuousLinearMap.contDiff.comp contDiff_snd).const_smul t)

theorem norm_join (h : s ^ 2 + t ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (k + 1))}
    {y : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖join k d s t (x, y)‖ = 1 := by
  have h1 : ‖join k d s t (x, y)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, join, inner_combo inner_inLeft_inRight,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy]
    linear_combination h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- `(x, y) ↦ s⁻¹ x`. -/
def outLeft (k d : ℕ) (s : ℝ) (v : EuclideanSpace ℝ (Fin (k + d + 1 + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun a => s⁻¹ * v (splitIdx k d (Sum.inl a))

/-- `(x, y) ↦ t⁻¹ y`. -/
def outRight (k d : ℕ) (t : ℝ) (v : EuclideanSpace ℝ (Fin (k + d + 1 + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun b => t⁻¹ * v (splitIdx k d (Sum.inr b))

theorem outLeft_smooth : ContDiff ℝ ∞ (outLeft k d s) := by
  rw [contDiff_euclidean]
  intro a
  exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id (splitIdx k d (Sum.inl a)))

theorem outRight_smooth : ContDiff ℝ ∞ (outRight k d t) := by
  rw [contDiff_euclidean]
  intro b
  exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id (splitIdx k d (Sum.inr b)))

theorem outLeft_join (hs : s ≠ 0)
    (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (d + 1))) :
    outLeft k d s (join k d s t p) = p.1 := by
  ext a
  change s⁻¹ * join k d s t p (splitIdx k d (Sum.inl a)) = p.1 a
  rw [join_inl, inv_mul_cancel_left₀ hs]

theorem outRight_join (ht : t ≠ 0)
    (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (d + 1))) :
    outRight k d t (join k d s t p) = p.2 := by
  ext b
  change t⁻¹ * join k d s t p (splitIdx k d (Sum.inr b)) = p.2 b
  rw [join_inr, inv_mul_cancel_left₀ ht]

end Join

section Clifford
variable {k d : ℕ} {s t : ℝ}

/-- The product `S^k(s) × S^d(t)` in `S^(k+d+1)`, as the map `(x, y) ↦ (s x, t y)`. -/
def cliffordMap (k d : ℕ) (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) : Sph k × Sph d → Sph (k + d + 1) :=
  Set.codRestrict (fun p : Sph k × Sph d => join k d s t (p.1.1, p.2.1)) _ fun p => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_join h (norm_eq_of_mem_sphere p.1) (norm_eq_of_mem_sphere p.2)

variable (h : s ^ 2 + t ^ 2 = 1)

theorem coe_cliffordMap (p : Sph k × Sph d) : (cliffordMap k d s t h p :
    EuclideanSpace ℝ (Fin (k + d + 1 + 1))) = join k d s t (p.1.1, p.2.1) := rfl

/-- The coordinates of the map. -/
theorem cliffordMap_coord (p : Sph k × Sph d) :
    (∀ a, (cliffordMap k d s t h p).1 (splitIdx k d (Sum.inl a)) = s * p.1.1 a) ∧
      ∀ b, (cliffordMap k d s t h p).1 (splitIdx k d (Sum.inr b)) = t * p.2.1 b :=
  ⟨fun _ => join_inl _ _, fun _ => join_inr _ _⟩

theorem cliffordMap_smooth' :
    ContMDiff ((𝓡 k).prod (𝓡 d)) (𝓡 (k + d + 1)) ∞ (cliffordMap k d s t h) := by
  have h1 : ContMDiff ((𝓡 k).prod (𝓡 d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun p : Sph k × Sph d => p.1.1) := (sph_smooth k).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 k).prod (𝓡 d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun p : Sph k × Sph d => p.2.1) := (sph_smooth d).comp contMDiff_snd
  exact ContMDiff.codRestrict_sphere (join_smooth.contMDiff.comp (h1.prodMk_space h2)) _

theorem cliffordMap_smooth :
    ContMDiff 𝓘(ℝ, PairSpace k d) (𝓡 (k + d + 1)) ∞ (cliffordMap k d s t h) := by
  rw [pair_model]
  exact cliffordMap_smooth' h

/-- The product immersion is injective for nonzero scale factors. -/
theorem cliffordMap_injective (hs : s ≠ 0) (ht : t ≠ 0) :
    Function.Injective (cliffordMap k d s t h) := by
  intro p q hpq
  have h1 := congrArg (fun z : Sph (k + d + 1) => outLeft k d s z) hpq
  have h2 := congrArg (fun z : Sph (k + d + 1) => outRight k d t z) hpq
  simp only [coe_cliffordMap, outLeft_join hs, outRight_join ht] at h1 h2
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- The image consists of the points of the sphere whose first `k + 1` coordinates form a vector
of length `|s|` and whose last `d + 1` coordinates form a vector of length `|t|`. -/
theorem cliffordMap_range (hs : s ≠ 0) (ht : t ≠ 0) : range (cliffordMap k d s t h) =
    {z | ∑ a, z.1 (splitIdx k d (Sum.inl a)) ^ 2 = s ^ 2 ∧
      ∑ b, z.1 (splitIdx k d (Sum.inr b)) ^ 2 = t ^ 2} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have hx : ∑ a, p.1.1 a ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
    have hy : ∑ b, p.2.1 b ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
    refine ⟨?_, ?_⟩
    · simp only [(cliffordMap_coord h p).1, mul_pow, ← Finset.mul_sum, hx, mul_one]
    · simp only [(cliffordMap_coord h p).2, mul_pow, ← Finset.mul_sum, hy, mul_one]
  · rintro ⟨h1, h2⟩
    have nx : ‖outLeft k d s z.1‖ = 1 := by
      have h3 : ‖outLeft k d s z.1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change ∑ a, (s⁻¹ * z.1 (splitIdx k d (Sum.inl a))) ^ 2 = 1
        simp only [mul_pow, ← Finset.mul_sum, h1]
        rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    have ny : ‖outRight k d t z.1‖ = 1 := by
      have h3 : ‖outRight k d t z.1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change ∑ b, (t⁻¹ * z.1 (splitIdx k d (Sum.inr b))) ^ 2 = 1
        simp only [mul_pow, ← Finset.mul_sum, h2]
        rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    refine ⟨(⟨outLeft k d s z.1, by rw [mem_sphere_zero_iff_norm]; exact nx⟩,
      ⟨outRight k d t z.1, by rw [mem_sphere_zero_iff_norm]; exact ny⟩), Subtype.ext ?_⟩
    ext i
    obtain ⟨j, rfl⟩ := (splitIdx k d).surjective i
    rcases j with a | b
    · rw [coe_cliffordMap, join_inl]
      exact mul_inv_cancel_left₀ hs _
    · rw [coe_cliffordMap, join_inr]
      exact mul_inv_cancel_left₀ ht _

theorem cliffordMap_immersion' (hs : s ≠ 0) (ht : t ≠ 0) (p : Sph k × Sph d) :
    Function.Injective (mfderiv ((𝓡 k).prod (𝓡 d)) (𝓡 (k + d + 1)) (cliffordMap k d s t h) p) := by
  have dφ : MDifferentiableAt ((𝓡 k).prod (𝓡 d)) (𝓡 (k + d + 1)) (cliffordMap k d s t h) p :=
    (cliffordMap_smooth' h p).mdifferentiableAt (by simp)
  have dL : MDifferentiableAt (𝓡 (k + d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (outLeft k d s ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))))
      (cliffordMap k d s t h p) :=
    ((outLeft_smooth.contMDiff.comp (sph_smooth (k + d + 1))) _).mdifferentiableAt (by simp)
  have dR : MDifferentiableAt (𝓡 (k + d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (outRight k d t ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))))
      (cliffordMap k d s t h p) :=
    ((outRight_smooth.contMDiff.comp (sph_smooth (k + d + 1))) _).mdifferentiableAt (by simp)
  have c1 : MDifferentiableAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) p.1 :=
    (sph_smooth k p.1).mdifferentiableAt (by simp)
  have c2 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      ((↑) : Sph d → EuclideanSpace ℝ (Fin (d + 1))) p.2 :=
    (sph_smooth d p.2).mdifferentiableAt (by simp)
  have eL : (outLeft k d s ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1)))) ∘
      cliffordMap k d s t h = ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) ∘ Prod.fst := by
    funext q; exact outLeft_join hs _
  have eR : (outRight k d t ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1)))) ∘
      cliffordMap k d s t h = ((↑) : Sph d → EuclideanSpace ℝ (Fin (d + 1))) ∘ Prod.snd := by
    funext q; exact outRight_join ht _
  have mL := mfderiv_comp p dL dφ
  have mR := mfderiv_comp p dR dφ
  rw [eL, mfderiv_comp p c1 mdifferentiableAt_fst, mfderiv_fst] at mL
  rw [eR, mfderiv_comp p c2 mdifferentiableAt_snd, mfderiv_snd] at mR
  have i1 : Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) p.1) := by
    convert! injective_mvfderiv_subtypeVal_sphere p.1
  have i2 : Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      ((↑) : Sph d → EuclideanSpace ℝ (Fin (d + 1))) p.2) := by
    convert! injective_mvfderiv_subtypeVal_sphere p.2
  intro X Y hXY
  have a1 := congrArg (fun L => L X) mL
  have a2 := congrArg (fun L => L Y) mL
  have b1 := congrArg (fun L => L X) mR
  have b2 := congrArg (fun L => L Y) mR
  refine Prod.ext (i1 ?_) (i2 ?_)
  · refine a1.trans (Eq.trans ?_ a2.symm)
    exact congrArg (fun Z => mfderiv (𝓡 (k + d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (outLeft k d s ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))))
      (cliffordMap k d s t h p) Z) hXY
  · refine b1.trans (Eq.trans ?_ b2.symm)
    exact congrArg (fun Z => mfderiv (𝓡 (k + d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (outRight k d t ∘ ((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))))
      (cliffordMap k d s t h p) Z) hXY

theorem cliffordMap_immersion (hs : s ≠ 0) (ht : t ≠ 0) (p : Sph k × Sph d) :
    Function.Injective (mfderiv 𝓘(ℝ, PairSpace k d) (𝓡 (k + d + 1)) (cliffordMap k d s t h) p) := by
  rw [pair_model]
  exact cliffordMap_immersion' h hs ht p

/-- The product is an immersed hypersurface of the round sphere. -/
theorem cliffordMap_hypersurface (hs : s ≠ 0) (ht : t ≠ 0) :
    ImmersedHypersurface (E := PairSpace k d) (roundMetric (k + d + 1)) (cliffordMap k d s t h) :=
  ImmersedHypersurface.of_immersion (round_riemannian _)
    (by rw [finrank_pair, finrank_euclideanSpace_fin]) (cliffordMap_smooth h)
    (cliffordMap_immersion h hs ht)

/-- In all product charts the map has the form of `Clifford/Local.lean`. -/
theorem cliffordMap_patch (hs : s ≠ 0) (ht : t ≠ 0)
    {e₁ : OpenPartialHomeomorph (Sph k) (EuclideanSpace ℝ (Fin k))}
    (h₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin k)) (Sph k))
    {e₂ : OpenPartialHomeomorph (Sph d) (EuclideanSpace ℝ (Fin d))}
    (h₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin d)) (Sph d))
    {e' : OpenPartialHomeomorph (Sph (k + d + 1)) (EuclideanSpace ℝ (Fin (k + d + 1)))}
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (Sph (k + d + 1))) :
    ProductPatch (((↑) : Sph k → EuclideanSpace ℝ (Fin (k + 1))) ∘ e₁.symm) e₁.target
      (((↑) : Sph d → EuclideanSpace ℝ (Fin (d + 1))) ∘ e₂.symm) e₂.target
      (((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))) ∘ e'.symm) e'.target
      (inLeft k d) (inRight k d) (loc (cliffordMap k d s t h) (e₁.prod e₂) e')
      (dom (cliffordMap k d s t h) (e₁.prod e₂) e') s t where
  p₁ := sph_patch h₁
  p₂ := sph_patch h₂
  patch := sph_patch he'
  imm := (cliffordMap_hypersurface h hs ht).isoImm (mem_image2_of_mem h₁ h₂) he'
  codim := by rw [finrank_pair, finrank_euclideanSpace_fin]
  orth := inner_inLeft_inRight
  m₁ u hu := hu.1.1
  m₂ u hu := hu.1.2
  eq u hu := by
    have h1 : e'.symm (loc (cliffordMap k d s t h) (e₁.prod e₂) e' u) =
        cliffordMap k d s t h ((e₁.prod e₂).symm u) := e'.left_inv hu.2
    rw [Function.comp_apply, h1]
    rfl
  circle := h
  s0 := hs
  t0 := ht

/-- For a suitable unit normal in each chart the shape operator is `-t/s` on the first and `s/t` on the second factor. -/
theorem cliffordMap_shape (hs : s ≠ 0) (ht : t ≠ 0)
    {e : OpenPartialHomeomorph (Sph k × Sph d) (PairSpace k d)}
    (he : e ∈ atlas (PairSpace k d) (Sph k × Sph d))
    {e' : OpenPartialHomeomorph (Sph (k + d + 1)) (EuclideanSpace ℝ (Fin (k + d + 1)))}
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (Sph (k + d + 1))) :
    ∃ ν, ConstShape (((↑) : Sph (k + d + 1) → EuclideanSpace ℝ (Fin (k + d + 1 + 1))) ∘ e'.symm)
      e'.target (loc (cliffordMap k d s t h) e e') (dom (cliffordMap k d s t h) e e') ν
      (splitOp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) (-(t / s)) (s / t)) := by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := he
  exact ⟨_, (cliffordMap_patch h hs ht h₁ h₂ he').constShape⟩

/-- Each point lies in a pair of charts, so the statements in charts are not empty. -/
theorem cliffordMap_dom (p : Sph k × Sph d) : chartAt (PairSpace k d) p p ∈
    dom (cliffordMap k d s t h) (chartAt (PairSpace k d) p)
      (chartAt (EuclideanSpace ℝ (Fin (k + d + 1))) (cliffordMap k d s t h p)) := by
  have h1 := mem_chart_source (PairSpace k d) p
  refine ⟨(chartAt (PairSpace k d) p).map_source h1, ?_⟩
  change cliffordMap k d s t h ((chartAt (PairSpace k d) p).symm (chartAt (PairSpace k d) p p)) ∈
      (chartAt (EuclideanSpace ℝ (Fin (k + d + 1))) (cliffordMap k d s t h p)).source
  rw [(chartAt (PairSpace k d) p).left_inv h1]
  exact mem_chart_source _ _

theorem sphProd_nonempty (k d : ℕ) : Nonempty (Sph k × Sph d) := by
  obtain ⟨x⟩ := sph_nonempty k
  obtain ⟨y⟩ := sph_nonempty d
  exact ⟨(x, y)⟩

/-- `tr A = 0` in terms of the radii. -/
theorem trace_zero_iff (hs : s ≠ 0) (ht : t ≠ 0) :
    tr (splitOp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) (-(t / s)) (s / t)) = 0 ↔
      k * t ^ 2 = d * s ^ 2 := by
  rw [tr_splitOp, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have e : -(t / s) * (k : ℝ) + s / t * d = (d * s ^ 2 - k * t ^ 2) / (s * t) := by
    field_simp; ring
  rw [e, div_eq_zero_iff, or_iff_left (mul_ne_zero hs ht), sub_eq_zero, eq_comm]

/-- `tr A² = n` in terms of the radii. -/
theorem trace_sq_iff (hs : s ≠ 0) (ht : t ≠ 0) :
    tr ((splitOp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) (-(t / s)) (s / t)).comp
      (splitOp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin d)) (-(t / s)) (s / t))) =
        finrank ℝ (PairSpace k d) ↔ t ^ 2 = s ^ 2 ∨ k * t ^ 2 = d * s ^ 2 := by
  rw [splitOp_comp, tr_splitOp, finrank_pair, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, ← sub_eq_zero]
  have e : (-(t / s)) ^ 2 * (k : ℝ) + (s / t) ^ 2 * d - ((k + d : ℕ) : ℝ) =
      (t ^ 2 - s ^ 2) * (k * t ^ 2 - d * s ^ 2) / (s ^ 2 * t ^ 2) := by
    push_cast; field_simp; ring
  rw [e, div_eq_zero_iff, or_iff_left (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 ht)),
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In positive dimension and for positive radii the product `S^k(s) × S^d(t)` is minimal exactly if `k t² = d s²`. -/
theorem cliffordMap_minimal_iff (hn : k + d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    IsMinimal (E := PairSpace k d) (roundMetric (k + d + 1)) (cliffordMap k d s t h) ↔
      k * t ^ 2 = d * s ^ 2 := by
  have hn' : finrank ℝ (PairSpace k d) ≠ 0 := by rwa [finrank_pair]
  rw [← trace_zero_iff hs ht]
  constructor
  · intro hm
    obtain ⟨p⟩ := sphProd_nonempty k d
    obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht (chart_mem_atlas (PairSpace k d) p)
      (chart_mem_atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (cliffordMap k d s t h p))
    exact (S.minimal_iff hn' (cliffordMap_dom h p)).1
      (hm _ (chart_mem_atlas _ p) _ (chart_mem_atlas _ _) _ (cliffordMap_dom h p))
  · intro h0 e he e' he' u hu
    obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht he he'
    exact (S.minimal_iff hn' hu).2 h0

/-- The product `S^k(s) × S^d(t)` is biharmonic exactly if both radii are equal or it is
minimal. -/
theorem cliffordMap_biharmonic_iff (hn : k + d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    IsBiharmonic (E := PairSpace k d) (roundMetric (k + d + 1)) (cliffordMap k d s t h) ↔
      t ^ 2 = s ^ 2 ∨ k * t ^ 2 = d * s ^ 2 := by
  have hn' : finrank ℝ (PairSpace k d) ≠ 0 := by rwa [finrank_pair]
  have key : ∀ e ∈ atlas (PairSpace k d) (Sph k × Sph d),
      ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (Sph (k + d + 1)),
      ∀ u ∈ dom (cliffordMap k d s t h) e e',
        (bitension ((roundMetric (k + d + 1)).coord e') (loc (cliffordMap k d s t h) e e') u = 0 ↔
          t ^ 2 = s ^ 2 ∨ k * t ^ 2 = d * s ^ 2) := by
    intro e he e' he' u hu
    obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht he he'
    refine (S.bitension_iff hn' hu).trans ?_
    rw [trace_zero_iff hs ht, trace_sq_iff hs ht]
    tauto
  constructor
  · intro hb
    obtain ⟨p⟩ := sphProd_nonempty k d
    exact (key _ (chart_mem_atlas _ p) _ (chart_mem_atlas _ _) _ (cliffordMap_dom h p)).1
      (hb _ (chart_mem_atlas _ p) _ (chart_mem_atlas _ _) _ (cliffordMap_dom h p))
  · intro h0 e he e' he' u hu
    exact (key e he e' he' u hu).2 h0

/-- `⟨H⃗, H⃗⟩` is constant on the product in positive dimension. -/
theorem cliffordMap_sqMean (_hn : k + d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (p : Sph k × Sph d) :
    sqMeanM (E := PairSpace k d) (roundMetric (k + d + 1)) (cliffordMap k d s t h) p =
      ((s / t * d - t / s * k) / (k + d)) ^ 2 := by
  obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht (chart_mem_atlas (PairSpace k d) p)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (cliffordMap k d s t h p))
  refine (S.sqMean_eq (cliffordMap_dom h p)).trans ?_
  rw [tr_splitOp, finrank_pair, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  push_cast
  ring

/-- `H²` and `|A|²` in positive dimension for every local unit normal field. -/
theorem cliffordMap_normals (_hn : k + d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    ForNormals (E := PairSpace k d) (roundMetric (k + d + 1)) (cliffordMap k d s t h)
      fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = ((s / t * d - t / s * k) / (k + d)) ^ 2 ∧
        tr ((shape g f ξ u).comp (shape g f ξ u)) = (t / s) ^ 2 * k + (s / t) ^ 2 * d := by
  intro e he e' he' ε ξ O N hO u hu
  obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht he he'
  refine ⟨(S.meanCurv_sq_normal N hO hu).trans ?_, (S.trace_sq_normal N hO hu).trans ?_⟩
  · rw [tr_splitOp, finrank_pair, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    push_cast
    ring
  · rw [splitOp_comp, tr_splitOp, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, neg_sq]

/-- Through each point there is a unit normal field, so the statement above is not empty. -/
theorem cliffordMap_normal_exists (hs : s ≠ 0) (ht : t ≠ 0) (p : Sph k × Sph d) :
    ∃ e ∈ atlas (PairSpace k d) (Sph k × Sph d),
      ∃ e' ∈ atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (Sph (k + d + 1)), p ∈ e.source ∧
        e p ∈ dom (cliffordMap k d s t h) e e' ∧
        ∃ ξ : PairSpace k d → EuclideanSpace ℝ (Fin (k + d + 1)),
          UnitNormal 1 ((roundMetric (k + d + 1)).coord e') (loc (cliffordMap k d s t h) e e')
            (dom (cliffordMap k d s t h) e e') ξ ∧
          ∀ u ∈ dom (cliffordMap k d s t h) e e', ∀ X,
            shape ((roundMetric (k + d + 1)).coord e') (loc (cliffordMap k d s t h) e e') ξ u X =
              (-(t / s) • X.1, (s / t) • X.2) := by
  obtain ⟨ν, S⟩ := cliffordMap_shape h hs ht (chart_mem_atlas (PairSpace k d) p)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin (k + d + 1))) (cliffordMap k d s t h p))
  exact ⟨_, chart_mem_atlas _ p, _, chart_mem_atlas _ _, mem_chart_source _ p, cliffordMap_dom h p,
    _, S.unitNormal, fun u hu X => congrArg (fun L => L X) (S.shape_eq hu)⟩

end Clifford

section Proper
variable {k d : ℕ}

/-- The product `S^k(1/√2) × S^d(1/√2)` in `S^(k+d+1)`, `(x, y) ↦ (x/√2, y/√2)`. -/
def properClifford (k d : ℕ) : Sph k × Sph d → Sph (k + d + 1) :=
  cliffordMap k d (1 / √2) (1 / √2) half_circle

theorem properClifford_coord (p : Sph k × Sph d) :
    (∀ a, (properClifford k d p).1 (splitIdx k d (Sum.inl a)) = 1 / √2 * p.1.1 a) ∧
      ∀ b, (properClifford k d p).1 (splitIdx k d (Sum.inr b)) = 1 / √2 * p.2.1 b :=
  cliffordMap_coord half_circle p

theorem properClifford_hypersurface (k d : ℕ) :
    ImmersedHypersurface (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) :=
  cliffordMap_hypersurface half_circle half_ne half_ne

/-- The bitension field of `S^k(1/√2) × S^d(1/√2)` vanishes. -/
theorem properClifford_biharmonic (hn : k + d ≠ 0) :
    IsBiharmonic (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) :=
  (cliffordMap_biharmonic_iff half_circle hn half_ne half_ne).2 (Or.inl rfl)

/-- `S^k(1/√2) × S^d(1/√2)` is a critical point of the bienergy. -/
theorem properClifford_biharmonicMap (hn : k + d ≠ 0) :
    IsBiharmonicMap (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) :=
  (isBiharmonicMap_iff (round_riemannian _) (properClifford_hypersurface k d)).2
    (properClifford_biharmonic hn)

/-- For `k+d > 0`, the product `S^k(1/√2) × S^d(1/√2)` is minimal exactly if `k = d`. -/
theorem properClifford_minimal_iff (hn : k + d ≠ 0) :
    IsMinimal (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) ↔ k = d := by
  refine (cliffordMap_minimal_iff half_circle hn half_ne half_ne).trans ?_
  rw [mul_left_inj' (pow_ne_zero 2 half_ne), Nat.cast_inj]

theorem properClifford_sqMean (hn : k + d ≠ 0) (p : Sph k × Sph d) :
    sqMeanM (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) p =
      (((d : ℝ) - k) / (k + d)) ^ 2 := by
  rw [properClifford, cliffordMap_sqMean _ hn half_ne half_ne, div_self half_ne, one_mul, one_mul]

/-- The image is the set of all `(x, y)` in the unit sphere with `|x|² = |y|² = 1/2`. -/
theorem properClifford_range (k d : ℕ) : range (properClifford k d) =
    {z | ∑ a, z.1 (splitIdx k d (Sum.inl a)) ^ 2 = 1 / 2 ∧
      ∑ b, z.1 (splitIdx k d (Sum.inr b)) ^ 2 = 1 / 2} := by
  have h1 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, one_pow]
  rw [properClifford, cliffordMap_range _ half_ne half_ne, h1]

/-- `|H| = |d - k| / n` and `|A|² = n`, `n = k + d > 0`, for every local unit normal field. -/
theorem properClifford_normals (k d : ℕ) (hn : k + d ≠ 0) :
    ForNormals (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d)
      fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = (((d : ℝ) - k) / (k + d)) ^ 2 ∧
        tr ((shape g f ξ u).comp (shape g f ξ u)) = k + d := by
  intro e he e' he' ε ξ O N hO u hu
  have h1 := cliffordMap_normals half_circle hn half_ne half_ne e he e' he' ε ξ O N hO u hu
  simp only [div_self half_ne, one_mul, one_pow] at h1
  exact h1

theorem properClifford_constant (k d : ℕ) (hn : k + d ≠ 0) :
    ConstantMeanCurvature (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) :=
  ⟨_, fun e he e' he' ε ξ O N hO u hu =>
    (properClifford_normals k d hn e he e' he' ε ξ O N hO u hu).1⟩

theorem sphProd_connected (hk : k ≠ 0) (hd : d ≠ 0) : ConnectedSpace (Sph k × Sph d) :=
  haveI := sph_connected hk
  haveI := sph_connected hd
  inferInstance

/-- **The standard examples of the introduction.** For `k, d ≥ 1`, `k ≠ d`, the product
`S^k(1/√2) × S^d(1/√2)` is a connected injectively immersed hypersurface of the unit sphere `S^(k+d+1)`. It is
a critical point of the bienergy, its bitension field vanishes, and it is not minimal. -/
theorem clifford_example (hk : 1 ≤ k) (hd : 1 ≤ d) (hkd : k ≠ d) :
    ConnectedSpace (Sph k × Sph d) ∧
    ContMDiff 𝓘(ℝ, PairSpace k d) (𝓡 (k + d + 1)) ∞ (properClifford k d) ∧
    (∀ p, Function.Injective
      (mfderiv 𝓘(ℝ, PairSpace k d) (𝓡 (k + d + 1)) (properClifford k d) p)) ∧
    Function.Injective (properClifford k d) ∧
    ImmersedHypersurface (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) ∧
    IsBiharmonicMap (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) ∧
    IsBiharmonic (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) ∧
    ¬ IsMinimal (E := PairSpace k d) (roundMetric (k + d + 1)) (properClifford k d) := by
  have hn : k + d ≠ 0 := by omega
  exact ⟨sphProd_connected (by omega) (by omega), cliffordMap_smooth _,
    cliffordMap_immersion _ half_ne half_ne, cliffordMap_injective _ half_ne half_ne,
    properClifford_hypersurface k d, properClifford_biharmonicMap hn, properClifford_biharmonic hn,
    fun hm => hkd ((properClifford_minimal_iff hn).1 hm)⟩

end Proper
end Biharmonic
