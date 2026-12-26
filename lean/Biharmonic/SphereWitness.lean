-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Conclusion
public import Biharmonic.Geometry
public import Biharmonic.SphereWitness.Umbilic

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # the small hypersphere of radius `1/√2` satisfies Theorem 1.1

`smallSphere n s t : S^n → S^(n+1)`, `x ↦ (s x, t)`, `s² + t² = 1`, `s ≠ 0`, is an immersion of the
sphere of Mathlib into the round sphere. For `n ≥ 1` it is biharmonic exactly if `t = 0` or `t² = s²`. For
`n ≥ 1` and `s = t = 1/√2` this is the example `S^n(1/√2)` of the introduction: connected, biharmonic, not
minimal, with `H² = 1` and `|A|² = n`. -/

namespace Biharmonic

/-- The map `x ↦ (s x, t)` of Euclidean spaces. -/
def raise (n : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => s * x i) t)

/-- The projection `(x, a) ↦ s⁻¹ x`. -/
def lower (n : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => s⁻¹ * y i.castSucc

/-- The last basis vector, the pole. -/
def pole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single (Fin.last (n + 1)) 1

variable {n : ℕ} {s t : ℝ}

@[simp] theorem raise_castSucc (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    raise n s t x i.castSucc = s * x i := by simp [raise]

@[simp] theorem raise_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    raise n s t x (Fin.last (n + 1)) = t := by simp [raise]

theorem raise_smooth : ContDiff ℝ ∞ (raise n s t) := by
  rw [contDiff_euclidean]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using contDiff_const
  · simp only [raise_castSucc]
    exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id j)

theorem lower_smooth : ContDiff ℝ ∞ (lower n s) := by
  rw [contDiff_euclidean]
  intro i
  exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id i.castSucc)

theorem lower_raise (hs : s ≠ 0) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lower n s (raise n s t x) = x := by
  ext i
  change s⁻¹ * raise n s t x i.castSucc = x i
  rw [raise_castSucc, inv_mul_cancel_left₀ hs]

theorem norm_raise (h : s ^ 2 + t ^ 2 = 1) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1) :
    ‖raise n s t x‖ = 1 := by
  have h1 : ‖raise n s t x‖ ^ 2 = 1 := by
    have h2 : ∑ i, x i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [raise_castSucc, raise_last, mul_pow]
    rw [← Finset.mul_sum, h2, mul_one, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

theorem norm_pole : ‖pole n‖ = 1 := by simp [pole]

theorem inner_raise_pole (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (raise n s t x) (pole n) = t := by
  rw [pole, EuclideanSpace.inner_single_right]; simp

/-- The hypersphere `x ↦ (s x, t)` of `S^(n+1)`, of radius `|s|` and centered at a pole. -/
def smallSphere (n : ℕ) (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) : Sph n → Sph (n + 1) :=
  Set.codRestrict (fun x : Sph n => raise n s t (x : EuclideanSpace ℝ (Fin (n + 1)))) _ fun x => by
    rw [mem_sphere_zero_iff_norm]; exact norm_raise h (norm_eq_of_mem_sphere x)

variable (h : s ^ 2 + t ^ 2 = 1)

@[simp] theorem coe_smallSphere (x : Sph n) : (smallSphere n s t h x :
    EuclideanSpace ℝ (Fin (n + 2))) = raise n s t (x : EuclideanSpace ℝ (Fin (n + 1))) := rfl

theorem smallSphere_smooth : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (smallSphere n s t h) :=
  ContMDiff.codRestrict_sphere (raise_smooth.contMDiff.comp (sph_smooth n)) _

/-- The hypersphere is embedded. -/
theorem smallSphere_injective (hs : s ≠ 0) : Function.Injective (smallSphere n s t h) := by
  intro x y hxy
  have h1 := congrArg (fun z : Sph (n + 1) => lower n s z) hxy
  simp only [coe_smallSphere, lower_raise hs] at h1
  exact Subtype.ext h1

theorem smallSphere_immersion (hs : s ≠ 0) (x : Sph n) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (smallSphere n s t h) x) := by
  have h1 : ((↑) : Sph n → EuclideanSpace ℝ (Fin (n + 1))) =
      (lower n s ∘ ((↑) : Sph (n + 1) → EuclideanSpace ℝ (Fin (n + 2)))) ∘
        smallSphere n s t h := by
    funext y; exact (lower_raise hs _).symm
  have d1 : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (smallSphere n s t h) x :=
    (smallSphere_smooth h x).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (lower n s ∘ ((↑) : Sph (n + 1) → EuclideanSpace ℝ (Fin (n + 2))))
      (smallSphere n s t h x) :=
    ((lower_smooth.contMDiff.comp (sph_smooth (n + 1))) _).mdifferentiableAt (by simp)
  have h2 : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : Sph n → EuclideanSpace ℝ (Fin (n + 1))) x) := by
    convert! injective_mvfderiv_subtypeVal_sphere x
  rw [h1, mfderiv_comp x d2 d1] at h2
  exact Function.Injective.of_comp h2

/-- The small hypersphere is an immersed hypersurface of the round sphere. -/
theorem smallSphere_hypersurface (hs : s ≠ 0) :
    ImmersedHypersurface (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1))
      (smallSphere n s t h) :=
  ImmersedHypersurface.of_immersion (round_riemannian _) (by simp) (smallSphere_smooth h)
    (smallSphere_immersion h hs)

/-- In all charts the hypersphere is a hyperplane section in the sense of `Umbilic.lean`. -/
theorem smallSphere_slice (hs : s ≠ 0)
    {e : OpenPartialHomeomorph (Sph n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n))
    {e' : OpenPartialHomeomorph (Sph (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))}
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1))) :
    Slice (((↑) : Sph (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) ∘ e'.symm) e'.target
      (loc (smallSphere n s t h) e e') (dom (smallSphere n s t h) e e') (pole n) s t where
  patch := sph_patch he'
  imm := (smallSphere_hypersurface h hs).isoImm he he'
  codim := by simp
  unit := norm_pole
  height u hu := by
    have h1 : e'.symm (loc (smallSphere n s t h) e e' u) = smallSphere n s t h (e.symm u) :=
      e'.left_inv hu.2
    rw [Function.comp_apply, h1, coe_smallSphere, inner_raise_pole]
  circle := h
  pos := hs

/-- Each point lies in a pair of charts, so the statements below are not empty. -/
theorem smallSphere_dom (x : Sph n) : chartAt (EuclideanSpace ℝ (Fin n)) x x ∈
    dom (smallSphere n s t h) (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (smallSphere n s t h x)) := by
  have h1 := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  refine ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).map_source h1, ?_⟩
  change smallSphere n s t h ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)) ∈
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (smallSphere n s t h x)).source
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv h1]
  exact mem_chart_source _ _

theorem sph_nonempty (n : ℕ) : Nonempty (Sph n) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

theorem sph_connected (hn : n ≠ 0) : ConnectedSpace (Sph n) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < n + 1)

/-- `⟨H⃗, H⃗⟩ = (t / s)²` on the hypersphere. -/
theorem smallSphere_sqMean (hn : n ≠ 0) (hs : s ≠ 0) (x : Sph n) :
    sqMeanM (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (smallSphere n s t h) x =
      (t / s) ^ 2 :=
  (smallSphere_slice h hs (chart_mem_atlas _ x) (chart_mem_atlas _ _)).sqMean_eq
    (by simpa using hn) (smallSphere_dom h x)

/-- The hypersphere `x ↦ (s x, t)` is biharmonic exactly if it is a great sphere (`t = 0`) or its
radius is `1/√2` (`t² = s²`). -/
theorem smallSphere_biharmonic_iff (hn : n ≠ 0) (hs : s ≠ 0) :
    IsBiharmonic (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (smallSphere n s t h) ↔
      t = 0 ∨ t ^ 2 = s ^ 2 := by
  constructor
  · intro hb
    obtain ⟨x⟩ := sph_nonempty n
    exact ((smallSphere_slice h hs (chart_mem_atlas _ x) (chart_mem_atlas _ _)).bitension_iff
      (by simpa using hn) (smallSphere_dom h x)).1
        (hb _ (chart_mem_atlas _ x) _ (chart_mem_atlas _ _) _ (smallSphere_dom h x))
  · intro ht e he e' he' u hu
    exact ((smallSphere_slice h hs he he').bitension_iff (by simpa using hn) hu).2 ht

/-- In positive dimension the hypersphere is minimal exactly if it is a great sphere. -/
theorem smallSphere_minimal_iff (hn : n ≠ 0) (hs : s ≠ 0) :
    IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (smallSphere n s t h) ↔
      t = 0 := by
  constructor
  · intro hm
    obtain ⟨x⟩ := sph_nonempty n
    have h1 := smallSphere_sqMean h hn hs x
    have h2 := hm _ (chart_mem_atlas _ x) _ (chart_mem_atlas _ _) _ (smallSphere_dom h x)
    rw [sqMeanM, sqMean, h2] at h1
    have h3 : (t / s) ^ 2 = 0 := by rw [← h1]; simp
    exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)).resolve_right hs
  · intro ht e he e' he' u hu
    have S := smallSphere_slice h hs he he'
    refine S.hyper.meanVec_zero hu ?_
    rw [S.sqMean_eq (by simpa using hn) hu, ht]; simp

/-- On nonempty domains unit normal fields of a Riemannian metric have `ε = 1`. -/
theorem eps_one (hs : s ≠ 0) {e : OpenPartialHomeomorph (Sph n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n))
    {e' : OpenPartialHomeomorph (Sph (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))}
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1))) {ε : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {O : Set (EuclideanSpace ℝ (Fin n))}
    (N : UnitNormal ε ((roundMetric (n + 1)).coord e') (loc (smallSphere n s t h) e e') O ξ)
    (hO : O ⊆ dom (smallSphere n s t h) e e') {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ O) :
    ε = 1 := by
  have h2 := N.unit u hu
  have h4 := N.epsq
  have h3 : ξ u ≠ 0 := by
    intro h0
    rw [h0] at h2
    have : ε = 0 := by simpa using h2.symm
    rw [this] at h4; simp at h4
  have h5 := round_riemannian (n + 1) e' he' _
    (((smallSphere_hypersurface h hs).isoImm he he').maps (hO hu)) _ h3
  rw [h2] at h5
  nlinarith

/-- `H² = (t / s)²` for every local unit normal field. -/
theorem smallSphere_meanCurv (hn : n ≠ 0) (hs : s ≠ 0) :
    ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (smallSphere n s t h)
      fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = (t / s) ^ 2 := by
  intro e he e' he' ε ξ O N hO u hu
  have S := smallSphere_slice h hs he he'
  have h1 := S.hyper.sqMean_eq N hO hu
  rw [S.sqMean_eq (by simpa using hn) (hO hu), eps_one h hs he he' N hO hu, one_mul] at h1
  have h2 := eps_one h hs he he' N hO hu
  subst h2
  exact h1.symm

/-- The scalar curvature is `n (n - 1) / s²`. -/
theorem smallSphere_scalar (hs : s ≠ 0) :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n),
      ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)),
        ∀ u ∈ dom (smallSphere n s t h) e e',
          scalarCurv (induced ((roundMetric (n + 1)).coord e') (loc (smallSphere n s t h) e e')) u =
            n * (n - 1) / s ^ 2 := by
  intro e he e' he' u hu
  have := (smallSphere_slice h hs he he').scalar_eq hu
  rw [finrank_euclideanSpace_fin] at this
  exact this

section Proper

theorem half_circle : (1 / √2 : ℝ) ^ 2 + (1 / √2 : ℝ) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num

theorem half_ne : (1 / √2 : ℝ) ≠ 0 := by positivity

/-- The hypersphere `S^n(1/√2)` of `S^(n+1)`, `x ↦ (x/√2, 1/√2)`. -/
def properSphere (n : ℕ) : Sph n → Sph (n + 1) := smallSphere n (1 / √2) (1 / √2) half_circle

theorem properSphere_coe (x : Sph n) (i : Fin (n + 1)) :
    (properSphere n x : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc = 1 / √2 * x.1 i ∧
      (properSphere n x : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 1 / √2 :=
  ⟨raise_castSucc _ _, raise_last _⟩

theorem properSphere_smooth (n : ℕ) : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (properSphere n) :=
  smallSphere_smooth _

theorem properSphere_immersion (x : Sph n) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (properSphere n) x) :=
  smallSphere_immersion _ half_ne x

/-- The bitension field of `S^n(1/√2)` vanishes. -/
theorem properSphere_biharmonic (hn : n ≠ 0) :
    IsBiharmonic (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) :=
  (smallSphere_biharmonic_iff _ hn half_ne).2 (Or.inr rfl)

theorem properSphere_not_minimal (hn : n ≠ 0) :
    ¬ IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) := fun hm =>
  half_ne ((smallSphere_minimal_iff _ hn half_ne).1 hm)

theorem properSphere_sqMean (hn : n ≠ 0) (x : Sph n) :
    sqMeanM (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) x = 1 := by
  rw [properSphere, smallSphere_sqMean _ hn half_ne, div_self half_ne, one_pow]

theorem properSphere_meanCurv (hn : n ≠ 0) :
    ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
      fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = 1 := by
  intro e he e' he' ε ξ O N hO u hu
  have h1 := smallSphere_meanCurv half_circle hn half_ne e he e' he' ε ξ O N hO u hu
  simp only [div_self half_ne, one_pow] at h1
  exact h1

/-- `|A|² = n` for every local unit normal field, without the main theorem of the paper. -/
theorem properSphere_trace_sq (hn : 2 ≤ n) :
    ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
      fun _ g f ξ u => tr ((shape g f ξ u).comp (shape g f ξ u)) = n := by
  intro e he e' he' ε ξ O N hO u hu
  have hn0 : n ≠ 0 := by omega
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have S := smallSphere_slice half_circle half_ne he he'
  have H := smallSphere_hypersurface (n := n) half_circle half_ne
  have heq := (H.biharmonic_iff (by rw [hd]; exact hn0) (round_curvature _)).1
    (properSphere_biharmonic hn0) e he e' he'
  rw [hd, mul_one] at heq
  have hc : ∀ v ∈ O, sqMean ((roundMetric (n + 1)).coord e')
      (loc (smallSphere n (1 / √2) (1 / √2) half_circle) e e') v = 1 := by
    intro v hv
    have := S.sqMean_eq (by rw [hd]; exact hn0) (hO hv)
    rw [div_self half_ne, one_pow] at this
    exact this
  have hgr : ∀ v ∈ O, grad (induced ((roundMetric (n + 1)).coord e')
      (loc (smallSphere n (1 / √2) (1 / √2) half_circle) e e'))
      (meanCurv ε ((roundMetric (n + 1)).coord e')
        (loc (smallSphere n (1 / √2) (1 / √2) half_circle) e e') ξ) v = 0 := by
    intro v hv
    set k := meanCurv ε ((roundMetric (n + 1)).coord e')
      (loc (smallSphere n (1 / √2) (1 / √2) half_circle) e e') ξ with hk
    have hsq : ∀ w ∈ O, k w ^ 2 = 1 := fun w hw =>
      properSphere_meanCurv hn0 e he e' he' ε ξ O N hO w hw
    have dk := (smooth_diff N.isOpen (S.hyper.smooth_meanCurv N hO) hv).hasFDerivAt
    have e0 : (fun w => k w ^ 2) =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
      filter_upwards [N.isOpen.mem_nhds hv] with w hw using hsq w hw
    have h1 := (dk.pow 2).unique ((hasFDerivAt_const (1 : ℝ) v).congr_of_eventuallyEq e0)
    have h2 : k v ≠ 0 := by
      intro h0; have := hsq v hv; rw [h0] at this; norm_num at this
    have h4 : (2 : ℝ) * k v ≠ 0 := mul_ne_zero two_ne_zero h2
    have h3 : fderiv ℝ k v = 0 := by
      ext X
      have h5 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L X) h1
      simp only [Nat.add_one_sub_one, pow_one, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, zero_apply] at h5
      exact (mul_eq_zero.1 h5).resolve_left h4
    rw [grad, h3, map_zero]
  have h1 := S.hyper.trace_sq N hO (by rw [hd]; exact hn) heq hgr hu
    (fun h0 => one_ne_zero ((hc u hu).symm.trans h0))
  rw [eps_one half_circle half_ne he he' N hO hu, one_mul] at h1
  exact h1

/-- Through each point there is a unit normal field with shape operator `-1`, so the statements
with `ForNormals` are not empty. -/
theorem properSphere_normal (x : Sph n) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n),
      ∃ e' ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)), x ∈ e.source ∧
        e x ∈ dom (properSphere n) e e' ∧
        ∃ ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
          UnitNormal 1 ((roundMetric (n + 1)).coord e') (loc (properSphere n) e e')
            (dom (properSphere n) e e') ξ ∧
          ∀ u ∈ dom (properSphere n) e e',
            shape ((roundMetric (n + 1)).coord e') (loc (properSphere n) e e') ξ u = -1 := by
  have S := smallSphere_slice half_circle half_ne (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin (n + 1))) (properSphere n x))
  refine ⟨_, chart_mem_atlas _ x, _, chart_mem_atlas _ (properSphere n x), mem_chart_source _ x,
    smallSphere_dom half_circle x, _, S.normal, fun u hu => (S.shape_eq hu).trans ?_⟩
  rw [div_self half_ne, neg_smul, one_smul]

/-- **Witness for Theorem 1.1.** For `n ≥ 2` the hypersphere `S^n(1/√2)` of the round sphere
satisfies all hypotheses of `theorem_1_1` on the hypersurface, and it is not minimal. Its mean
curvature is `±1`, `|A|² = n`, and its scalar curvature is `2 n (n - 1)`. -/
theorem properSphere_witness (hn : 2 ≤ n) :
    ConnectedSpace (Sph n) ∧ ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (properSphere n) ∧
    (∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (properSphere n) p)) ∧
    Function.Injective (properSphere n) ∧
    IsBiharmonic (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∧
    ¬ IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∧
    (∀ p, sqMeanM (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) p = 1) ∧
    (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
      fun ε g f ξ u => meanCurv ε g f ξ u ^ 2 = 1) ∧
    (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
      fun _ g f ξ u => tr ((shape g f ξ u).comp (shape g f ξ u)) = n) ∧
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) (Sph n),
      ∀ e' ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) (Sph (n + 1)),
        ∀ u ∈ dom (properSphere n) e e', scalarCurv
          (induced ((roundMetric (n + 1)).coord e') (loc (properSphere n) e e')) u =
            2 * n * (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨sph_connected hn0, properSphere_smooth n, properSphere_immersion,
    smallSphere_injective _ half_ne, properSphere_biharmonic hn0, properSphere_not_minimal hn0,
    properSphere_sqMean hn0, properSphere_meanCurv hn0, properSphere_trace_sq hn, ?_⟩
  intro e he e' he' u hu
  have h1 := smallSphere_scalar half_circle half_ne e he e' he' u hu
  rw [div_pow, Real.sq_sqrt zero_le_two] at h1
  refine Eq.trans h1 ?_
  ring

/-- The conclusion of Theorem 1.1 for `S^n(1/√2)`, in the same form, proved without
`NoMatrixPath`. The second alternative holds and the first does not. -/
theorem properSphere_conclusion (hn : 2 ≤ n) :
    ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∧
      ¬ IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∧
      (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
        fun _ g f ξ u => tr ((shape g f ξ u).comp (shape g f ξ u)) = n) ∧
      ConstantScalarCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1))
        (properSphere n) := by
  have hn0 : n ≠ 0 := by omega
  exact ⟨⟨1, properSphere_meanCurv hn0⟩, properSphere_not_minimal hn0, properSphere_trace_sq hn,
    _, smallSphere_scalar half_circle half_ne⟩

/-- The hypotheses of `theorem_1_1` can be satisfied by a hypersurface which is not minimal, in
every dimension `n ≥ 2`. -/
theorem theorem_1_1_hypotheses_satisfiable (hn : 2 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M) (_ : PreconnectedSpace M) (_ : Nonempty M) (φ : M → Sph (n + 1)),
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ φ ∧
      (∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) φ p)) ∧
      IsBiharmonic (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ ∧
      ¬ IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) φ :=
  have hn0 : n ≠ 0 := by omega
  ⟨Sph n, inferInstance, inferInstance, inferInstance,
    (sph_connected hn0).toPreconnectedSpace, sph_nonempty n, properSphere n, properSphere_smooth n,
    properSphere_immersion, properSphere_biharmonic hn0, properSphere_not_minimal hn0⟩

/-- `theorem_1_1` applies to the witness as it stands. -/
theorem theorem_1_1_applies (hn : 2 ≤ n) :
    ConstantMeanCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∧
      (IsMinimal (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) ∨
        (ForNormals (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n)
          fun _ g f ξ u => tr ((shape g f ξ u).comp (shape g f ξ u)) = n) ∧
        ConstantScalarCurvature (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1))
          (properSphere n)) :=
  haveI := (sph_connected (n := n) (by omega)).toPreconnectedSpace
  theorem_1_1 no_matrix_path hn (properSphere_smooth n) properSphere_immersion
    (properSphere_biharmonic (by omega))

/-- Variational version: `S^n(1/√2)` is a critical point of the bienergy, by the first variation
formula of Jiang. -/
theorem properSphere_variational (hn : n ≠ 0) :
    IsBiharmonicMap (E := EuclideanSpace ℝ (Fin n)) (roundMetric (n + 1)) (properSphere n) :=
  (isBiharmonicMap_iff (round_riemannian _) (smallSphere_hypersurface _ half_ne)).2
    (properSphere_biharmonic hn)

/-- The concrete surface `S²(1/√2) ⊂ S³`. -/
theorem sphere_two_witness :
    IsBiharmonic (E := EuclideanSpace ℝ (Fin 2)) (roundMetric 3) (properSphere 2) ∧
      ¬ IsMinimal (E := EuclideanSpace ℝ (Fin 2)) (roundMetric 3) (properSphere 2) ∧
      ∀ p, sqMeanM (E := EuclideanSpace ℝ (Fin 2)) (roundMetric 3) (properSphere 2) p = 1 :=
  ⟨properSphere_biharmonic two_ne_zero, properSphere_not_minimal two_ne_zero,
    properSphere_sqMean two_ne_zero⟩

end Proper
end Biharmonic
