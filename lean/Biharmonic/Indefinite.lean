-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Conclusion
public import Biharmonic.Geometry.Manifold

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Indefinite: a Lorentzian surface with nondiagonalizable shape operator

`nullGraph (u, v) = (u, v, u²)` is a surface in `ℝ³` with the flat metric `2 du dv + dw²`. Its
induced metric `4 u² du² + 2 du dv` is Lorentzian at each point, and its shape operator is
`(X₁, X₂) ↦ (0, 2 X₁)`, which is nilpotent and not zero. So `H = 0`, the equation `Δ H⃗ = L H⃗`
holds for each `L`, and neither the definite nor the diagonalizable case of Theorem 1.3 applies.
The result is `nullGraph_witness`. The last theorem applies the null-gradient conclusion. -/

namespace Biharmonic.Indefinite

/-- The domain `ℝ²`. -/
abbrev Plane := ℝ × ℝ

/-- The ambient space `ℝ³` with coordinates `(u, v, w)`. -/
abbrev Space := ℝ × ℝ × ℝ

theorem finrank_plane : finrank ℝ Plane = 2 := by simp [Plane]

theorem finrank_space : finrank ℝ Space = 3 := by simp [Space]

section Constant
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A metric with constant components has no Christoffel symbols. -/
theorem christoffel_const (B : Bil F) : christoffel (fun _ : F => B) = 0 := by
  funext v
  have h1 : koszul (fun _ : F => B) v = 0 := by
    ext X Y Z
    rw [koszul_apply, fderiv_fun_const]; simp
  rw [christoffel, h1]; simp

theorem curv_const (B : Bil F) (v X Y Z : F) :
    curv (christoffel fun _ : F => B) v X Y Z = 0 := by
  have h0 : fderiv ℝ (0 : F → F →L[ℝ] F →L[ℝ] F) v = 0 := by rw [fderiv_zero]; rfl
  rw [christoffel_const, curv, h0]; simp

theorem covAlong_const (B : Bil F) (φ V : E → F) (u X : E) :
    covAlong (fun _ : F => B) φ V u X = fderiv ℝ V u X := by
  rw [covAlong, christoffel_const]; simp

/-- The rough Laplacian of the zero field is zero. -/
theorem roughLap_zero [FiniteDimensional ℝ E] (g : F → Bil F) (φ : E → F) (u : E) :
    roughLap g φ (fun _ => 0) u = 0 := by
  have h1 : ∀ v, covAlong g φ (fun _ => 0) v = 0 := fun v => by
    rw [covAlong, fderiv_fun_const]; simp
  have h2 : covAlong2 g φ (fun _ => 0) u = fun _ _ => 0 := by
    funext X Y
    simp only [covAlong2, h1, zero_apply, sub_zero]
  rw [roughLap, h2]; simp [metricTrace]

/-- A nonzero operator with square zero is not diagonalizable. -/
theorem not_diagonalizable [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (h2 : T.comp T = 0)
    (h0 : T ≠ 0) : ¬ Diagonalizable T := by
  rintro ⟨b, d, hd⟩
  have hz : ∀ i, d i = 0 := fun i => by
    have h1 : T (T (b i)) = 0 := congrArg (fun S : E →L[ℝ] E => S (b i)) h2
    rw [hd, map_smul, hd, smul_smul] at h1
    exact mul_self_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (b.ne_zero i))
  apply h0
  have h3 : (T : E →ₗ[ℝ] E) = 0 := b.ext fun i => by
    change T (b i) = 0
    rw [hd, hz, zero_smul]
  ext X
  exact congrArg (fun S : E →ₗ[ℝ] E => S X) h3

end Constant

section Local

/-- The bilinear form `2 du dv + dw²`. -/
def lorentzForm : Bil Space :=
  let du := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dv := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dw := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  du.smulRight dv + dv.smulRight du + dw.smulRight dw

theorem lorentzForm_apply (X Y : Space) :
    lorentzForm X Y = X.1 * Y.2.1 + X.2.1 * Y.1 + X.2.2 * Y.2.2 := by
  simp [lorentzForm]

theorem lorentzForm_symm (X Y : Space) : lorentzForm X Y = lorentzForm Y X := by
  rw [lorentzForm_apply, lorentzForm_apply]; ring

theorem lorentzForm_nondeg : Nondeg lorentzForm := by
  intro X hX
  have h1 := hX (0, 1, 0)
  have h2 := hX (1, 0, 0)
  have h3 := hX (0, 0, 1)
  rw [lorentzForm_apply] at h1 h2 h3
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem lorentz_metricOn (U : Set Space) : MetricOn (fun _ => lorentzForm) U where
  smooth := contDiffOn_const
  symm _ _ := lorentzForm_symm
  nondeg _ _ := lorentzForm_nondeg

/-- The surface `(u, v) ↦ (u, v, u²)`. -/
def nullGraph (p : Plane) : Space := (p.1, p.2, p.1 ^ 2)

/-- The unit normal field `(0, -2 u, 1)`. -/
def nullNormal (p : Plane) : Space := (0, -2 * p.1, 1)

/-- The operator `(X₁, X₂) ↦ (0, 2 X₁)`. -/
def nilShape : Plane →L[ℝ] Plane :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0, 1) : Plane)

theorem nilShape_apply (X : Plane) : nilShape X = (0, 2 * X.1) := by simp [nilShape]

theorem nilShape_sq : nilShape.comp nilShape = 0 := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [ContinuousLinearMap.comp_apply, nilShape_apply, nilShape_apply]; simp

theorem nilShape_ne : nilShape ≠ 0 := by
  intro h
  have h1 := congrArg (fun S : Plane →L[ℝ] Plane => (S (1, 0)).2) h
  simp [nilShape_apply] at h1

theorem tr_nilShape : tr nilShape = 0 := by rw [nilShape, tr_smulRight]; simp

theorem nullGraph_contDiff : ContDiff ℝ ∞ nullGraph :=
  contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_fst.pow 2))

theorem nullNormal_contDiff : ContDiff ℝ ∞ nullNormal :=
  contDiff_const.prodMk ((contDiff_const.mul contDiff_fst).prodMk contDiff_const)

theorem fderiv_nullGraph (p X : Plane) :
    fderiv ℝ nullGraph p X = (X.1, X.2, 2 * p.1 * X.1) := by
  have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt nullGraph _ p := h1.prodMk (h2.prodMk (h1.pow 2))
  rw [h3.fderiv]; simp

theorem fderiv_nullNormal (p X : Plane) : fderiv ℝ nullNormal p X = (0, -2 * X.1, 0) := by
  have h1 : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h3 : HasFDerivAt nullNormal _ p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk
      ((h1.const_mul (-2)).prodMk (hasFDerivAt_const (1 : ℝ) p))
  rw [h3.fderiv]; simp

/-- The induced metric `4 u² du² + 2 du dv`. -/
theorem induced_nullGraph (p X Y : Plane) :
    induced (fun _ => lorentzForm) nullGraph p X Y =
      4 * p.1 ^ 2 * (X.1 * Y.1) + X.1 * Y.2 + X.2 * Y.1 := by
  rw [induced_apply, fderiv_nullGraph, fderiv_nullGraph, lorentzForm_apply]
  ring

theorem induced_nondeg (p : Plane) : Nondeg (induced (fun _ => lorentzForm) nullGraph p) := by
  intro X hX
  have h1 := hX (0, 1)
  have h2 := hX (1, 0)
  rw [induced_nullGraph] at h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (by simpa using h2)

/-- The induced metric has a vector of positive square at each point. -/
theorem induced_pos (p : Plane) :
    0 < induced (fun _ => lorentzForm) nullGraph p (1, 1 - 2 * p.1 ^ 2) (1, 1 - 2 * p.1 ^ 2) := by
  rw [induced_nullGraph]; ring_nf; norm_num

/-- The induced metric has a vector of negative square at each point. -/
theorem induced_neg (p : Plane) :
    induced (fun _ => lorentzForm) nullGraph p (1, -1 - 2 * p.1 ^ 2) (1, -1 - 2 * p.1 ^ 2) < 0 := by
  rw [induced_nullGraph]; ring_nf; norm_num

theorem nullGraph_local :
    Hypersurface 0 (fun _ => lorentzForm) univ nullGraph univ where
  openU := isOpen_univ
  openΩ := isOpen_univ
  metric := lorentz_metricOn univ
  maps := mapsTo_univ _ _
  smooth := nullGraph_contDiff.contDiffOn
  nondeg p _ := induced_nondeg p
  codim := by rw [finrank_plane, finrank_space]
  curvature v _ X Y Z := by rw [curv_const, zero_smul]

theorem nullNormal_unit :
    UnitNormal 1 (fun _ => lorentzForm) nullGraph univ nullNormal where
  isOpen := isOpen_univ
  epsq := one_pow 2
  smooth := nullNormal_contDiff.contDiffOn
  normal p _ X := by
    rw [fderiv_nullGraph, lorentzForm_apply]; simp only [nullNormal]; ring
  unit p _ := by rw [lorentzForm_apply]; simp [nullNormal]

theorem shape_nullGraph (p : Plane) :
    shape (fun _ => lorentzForm) nullGraph nullNormal p = nilShape := by
  refine ContinuousLinearMap.ext fun X => (induced_nondeg p).ext fun Y => ?_
  rw [shape_spec (induced_nondeg p), covAlong_const, fderiv_nullNormal, fderiv_nullGraph,
    lorentzForm_apply, induced_nullGraph, nilShape_apply]
  ring

theorem meanCurv_nullGraph (p : Plane) :
    meanCurv 1 (fun _ => lorentzForm) nullGraph nullNormal p = 0 := by
  rw [meanCurv, shape_nullGraph, tr_nilShape]; simp

theorem meanVec_nullGraph : meanVec (fun _ => lorentzForm) nullGraph = fun _ => 0 := by
  funext p
  rw [nullGraph_local.meanVec_eq nullNormal_unit (subset_univ _) (mem_univ p),
    meanCurv_nullGraph, zero_smul]

theorem meanEq_nullGraph (L : ℝ) : MeanEq (fun _ => lorentzForm) nullGraph L univ := by
  intro p _
  rw [meanVec_nullGraph, roughLap_zero, smul_zero]

variable {ε : ℝ} {ξ : Plane → Space} {O : Set Plane} {p : Plane}

/-- The shape operator of any unit normal field is a nonzero multiple of `nilShape`. -/
theorem shape_any (N : UnitNormal ε (fun _ => lorentzForm) nullGraph O ξ) (hp : p ∈ O) :
    ∃ s : ℝ, s ≠ 0 ∧ shape (fun _ => lorentzForm) nullGraph ξ p = s • nilShape := by
  have H := nullGraph_local
  have M := nullNormal_unit
  have u1 := M.unit p (mem_univ p)
  have uε := N.unit p hp
  have hε : ε ≠ 0 := by rintro rfl; simpa using N.epsq
  have hne : nullNormal p ≠ 0 := by
    intro h0
    rw [h0] at u1; simp at u1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ξ p = r • nullNormal p := by
    refine ⟨lorentzForm (ξ p) (nullNormal p), sub_eq_zero.1 ?_⟩
    refine H.complete (mem_univ p) (M.normal p (mem_univ p)) hne (fun Y => ?_) ?_
    · have h1 := N.normal p hp Y
      have h2 := M.normal p (mem_univ p) Y
      simp only [map_sub, sub_apply, map_smul, smul_apply] at h1 h2 ⊢
      rw [h1, h2]; simp
    · simp only [map_sub, sub_apply, map_smul, smul_apply] at u1 ⊢
      rw [u1]; simp
  have hr2 : r * r = ε := by
    rw [hr] at uε
    simp only [map_smul, smul_apply, smul_eq_mul] at uε u1
    rw [u1] at uε
    linarith
  have hr0 : r ≠ 0 := by rintro rfl; exact hε (by simpa using hr2.symm)
  refine ⟨(ε * r)⁻¹, inv_ne_zero (mul_ne_zero hε hr0), ?_⟩
  refine ContinuousLinearMap.ext fun X => (induced_nondeg p).ext fun Y => ?_
  have h1 := H.secondFF_eq N (subset_univ _) hp X Y
  rw [H.secondFF_eq M (subset_univ _) (mem_univ p) X Y, shape_nullGraph, hr] at h1
  have h2 := congrArg (fun w => lorentzForm w (nullNormal p)) h1
  simp only [map_smul, smul_apply, smul_eq_mul] at h2 u1
  rw [u1] at h2
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hε hr0)]
  linear_combination -h2

/-- The shape operator of any unit normal field is nilpotent, not zero, and not
diagonalizable. -/
theorem shape_any_nilpotent (N : UnitNormal ε (fun _ => lorentzForm) nullGraph O ξ) (hp : p ∈ O) :
    shape (fun _ => lorentzForm) nullGraph ξ p ≠ 0 ∧
    (shape (fun _ => lorentzForm) nullGraph ξ p).comp
      (shape (fun _ => lorentzForm) nullGraph ξ p) = 0 ∧
    ¬ Diagonalizable (shape (fun _ => lorentzForm) nullGraph ξ p) := by
  obtain ⟨s, hs, h⟩ := shape_any N hp
  have h0 : s • nilShape ≠ 0 := smul_ne_zero hs nilShape_ne
  have h2 : (s • nilShape).comp (s • nilShape) = 0 := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, nilShape_sq]; simp
  rw [h]
  exact ⟨h0, h2, not_diagonalizable h2 h0⟩

end Local

section Global

/-- The flat metric `2 du dv + dw²` on the manifold `ℝ³`. -/
def lorentzMetric : PseudoMetric Space Space where
  coord _ _ := lorentzForm
  metricOn e _ := lorentz_metricOn e.target
  compat e he e' he' v _ := by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    obtain rfl := chartedSpaceSelf_atlas.1 he'
    have h1 : (OpenPartialHomeomorph.refl Space ∘ (OpenPartialHomeomorph.refl Space).symm :
        Space → Space) = fun x => x := rfl
    refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
    rw [h1, induced_apply, fderiv_fun_id]; rfl

theorem lorentzMetric_coord (e : OpenPartialHomeomorph Space Space) :
    lorentzMetric.coord e = fun _ => lorentzForm := rfl

theorem lorentzMetric_curvature : lorentzMetric.ConstantCurvature 0 := by
  intro e _
  rw [lorentzMetric_coord]
  exact { lorentz_metricOn e.target with
    curvature := fun v _ X Y Z => by rw [curv_const, zero_smul] }

/-- The atlases of `ℝ²` and `ℝ³` consist of the identity, so local statements are global. -/
theorem in_charts {P : (Space → Bil Space) → (Plane → Space) → Set Plane → Prop}
    (h : P (fun _ => lorentzForm) nullGraph univ) :
    ∀ e ∈ atlas Plane Plane, ∀ e' ∈ atlas Space Space,
      P (lorentzMetric.coord e') (loc nullGraph e e') (dom nullGraph e e') := by
  intro e he e' he'
  obtain rfl := chartedSpaceSelf_atlas.1 he
  obtain rfl := chartedSpaceSelf_atlas.1 he'
  have h1 : dom nullGraph (OpenPartialHomeomorph.refl Plane) (OpenPartialHomeomorph.refl Space) =
      univ := by ext; simp [dom]
  rw [h1]
  exact h

theorem nullGraph_hypersurface :
    ImmersedHypersurface (E := Plane) lorentzMetric nullGraph where
  codim := by rw [finrank_plane, finrank_space]
  smooth := contMDiff_iff_contDiff.2 nullGraph_contDiff
  nondeg := in_charts (P := fun g f D => ∀ u ∈ D, Nondeg (induced g f u))
    fun p _ => induced_nondeg p

theorem nullGraph_meanEquation (L : ℝ) :
    MeanEquation (E := Plane) lorentzMetric nullGraph L :=
  in_charts (P := fun g f D => MeanEq g f L D) (meanEq_nullGraph L)

theorem nullGraph_minimal : IsMinimal (E := Plane) lorentzMetric nullGraph :=
  in_charts (P := fun g f D => ∀ u ∈ D, meanVec g f u = 0)
    fun p _ => congrFun meanVec_nullGraph p

/-- The induced metric takes both signs at each point. -/
theorem nullGraph_indefinite : ∀ e ∈ atlas Plane Plane, ∀ e' ∈ atlas Space Space,
    ∀ u ∈ dom nullGraph e e',
      (∃ X, 0 < induced (lorentzMetric.coord e') (loc nullGraph e e') u X X) ∧
      ∃ X, induced (lorentzMetric.coord e') (loc nullGraph e e') u X X < 0 :=
  in_charts (P := fun g f D => ∀ u ∈ D, (∃ X, 0 < induced g f u X X) ∧ ∃ X, induced g f u X X < 0)
    fun p _ => ⟨⟨_, induced_pos p⟩, ⟨_, induced_neg p⟩⟩

/-- `nullNormal` is a unit normal field on all of `ℝ²`. -/
theorem nullGraph_normal : ∀ e ∈ atlas Plane Plane, ∀ e' ∈ atlas Space Space,
    UnitNormal 1 (lorentzMetric.coord e') (loc nullGraph e e') (dom nullGraph e e') nullNormal ∧
    ∀ u ∈ dom nullGraph e e',
      shape (lorentzMetric.coord e') (loc nullGraph e e') nullNormal u = nilShape :=
  in_charts (P := fun g f D => UnitNormal 1 g f D nullNormal ∧
    ∀ u ∈ D, shape g f nullNormal u = nilShape)
    ⟨nullNormal_unit, fun p _ => shape_nullGraph p⟩

/-- For each local unit normal field the shape operator at each point is nilpotent, not zero, and
not diagonalizable. -/
theorem nullGraph_shape : ForNormals (E := Plane) lorentzMetric nullGraph fun _ g f ξ u =>
    shape g f ξ u ≠ 0 ∧ (shape g f ξ u).comp (shape g f ξ u) = 0 ∧
      ¬ Diagonalizable (shape g f ξ u) :=
  in_charts (P := fun g f D => ∀ (ε : ℝ) (ξ : Plane → Space) (O : Set Plane),
    UnitNormal ε g f O ξ → O ⊆ D → ∀ u ∈ O,
      shape g f ξ u ≠ 0 ∧ (shape g f ξ u).comp (shape g f ξ u) = 0 ∧
        ¬ Diagonalizable (shape g f ξ u))
    fun _ _ _ N _ _ hp => shape_any_nilpotent N hp

theorem nullGraph_not_definite : ¬ DefiniteInduced (E := Plane) lorentzMetric nullGraph := by
  intro h
  have h1 := h _ (chart_mem_atlas Plane (0 : Plane)) _ (chart_mem_atlas Space (0 : Space))
  have h2 : ((0, 1) : Plane) = 0 := h1 (0 : Plane) ⟨mem_univ _, mem_univ _⟩ (0, 1) (by
    change induced (fun _ => lorentzForm) nullGraph 0 (0, 1) (0, 1) = 0
    rw [induced_nullGraph]; simp)
  simp at h2

theorem nullGraph_not_diagonalizable :
    ¬ DiagonalizableShape (E := Plane) lorentzMetric nullGraph := by
  intro h
  have he := chart_mem_atlas Plane (0 : Plane)
  have he' := chart_mem_atlas Space (0 : Space)
  have N := (nullGraph_normal _ he _ he').1
  have hz : (0 : Plane) ∈ dom nullGraph (chartAt Plane (0 : Plane)) (chartAt Space (0 : Space)) :=
    ⟨mem_univ _, mem_univ _⟩
  exact (nullGraph_shape _ he _ he' _ _ _ N Subset.rfl 0 hz).2.2
    (h _ he _ he' _ _ _ N Subset.rfl 0 hz)

/-- **The hard case of Theorem 1.3 occurs.** The surface `(u, v) ↦ (u, v, u²)` in the flat space
`(ℝ³, 2 du dv + dw²)` satisfies all hypotheses of Theorem 1.3 for each `L`. Its induced metric
takes both signs at each point. It has a global unit normal field, and for each local unit normal
field the shape operator is nilpotent and not zero at each point. So both additional conditions of
the second part of Theorem 1.3 fail. -/
theorem nullGraph_witness :
    PreconnectedSpace Plane ∧ 2 ≤ finrank ℝ Plane ∧
    ImmersedHypersurface (E := Plane) lorentzMetric nullGraph ∧
    lorentzMetric.ConstantCurvature 0 ∧
    (∀ L, MeanEquation (E := Plane) lorentzMetric nullGraph L) ∧
    (∀ e ∈ atlas Plane Plane, ∀ e' ∈ atlas Space Space, ∀ u ∈ dom nullGraph e e',
      (∃ X, 0 < induced (lorentzMetric.coord e') (loc nullGraph e e') u X X) ∧
      ∃ X, induced (lorentzMetric.coord e') (loc nullGraph e e') u X X < 0) ∧
    (∀ e ∈ atlas Plane Plane, ∀ e' ∈ atlas Space Space, UnitNormal 1 (lorentzMetric.coord e')
      (loc nullGraph e e') (dom nullGraph e e') nullNormal) ∧
    (ForNormals (E := Plane) lorentzMetric nullGraph fun _ g f ξ u =>
      shape g f ξ u ≠ 0 ∧ (shape g f ξ u).comp (shape g f ξ u) = 0 ∧
        ¬ Diagonalizable (shape g f ξ u)) ∧
    ¬ DefiniteInduced (E := Plane) lorentzMetric nullGraph ∧
    ¬ DiagonalizableShape (E := Plane) lorentzMetric nullGraph :=
  ⟨inferInstance, finrank_plane.ge, nullGraph_hypersurface, lorentzMetric_curvature,
    nullGraph_meanEquation, nullGraph_indefinite, fun e he e' he' => (nullGraph_normal e he e' he').1,
    nullGraph_shape, nullGraph_not_definite, nullGraph_not_diagonalizable⟩

/-- Theorem 1.3 takes this surface as input. This is a check of the hypotheses only, the
conclusion is clear here because `H = 0`. -/
theorem nullGraph_theorem_1_3 :
    ForNormals (E := Plane) lorentzMetric nullGraph fun ε g f ξ u =>
      induced g f u (grad (induced g f) (meanCurv ε g f ξ) u)
        (grad (induced g f) (meanCurv ε g f ξ) u) = 0 :=
  nullGraph_hypersurface.null_gradient no_matrix_path finrank_plane.ge lorentzMetric_curvature
    (nullGraph_meanEquation 0)

end Global
end Biharmonic.Indefinite
