-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.MatrixDefs
public import Biharmonic.Geometry.Tensor
public import Biharmonic.Geometry.Charpoly

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Lemma 2.2 on the hypersurface
-/

namespace Biharmonic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Covariant derivative of a field of endomorphisms. -/
def covEnd (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → E →L[ℝ] E) (u X : E) : E →L[ℝ] E :=
  fderiv ℝ T u X + (Γ u X).comp (T u) - (T u).comp (Γ u X)

/-- Covariant derivative of a vector field. -/
def covVec (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (u : E) : E →L[ℝ] E :=
  fderiv ℝ V u + (Γ u).flip (V u)

theorem covVec_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (u X : E) :
    covVec Γ V u X = fderiv ℝ V u X + Γ u X (V u) := by simp [covVec]

theorem covEnd_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → E →L[ℝ] E) (u X Y : E) :
    covEnd Γ T u X Y = fderiv ℝ T u X Y + Γ u X (T u Y) - T u (Γ u X Y) := by simp [covEnd]

/-- Smooth fields satisfying Gauss, Codazzi and the tangential equation of
Lemma 2.1 for `κ = -(n ε / 2) H`. Here `G` is its gradient. The normal equation
is included for `some L`, and omitted for `none` as in Remark 5.2. -/
structure Intrinsic [FiniteDimensional ℝ E] (c ε : ℝ) (L : Option ℝ) (Ω : Set E) (h : E → Bil E)
    (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) (κ : E → ℝ) (G : E → E) : Prop where
  isOpen : IsOpen Ω
  sh : ContDiffOn ℝ ∞ h Ω
  sΓ : ContDiffOn ℝ ∞ Γ Ω
  sA : ContDiffOn ℝ ∞ A Ω
  sκ : ContDiffOn ℝ ∞ κ Ω
  sG : ContDiffOn ℝ ∞ G Ω
  epsq : ε ^ 2 = 1
  symm : ∀ u ∈ Ω, ∀ X Y, h u X Y = h u Y X
  nondeg : ∀ u ∈ Ω, Nondeg (h u)
  tors : ∀ u ∈ Ω, ∀ X Y, Γ u X Y = Γ u Y X
  compat : ∀ u ∈ Ω, ∀ X Y Z, fderiv ℝ h u X Y Z = h u (Γ u X Y) Z + h u Y (Γ u X Z)
  self : ∀ u ∈ Ω, ∀ X Y, h u (A u X) Y = h u X (A u Y)
  gauss : ∀ u ∈ Ω, ∀ X Y Z, curv Γ u X Y Z = c • (h u Y Z • X - h u X Z • Y) +
    ε • (h u (A u Y) Z • A u X - h u (A u X) Z • A u Y)
  codazzi : ∀ u ∈ Ω, ∀ X Y, covEnd Γ A u X Y = covEnd Γ A u Y X
  trace : ∀ u ∈ Ω, tr (A u) = -2 * κ u
  grad : ∀ u ∈ Ω, ∀ X, h u (G u) X = fderiv ℝ κ u X
  eig : ∀ u ∈ Ω, A u (G u) = κ u • G u
  lap : ∀ l : ℝ, L = some l → ∀ u ∈ Ω, -tr (covVec Γ G u) + ε * κ u * tr ((A u).comp (A u)) = l * κ u

section General
variable {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : E}

theorem deriv_h (hh : DifferentiableAt ℝ h u)
    (hc : ∀ X Y Z, fderiv ℝ h u X Y Z = h u (Γ u X Y) Z + h u Y (Γ u X Z))
    {V W : E → E} (hV : DifferentiableAt ℝ V u) (hW : DifferentiableAt ℝ W u) (X : E) :
    fderiv ℝ (fun v => h v (V v) (W v)) u X =
      h u (covVec Γ V u X) (W u) + h u (V u) (covVec Γ W u X) := by
  rw [((hh.hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt).fderiv]
  simp only [covVec_apply, map_add, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hc]
  ring

theorem covVec_const (Y X : E) : covVec Γ (fun _ => Y) u X = Γ u X Y := by simp [covVec_apply]

theorem covVec_smul {f : E → ℝ} {V : E → E} (hf : DifferentiableAt ℝ f u)
    (hV : DifferentiableAt ℝ V u) (X : E) :
    covVec Γ (fun v => f v • V v) u X = fderiv ℝ f u X • V u + f u • covVec Γ V u X := by
  rw [covVec_apply, covVec_apply, (hf.hasFDerivAt.fun_smul hV.hasFDerivAt).fderiv]
  simp
  abel

/-- Ricci identity. -/
theorem ricci_identity {V : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hu : u ∈ Ω)
    (hV : ContDiffOn ℝ ∞ V Ω) (hΓ : ContDiffOn ℝ ∞ Γ Ω)
    (ht : ∀ X Y, Γ u X Y = Γ u Y X) (X Y : E) :
    covEnd Γ (covVec Γ V) u X Y - covEnd Γ (covVec Γ V) u Y X = curv Γ u X Y (V u) := by
  have d1 := (smooth_diff hΩ (smooth_fderiv hΩ hV) hu).hasFDerivAt
  have d2 := (smooth_diff hΩ hV hu).hasFDerivAt
  have d3 := (smooth_diff hΩ hΓ hu).hasFDerivAt
  have key : ∀ X Y, fderiv ℝ (covVec Γ V) u X Y = fderiv ℝ (fderiv ℝ V) u X Y +
      fderiv ℝ Γ u X Y (V u) + Γ u Y (fderiv ℝ V u X) := by
    intro X Y
    have e1 := (d1.clm_apply (hasFDerivAt_const Y u)).add
      ((d3.clm_apply (hasFDerivAt_const Y u)).clm_apply d2)
    have hT : DifferentiableAt ℝ (covVec Γ V) u := by
      have : ContDiffOn ℝ ∞ (covVec Γ V) Ω := (smooth_fderiv hΩ hV).add
        ((((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.contDiff.comp_contDiffOn
          hΓ)).clm_apply hV)
      exact smooth_diff hΩ this hu
    have e2 := hT.hasFDerivAt.clm_apply (hasFDerivAt_const Y u)
    have e3 := congrArg (fun L : E →L[ℝ] E => L X) (e2.unique (e1.congr_of_eventuallyEq
      (Eventually.of_forall fun v => by simp [covVec_apply])))
    simpa [add_assoc, add_comm, add_left_comm] using e3
  rw [covEnd_apply, covEnd_apply, key, key, second_symm hΩ hV hu X Y, ht Y X, curv]
  simp only [covVec_apply, map_add]
  abel

end General

variable [FiniteDimensional ℝ E]
  {c ε : ℝ} {L : Option ℝ} {Ω : Set E} {h : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {κ : E → ℝ} {G : E → E}

theorem Intrinsic.mono (I : Intrinsic c ε L Ω h Γ A κ G) {O : Set E} (hO : IsOpen O)
    (hs : O ⊆ Ω) : Intrinsic c ε L O h Γ A κ G where
  isOpen := hO
  sh := I.sh.mono hs
  sΓ := I.sΓ.mono hs
  sA := I.sA.mono hs
  sκ := I.sκ.mono hs
  sG := I.sG.mono hs
  epsq := I.epsq
  symm u hu := I.symm u (hs hu)
  nondeg u hu := I.nondeg u (hs hu)
  tors u hu := I.tors u (hs hu)
  compat u hu := I.compat u (hs hu)
  self u hu := I.self u (hs hu)
  gauss u hu := I.gauss u (hs hu)
  codazzi u hu := I.codazzi u (hs hu)
  trace u hu := I.trace u (hs hu)
  grad u hu := I.grad u (hs hu)
  eig u hu := I.eig u (hs hu)
  lap l hL u hu := I.lap l hL u (hs hu)

theorem Intrinsic.covEnd_self (I : Intrinsic c ε L Ω h Γ A κ G) {u : E} (hu : u ∈ Ω)
    (X Y Z : E) : h u (covEnd Γ A u X Y) Z = h u Y (covEnd Γ A u X Z) := by
  have dh := smooth_diff I.isOpen I.sh hu
  have dA := smooth_diff I.isOpen I.sA hu
  have e0 : (fun v => h v (A v Y) Z) =ᶠ[𝓝 u] fun v => h v Y (A v Z) := by
    filter_upwards [I.isOpen.mem_nhds hu] with v hv using I.self v hv Y Z
  have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
  have dAY : ∀ Y, DifferentiableAt ℝ (fun v => A v Y) u := fun Y =>
    dA.clm_apply (differentiableAt_const Y)
  have fA : ∀ Y, fderiv ℝ (fun v => A v Y) u X = fderiv ℝ A u X Y := fun Y => by
    rw [(dA.hasFDerivAt.clm_apply (hasFDerivAt_const Y u)).fderiv]; simp
  rw [deriv_h dh (I.compat u hu) (dAY Y) (differentiableAt_const Z),
    deriv_h dh (I.compat u hu) (differentiableAt_const Y) (dAY Z)] at e1
  simp only [covVec_const] at e1
  simp only [covVec_apply, fA] at e1
  simp only [covEnd_apply, map_add, map_sub, add_apply, sub_apply]
  have s1 := I.self u hu (Γ u X Y) Z
  have s2 := I.self u hu Y (Γ u X Z)
  simp only [map_add, add_apply] at e1
  linarith

/-- Symmetry of the Hessian. -/
theorem Intrinsic.hess (I : Intrinsic c ε L Ω h Γ A κ G) {u : E} (hu : u ∈ Ω) (X Y : E) :
    h u (covVec Γ G u X) Y = h u (covVec Γ G u Y) X := by
  have dh := smooth_diff I.isOpen I.sh hu
  have dG := smooth_diff I.isOpen I.sG hu
  have key : ∀ X Y, h u (covVec Γ G u X) Y + h u (G u) (Γ u X Y) =
      fderiv ℝ (fderiv ℝ κ) u X Y := by
    intro X Y
    have e0 : (fun v => h v (G v) Y) =ᶠ[𝓝 u] fun v => fderiv ℝ κ v Y := by
      filter_upwards [I.isOpen.mem_nhds hu] with v hv using I.grad v hv Y
    have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
    rw [deriv_h dh (I.compat u hu) dG (differentiableAt_const Y), covVec_const] at e1
    rw [e1, ((smooth_diff I.isOpen (smooth_fderiv I.isOpen I.sκ) hu).hasFDerivAt.clm_apply
      (hasFDerivAt_const Y u)).fderiv]
    simp
  have h1 := key X Y
  have h2 := key Y X
  rw [second_symm I.isOpen I.sκ hu Y X, I.tors u hu Y X] at h2
  linarith

/-- The unit field `e` in the direction of the gradient, `G = r e`. -/
structure Frame (c ε : ℝ) (L : Option ℝ) (ε₀ : ℝ) (O : Set E) (h : E → Bil E)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] E) (κ : E → ℝ) (G e : E → E) (r : E → ℝ) :
    Prop extends Intrinsic c ε L O h Γ A κ G where
  se : ContDiffOn ℝ ∞ e O
  sr : ContDiffOn ℝ ∞ r O
  eps0 : ε₀ ^ 2 = 1
  unit : ∀ u ∈ O, h u (e u) (e u) = ε₀
  Ge : ∀ u ∈ O, G u = r u • e u
  rne : ∀ u ∈ O, r u ≠ 0

theorem Intrinsic.exists_frame (I : Intrinsic c ε L Ω h Γ A κ G) {u₀ : E} (hu₀ : u₀ ∈ Ω)
    (hne : h u₀ (G u₀) (G u₀) ≠ 0) :
    ∃ (ε₀ : ℝ) (O : Set E) (e : E → E) (r : E → ℝ), u₀ ∈ O ∧ O ⊆ Ω ∧
      Frame c ε L ε₀ O h Γ A κ G e r := by
  set q : E → ℝ := fun v => h v (G v) (G v) with hq
  have smq : ContDiffOn ℝ ∞ q Ω := (I.sh.clm_apply I.sG).clm_apply I.sG
  obtain ⟨ε₀, h0, hpos⟩ : ∃ ε₀ : ℝ, ε₀ ^ 2 = 1 ∧ 0 < ε₀ * q u₀ := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨-1, by norm_num, by simpa [hq] using hl⟩
    · exact ⟨1, by norm_num, by simpa [hq] using hl⟩
  set O : Set E := Ω ∩ (fun v => ε₀ * q v) ⁻¹' Ioi 0 with hOdef
  have hO : IsOpen O := (continuousOn_const.mul smq.continuousOn).isOpen_inter_preimage I.isOpen
    isOpen_Ioi
  have hsub : O ⊆ Ω := inter_subset_left
  set r : E → ℝ := fun v => √(ε₀ * q v) with hr
  have rpos : ∀ v ∈ O, 0 < r v := fun v hv => Real.sqrt_pos.2 hv.2
  have sr : ContDiffOn ℝ ∞ r O :=
    (contDiffOn_const.mul (smq.mono hsub)).sqrt fun v hv => ne_of_gt hv.2
  refine ⟨ε₀, O, fun v => (r v)⁻¹ • G v, r, ⟨hu₀, hpos⟩, hsub, ?_⟩
  refine { I.mono hO hsub with
    se := (sr.inv fun v hv => (rpos v hv).ne').smul (I.sG.mono hsub)
    sr := sr
    eps0 := h0
    unit := fun v hv => ?_
    Ge := fun v hv => by rw [smul_smul, mul_inv_cancel₀ (rpos v hv).ne', one_smul]
    rne := fun v hv => (rpos v hv).ne' }
  have h1 : r v * r v = ε₀ * q v := Real.mul_self_sqrt (le_of_lt hv.2)
  have h2 := (rpos v hv).ne'
  have h3 : h v (G v) (G v) = ε₀ * (r v * r v) := by
    rw [h1, ← mul_assoc, ← sq, h0, one_mul]
  simp only [map_smul, smul_apply, smul_eq_mul, h3]
  field_simp

namespace Frame
variable {ε₀ : ℝ} {O : Set E} {e : E → E} {r : E → ℝ} (F : Frame c ε L ε₀ O h Γ A κ G e r)
  {u : E}
include F

theorem mono {O' : Set E} (hO : IsOpen O') (hs : O' ⊆ O) :
    Frame c ε L ε₀ O' h Γ A κ G e r :=
  { F.toIntrinsic.mono hO hs with
    se := F.se.mono hs
    sr := F.sr.mono hs
    eps0 := F.eps0
    unit := fun u hu => F.unit u (hs hu)
    Ge := fun u hu => F.Ge u (hs hu)
    rne := fun u hu => F.rne u (hs hu) }

theorem eps0ne : ε₀ ≠ 0 := by rintro rfl; simpa using F.eps0

theorem ene (hu : u ∈ O) : e u ≠ 0 := by
  intro h0
  have := F.unit u hu
  rw [h0] at this
  exact F.eps0ne (by simpa using this.symm)

theorem dκ (hu : u ∈ O) (X : E) : fderiv ℝ κ u X = r u * h u (e u) X := by
  rw [← F.grad u hu, F.Ge u hu]; simp

theorem Ae (hu : u ∈ O) : A u (e u) = κ u • e u := by
  have := F.eig u hu
  rw [F.Ge u hu, map_smul, smul_comm] at this
  exact smul_right_injective _ (F.rne u hu) this

theorem Ne (hu : u ∈ O) : (A u - κ u • 1) (e u) = 0 := by simp [F.Ae hu]

theorem Nself (hu : u ∈ O) (X Y : E) :
    h u ((A u - κ u • 1) X) Y = h u X ((A u - κ u • 1) Y) := by
  simp [F.self u hu]

/-- `h(∇_X e, e) = 0`. -/
theorem covE_e (hu : u ∈ O) (X : E) : h u (covVec Γ e u X) (e u) = 0 := by
  have de := smooth_diff F.isOpen F.se hu
  have e0 : (fun v => h v (e v) (e v)) =ᶠ[𝓝 u] fun _ => ε₀ := by
    filter_upwards [F.isOpen.mem_nhds hu] with v hv using F.unit v hv
  have e1 := congrArg (fun L : E →L[ℝ] ℝ => L X) e0.fderiv_eq
  rw [deriv_h (smooth_diff F.isOpen F.sh hu) (F.compat u hu) de de,
    F.symm u hu (e u)] at e1
  simp at e1
  linarith

theorem covA_e (hu : u ∈ O) (X : E) : covEnd Γ A u X (e u) =
    (r u * h u (e u) X) • e u - (A u - κ u • 1) (covVec Γ e u X) := by
  have de := smooth_diff F.isOpen F.se hu
  have dA := smooth_diff F.isOpen F.sA hu
  have dk := smooth_diff F.isOpen F.sκ hu
  have e0 : (fun v => A v (e v)) =ᶠ[𝓝 u] fun v => κ v • e v := by
    filter_upwards [F.isOpen.mem_nhds hu] with v hv using F.Ae hv
  have e1 := congrArg (fun L : E →L[ℝ] E => L X) e0.fderiv_eq
  rw [(dA.hasFDerivAt.clm_apply de.hasFDerivAt).fderiv,
    (dk.hasFDerivAt.fun_smul de.hasFDerivAt).fderiv] at e1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, F.dκ hu] at e1
  have e2 : fderiv ℝ A u X (e u) = κ u • fderiv ℝ e u X + (r u * h u (e u) X) • e u -
      A u (fderiv ℝ e u X) := by rw [← e1]; abel
  rw [covEnd_apply, e2, covVec_apply, F.Ae hu]
  simp only [map_smul, sub_apply, smul_apply, one_apply_eq_self, map_add]
  abel

/-- Equation (2.6), `∇_e A = r ⟨e, ·⟩ e + (A - κ) S` with `S = -∇e`. -/
theorem covA_dir (hu : u ∈ O) : covEnd Γ A u (e u) =
    r u • (h u (e u)).smulRight (e u) + (A u - κ u • 1) * (-covVec Γ e u) := by
  ext X
  rw [F.codazzi u hu, F.covA_e hu]
  simp [smul_smul, sub_eq_add_neg]

theorem NS_self (hu : u ∈ O) (X Y : E) :
    h u ((A u - κ u • 1) (covVec Γ e u X)) Y = h u X ((A u - κ u • 1) (covVec Γ e u Y)) := by
  have h1 := F.covEnd_self hu (e u) X Y
  rw [F.codazzi u hu (e u) X, F.codazzi u hu (e u) Y, F.covA_e hu, F.covA_e hu] at h1
  simp only [map_sub, map_smul, sub_apply (F := E →L[ℝ] ℝ), smul_apply (F := E →L[ℝ] ℝ),
    smul_eq_mul, F.symm u hu X (e u)] at h1
  linarith

theorem NSe (hu : u ∈ O) : (A u - κ u • 1) (covVec Γ e u (e u)) = 0 := by
  refine F.nondeg u hu _ fun Y => ?_
  rw [F.NS_self hu, ← F.Nself hu, F.Ne hu]; simp

theorem covG (hu : u ∈ O) (X : E) : covVec Γ G u X =
    fderiv ℝ r u X • e u + r u • covVec Γ e u X := by
  have e0 : G =ᶠ[𝓝 u] fun v => r v • e v := by
    filter_upwards [F.isOpen.mem_nhds hu] with v hv using F.Ge v hv
  rw [← covVec_smul (smooth_diff F.isOpen F.sr hu) (smooth_diff F.isOpen F.se hu),
    covVec_apply, covVec_apply, e0.fderiv_eq, F.Ge u hu]

/-- `B` and `Ω` commute. -/
theorem NS_comm (hu : u ∈ O) :
    (A u - κ u • 1) * covVec Γ e u = covVec Γ e u * (A u - κ u • 1) := by
  have hess : ∀ X Y, fderiv ℝ r u X * h u (e u) Y + r u * h u (covVec Γ e u X) Y =
      fderiv ℝ r u Y * h u (e u) X + r u * h u (covVec Γ e u Y) X := by
    intro X Y
    have := F.hess hu X Y
    simpa [F.covG hu] using this
  ext X
  refine (F.nondeg u hu).ext fun Y => ?_
  simp only [mul_apply_eq_comp]
  set N := A u - κ u • 1 with hN
  have e1 : h u (e u) (N X) = 0 := by rw [← F.Nself hu, F.Ne hu]; simp
  have e2 := hess (N X) (e u)
  rw [F.covE_e hu, e1, F.unit u hu, F.symm u hu _ (N X), F.Nself hu X, F.NSe hu] at e2
  have e3 : fderiv ℝ r u (N X) = 0 := by
    have : fderiv ℝ r u (N X) * ε₀ = 0 := by simpa using e2
    exact (mul_eq_zero.1 this).resolve_right F.eps0ne
  have e4 := hess (N X) Y
  rw [e3, e1] at e4
  have e5 : h u (covVec Γ e u (N X)) Y = h u (covVec Γ e u Y) (N X) :=
    mul_left_cancel₀ (F.rne u hu) (by simpa using e4)
  rw [e5, F.symm u hu _ (N X), F.Nself hu X, F.NS_self hu]

/-- Dense set of Lemma 2.2: somewhere `κ` is a simple eigenvalue of `A`. -/
theorem exists_simple (hne : O.Nonempty) : ∃ u ∈ O, cf 1 (A u - κ u • 1) ≠ 0 := by
  classical
  have hex : ∃ j, ∃ u ∈ O, cf j (A u - κ u • 1) ≠ 0 := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨finrank ℝ E, u, hu, by rw [cf_top]; exact one_ne_zero⟩
  obtain ⟨u, hu, hcf⟩ := Nat.find_spec hex
  have hlow : ∀ i < Nat.find hex, ∀ v ∈ O, cf i (A v - κ v • 1) = 0 := by
    intro i hi v hv
    by_contra hc
    exact Nat.find_min hex hi ⟨v, hv, hc⟩
  obtain ⟨J, hJ⟩ : ∃ J, Nat.find hex = J + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hcf ?_
    rw [h0]
    exact cf_zero_of_ker (F.ene hu) (F.Ne hu)
  rw [hJ] at hcf hlow
  have dA := (smooth_diff F.isOpen F.sA hu).hasFDerivAt
  have dk := (smooth_diff F.isOpen F.sκ hu).hasFDerivAt
  have dN : HasFDerivAt (fun v => A v - κ v • (1 : E →L[ℝ] E))
      (fderiv ℝ A u - (fderiv ℝ κ u).smulRight 1) u := dA.sub (dk.smul_const _)
  have dc := (((cf_contDiff (E := E) J).differentiable (by simp)) (A u - κ u • 1)).hasFDerivAt
  have d0 := HasFDerivAt.comp u dc dN
  have d1 : HasFDerivAt (cf J ∘ fun v => A v - κ v • (1 : E →L[ℝ] E)) (0 : E →L[ℝ] ℝ) u := by
    refine (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
    filter_upwards [F.isOpen.mem_nhds hu] with v hv using hlow J (Nat.lt_succ_self J) v hv
  have d2 := congrArg (fun L : E →L[ℝ] ℝ => L (e u)) (d0.unique d1)
  have d3 : (fderiv ℝ A u - (fderiv ℝ κ u).smulRight (1 : E →L[ℝ] E)) (e u) =
      (r u * ε₀) • ((ε₀ • h u (e u)).smulRight (e u) - 1) +
        (A u - κ u • 1) * (-covVec Γ e u) +
        ((-Γ u (e u)) * (A u - κ u • 1) - (A u - κ u • 1) * (-Γ u (e u))) := by
    have h1 := F.covA_dir hu
    have h2 : fderiv ℝ A u (e u) = covEnd Γ A u (e u) - (Γ u (e u)).comp (A u) +
        (A u).comp (Γ u (e u)) := by rw [covEnd]; abel
    rw [sub_apply, h2, h1]
    ext X
    have h3 : ε₀ * ε₀ = 1 := by rw [← sq, F.eps0]
    have h4 : r u * ε₀ * (ε₀ * h u (e u) X) = r u * h u (e u) X := by
      linear_combination (r u * h u (e u) X) * h3
    simp only [ContinuousLinearMap.smulRight_apply, F.dκ hu, F.unit u hu, add_apply, sub_apply,
      smul_apply, one_apply_eq_self, mul_apply_eq_comp, neg_apply, ContinuousLinearMap.comp_apply,
      smul_sub, smul_smul, smul_eq_mul, h4, map_sub, map_neg, map_smul]
    module
  have hη : (ε₀ • h u (e u)) (e u) = 1 := by simp [F.unit u hu, ← sq, F.eps0]
  simp only [ContinuousLinearMap.comp_apply] at d2
  rw [d3, fderiv_cf_total hη (F.Ne hu) (by rw [mul_neg, F.NS_comm hu, neg_mul])
    (fun i hi => hlow i hi u hu)] at d2
  have hJ0 : J = 0 := by
    have : r u * ε₀ * J * cf (J + 1) (A u - κ u • 1) = 0 := by simpa using d2
    have h5 := (mul_eq_zero.1 this).resolve_right hcf
    have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero (F.rne u hu) F.eps0ne)
    exact_mod_cast h6
  exact ⟨u, hu, by simpa [hJ0] using hcf⟩

/-- The points where `κ` is a simple eigenvalue of `A`, so not an eigenvalue of `B`, are dense
in `O`. They form an open set because the coefficient is continuous. -/
theorem dense_simple : O ⊆ closure {u | u ∈ O ∧ cf 1 (A u - κ u • 1) ≠ 0} := by
  intro u hu
  rw [mem_closure_iff]
  intro V hV huV
  obtain ⟨v, hv, hs⟩ := (F.mono (F.isOpen.inter hV) inter_subset_left).exists_simple ⟨u, hu, huV⟩
  exact ⟨v, hv.2, hv.1, hs⟩

/-- `∇_e e = 0` where `κ` is a simple eigenvalue. -/
theorem geodesic (hu : u ∈ O) (hs : cf 1 (A u - κ u • 1) ≠ 0) : covVec Γ e u (e u) = 0 := by
  obtain ⟨a, ha⟩ := ker_of_cf_one hs (F.ene hu) (F.Ne hu) (F.NSe hu)
  have := F.covE_e hu (e u)
  rw [ha, map_smul, smul_apply, F.unit u hu, smul_eq_mul] at this
  rw [ha, (mul_eq_zero.1 this).resolve_right F.eps0ne, zero_smul]

/-- The third equation in (2.5) before the change of notation. -/
theorem dr_dir {l : ℝ} (hL : L = some l) (hu : u ∈ O) : fderiv ℝ r u (e u) =
    -r u * tr (covVec Γ e u) + κ u * (ε * tr ((A u).comp (A u)) - l) := by
  have h1 : covVec Γ G u = (fderiv ℝ r u).smulRight (e u) + r u • covVec Γ e u := by
    ext X; simp [F.covG hu]
  have h2 := F.lap l hL u hu
  rw [h1, tr_add, tr_smul, tr_smulRight] at h2
  linarith

theorem smooth_covE : ContDiffOn ℝ ∞ (covVec Γ e) O :=
  (smooth_fderiv F.isOpen F.se).add
    ((((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      F.sΓ)).clm_apply F.se)

/-- Riccati equation, the second equation in (2.5). -/
theorem riccati (hgeo : ∀ v ∈ O, covVec Γ e v (e v) = 0) (hu : u ∈ O) {X : E}
    (hX : h u (e u) X = 0) : covEnd Γ (covVec Γ e) u (e u) X =
      -(covVec Γ e u (covVec Γ e u X)) - ε₀ • (c • X + (ε * κ u) • A u X) := by
  have dT := (smooth_diff F.isOpen F.smooth_covE hu).hasFDerivAt
  have de := (smooth_diff F.isOpen F.se hu).hasFDerivAt
  have e0 : (fun v => covVec Γ e v (e v)) =ᶠ[𝓝 u] fun _ => (0 : E) := by
    filter_upwards [F.isOpen.mem_nhds hu] with v hv using hgeo v hv
  have e1 := congrArg (fun L : E →L[ℝ] E => L X) e0.fderiv_eq
  rw [(dT.clm_apply de).fderiv] at e1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_fun_const, zero_apply] at e1
  have e2 : fderiv ℝ (covVec Γ e) u X (e u) = -covVec Γ e u (fderiv ℝ e u X) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e1
  have e3 : covEnd Γ (covVec Γ e) u X (e u) = -(covVec Γ e u (covVec Γ e u X)) := by
    rw [covEnd_apply, hgeo u hu, e2, covVec_apply Γ e u X]
    simp only [map_zero, map_add]; abel
  have e4 := ricci_identity F.isOpen hu F.se F.sΓ (F.tors u hu) (e u) X
  rw [e3, F.gauss u hu, F.Ae hu] at e4
  have hX' : h u X (e u) = 0 := by rw [F.symm u hu]; exact hX
  have hAX : h u (A u X) (e u) = 0 := by rw [F.self u hu, F.Ae hu]; simp [hX']
  rw [eq_add_of_sub_eq e4]
  simp only [hX', hAX, F.unit u hu, map_smul, smul_apply, zero_smul, zero_sub, smul_neg,
    smul_add, smul_smul, smul_eq_mul]
  module

end Frame
end Biharmonic
