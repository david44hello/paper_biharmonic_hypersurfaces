-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

/-! # Consequences: `Δ H⃗ = L H⃗` with `L ≤ 0` implies minimal

If `H⃗ ≠ 0` at a point, then `|A|² = L ≤ 0` there by Theorem 1.2. The shape operator is self-adjoint
for a positive definite metric, so `A = 0` and `H⃗ = 0`. Connectedness is not used. -/

namespace Biharmonic

section Trace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `tr T² = ∑ ⟨T bᵢ, T bᵢ⟩ / ⟨bᵢ, bᵢ⟩` in an orthogonal basis, for self-adjoint `T`. -/
theorem exists_tr_sq {h : Bil E} (hs : ∀ X Y, h X Y = h Y X) (hp : ∀ X, X ≠ 0 → 0 < h X X)
    {T : E →L[ℝ] E} (hT : ∀ X Y, h (T X) Y = h X (T Y)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      tr (T.comp T) = ∑ i, h (T (b i)) (T (b i)) / h (b i) (b i) := by
  let B : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun X Y => h X Y)
    (fun X Y Z => by simp) (fun r X Y => by simp) (fun X Y Z => by simp) (fun r X Y => by simp)
  have hB : ∀ X Y, B X Y = h X Y := fun _ _ => rfl
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    ⟨fun X Y => by simpa [hB] using hs X Y⟩
  have ho : ∀ i j, i ≠ j → h (b i) (b j) = 0 := fun i j hij => hb hij
  have hrep : ∀ Z i, b.repr Z i = h Z (b i) / h (b i) (b i) := by
    intro Z i
    rw [eq_div_iff (hp _ (b.ne_zero i)).ne']
    conv_rhs => rw [← b.sum_repr Z]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ho j i hj, mul_zero])
      (fun hi => (hi (Finset.mem_univ i)).elim)]
  refine ⟨b, ?_⟩
  rw [tr, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change b.repr (T (T (b i))) i = _
  rw [hrep, hT]

/-- A self-adjoint operator of a positive definite form with `tr T² ≤ 0` is zero. -/
theorem selfAdjoint_zero {h : Bil E} (hs : ∀ X Y, h X Y = h Y X) (hp : ∀ X, X ≠ 0 → 0 < h X X)
    {T : E →L[ℝ] E} (hT : ∀ X Y, h (T X) Y = h X (T Y)) (h0 : tr (T.comp T) ≤ 0) : T = 0 := by
  obtain ⟨b, hb⟩ := exists_tr_sq hs hp hT
  have hnn : ∀ X, 0 ≤ h X X := fun X => by
    by_cases hX : X = 0
    · simp [hX]
    · exact (hp X hX).le
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ h (T (b i)) (T (b i)) / h (b i) (b i) :=
    fun i _ => div_nonneg (hnn _) (hnn _)
  rw [hb] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (le_antisymm h0 (Finset.sum_nonneg hterm))
  have h2 : ∀ i, T (b i) = 0 := by
    intro i
    by_contra hne
    exact (div_pos (hp _ hne) (hp _ (b.ne_zero i))).ne' (h1 i (Finset.mem_univ i))
  have h3 : (T : E →ₗ[ℝ] E) = 0 := b.ext fun i => by simpa using h2 i
  ext X
  exact congrArg (fun S : E →ₗ[ℝ] E => S X) h3

end Trace

section Local
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {c L : ℝ} {g : F → Bil F} {U : Set F} {φ : E → F} {Ω : Set E}

/-- Induced metrics of a positive definite metric are positive definite. -/
theorem IsoImm.induced_pos (H : IsoImm g U φ Ω) (hp : ∀ v ∈ U, ∀ X, X ≠ 0 → 0 < g v X X)
    {u : E} (hu : u ∈ Ω) {X : E} (hX : X ≠ 0) : 0 < induced g φ u X X := by
  rw [induced_apply]
  refine hp _ (H.maps hu) _ fun h0 => hX (H.nondeg u hu X fun Y => ?_)
  rw [induced_apply, h0]; simp

/-- One chart: the mean curvature vector vanishes if `L ≤ 0`. -/
theorem Hypersurface.meanVec_zero_of_nonpos (H : Hypersurface c g U φ Ω) (hNo : NoMatrixPath)
    (hn : 2 ≤ finrank ℝ E) (hp : ∀ v ∈ U, ∀ X, X ≠ 0 → 0 < g v X X) (heq : MeanEq g φ L Ω)
    (hL : L ≤ 0) {u : E} (hu : u ∈ Ω) : meanVec g φ u = 0 := by
  by_contra hne
  have h0 : sqMean g φ u ≠ 0 := fun h => hne (H.meanVec_zero hu h)
  obtain ⟨ε, ξ, O, huO, hs, N⟩ := H.exists_normal hu
  have hd : DefiniteOn (induced g φ) Ω := H.definite_of_ambient fun v hv X hX => by
    by_contra hX0
    exact (hp v hv X hX0).ne' hX
  have h1 := H.trace_sq N hs hn heq
    (fun v hv => H.grad_zero N hs hNo hn heq (Or.inl hd) hv) huO h0
  have hε : ε = 1 := by
    have h2 := N.unit u huO
    have h3 : ξ u ≠ 0 := by
      intro h3
      rw [h3] at h2
      have h4 : ε = 0 := by simpa using h2.symm
      have h5 := N.epsq
      rw [h4] at h5; simp at h5
    have h4 := hp _ (H.maps hu) _ h3
    rw [h2] at h4
    nlinarith [N.epsq]
  rw [hε, one_mul] at h1
  have h2 : shape g φ ξ u = 0 := selfAdjoint_zero (H.toIsoImm.isymm hu)
    (fun X hX => H.toIsoImm.induced_pos hp hu hX) ((H.gw N hs).self u huO) (h1.trans_le hL)
  refine h0 ?_
  rw [H.sqMean_eq N hs huO, meanCurv, h2]
  simp [tr]

end Local

section Manifold
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {gN : PseudoMetric F N} {φ : M → N} {c L : ℝ}

/-- **Theorem 1.2 for `L ≤ 0`.** A hypersurface of a Riemannian manifold of constant curvature
with `Δ H⃗ = L H⃗`, `L ≤ 0`, is minimal. It need not be connected. -/
theorem ImmersedHypersurface.minimal_of_nonpos (H : ImmersedHypersurface (E := E) gN φ)
    (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c)
    (hR : gN.Riemannian) (heq : MeanEquation (E := E) gN φ L) (hL : L ≤ 0) :
    IsMinimal (E := E) gN φ := fun e he e' he' _ hu =>
  (H.toLocal hN he he').meanVec_zero_of_nonpos hNo hn (hR e' he') (heq e he e' he') hL hu

/-- Biharmonic hypersurfaces of Riemannian manifolds of constant curvature `c ≤ 0` are minimal.
For `c = 0` this is Chen's conjecture for hypersurfaces. -/
theorem ImmersedHypersurface.minimal_of_biharmonic (H : ImmersedHypersurface (E := E) gN φ)
    (hNo : NoMatrixPath) (hn : 2 ≤ finrank ℝ E) (hN : gN.ConstantCurvature c)
    (hR : gN.Riemannian) (hb : IsBiharmonic (E := E) gN φ) (hc : c ≤ 0) :
    IsMinimal (E := E) gN φ :=
  H.minimal_of_nonpos hNo hn hN hR ((H.biharmonic_iff (by omega) hN).1 hb)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc)

end Manifold
end Biharmonic
