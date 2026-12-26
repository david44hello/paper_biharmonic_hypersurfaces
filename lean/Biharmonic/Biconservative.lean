-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Corollaries
public import Biharmonic.RealCharacter

@[expose] public section
noncomputable section
open Set Filter Metric Module Manifold
open scoped Topology ContDiff Matrix.Norms.Operator

/-!
# Finite singularities in Remark 5.2

The tangential equation alone leads to the first-order system. In the Riemannian
case both transverse blocks are symmetric for the induced metric. This gives real
values of the scalar functions at real times, including at repeated eigenvalues.
-/
namespace Biharmonic

theorem SymmetricBlock.real {m : ℕ} (S : Subalgebra ℂ (Block m)) (χ : S →ₐ[ℂ] ℂ)
    {M : Block m} (h : SymmetricBlock M) (hm : M ∈ S) : (χ ⟨M, hm⟩).im = 0 := by
  obtain ⟨T, b, rfl, ha, hs, hy, hp, ht⟩ := h
  exact character_real S χ T hm b ha hs hy hp ht

/-- A holomorphic germ at zero, real at real times, satisfying the first-order
system and the trace constraint, with a finite singular point of its Taylor series. -/
def FiniteSingularity (m : ℕ) (c : ℝ) (k : ℝ → ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ (K : ℂ → ℂ) (l a : Fin m → ℂ → ℂ),
    DifferentiableOn ℂ K (ball 0 r) ∧
    (∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (l i) ((l i z - K z) * a i z) z) ∧
    (∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (a i) (a i z ^ 2 + K z * l i z + c) z) ∧
    (∀ z ∈ ball (0 : ℂ) r, ∑ i, l i z = -3 * K z) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), k t = K t ∧ (K t).im = 0 ∧ ∀ i, (l i t).im = 0 ∧ (a i t).im = 0) ∧
    ∃ R > (0 : ℝ), ∃ (p : ℂ) (g : ℂ → ℂ), ‖p‖ = R ∧ DifferentiableOn ℂ g (ball 0 R) ∧
      K =ᶠ[𝓝 0] g ∧ ¬ ExtendsAt g (ball 0 R) p

variable {m : ℕ} {c : ℝ} {k : ℝ → ℂ} {B W : ℝ → Block m}

theorem trace_triples {r : ℝ} (hr : 0 < r)
    {K : ℂ → ℂ} {l a : Fin m → ℂ → ℂ} (hk : DifferentiableOn ℂ K (ball 0 r))
    (hl : ∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (l i) ((l i z - K z) * a i z) z)
    (ha : ∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (a i) (a i z ^ 2 + K z * l i z + c) z)
    (ht : ∀ z ∈ ball (0 : ℂ) r, ∑ i, l i z = -3 * K z) :
    ∃ X : Fin m → Triple, TraceSystem c K X (ball 0 r) := by
  have hex (i : Fin m) : ∃ y : ℂ → ℂ,
      (∀ w ∈ ball (0 : ℂ) r, HasDerivAt y (-a i w * y w) w) ∧ ∀ w, y w ≠ 0 := by
    have hd : DifferentiableOn ℂ (a i) (ball 0 r) :=
      fun w hw => (ha i w hw).differentiableAt.differentiableWithinAt
    obtain ⟨A, hA⟩ := hd.isExactOn_ball
    refine ⟨fun w => Complex.exp (-A w), ?_, fun _ => Complex.exp_ne_zero _⟩
    intro w hw
    simpa only [Pi.neg_apply, mul_comm] using (hA w hw).neg.cexp
  choose y hy hn using hex
  refine ⟨fun i => liftTriple (l i) (a i) (y i), hk, ?_, fun i =>
    ⟨0, mem_ball_self hr, hn i 0⟩, ?_⟩
  · intro i
    refine ⟨hy i, ?_, ?_⟩
    · intro w hw
      convert (ha i w hw).neg.mul (hy i w hw) using 1
      · rfl
      simp only [liftTriple, Pi.neg_apply]
      ring
    · intro w hw
      convert (hl i w hw).neg.mul (hy i w hw) using 1
      · rfl
      simp only [liftTriple, Pi.neg_apply]
      ring
  · intro w hw _
    simp only [liftTriple, mul_div_cancel_right₀ _ (hn _ _), Finset.sum_neg_distrib, ht w hw]
    ring

theorem finite_singular_of_trace {r : ℝ} (hr : 0 < r)
    {K : ℂ → ℂ} {l a : Fin m → ℂ → ℂ} (hk : DifferentiableOn ℂ K (ball 0 r))
    (hl : ∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (l i) ((l i z - K z) * a i z) z)
    (ha : ∀ i, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (a i) (a i z ^ 2 + K z * l i z + c) z)
    (ht : ∀ z ∈ ball (0 : ℂ) r, ∑ i, l i z = -3 * K z)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), k t = K t ∧ (K t).im = 0 ∧ ∀ i, (l i t).im = 0 ∧ (a i t).im = 0)
    (hd : deriv k 0 ≠ 0) : FiniteSingularity m c k := by
  refine ⟨r, hr, K, l, a, hk, hl, ha, ht, he, ?_⟩
  rcases taylorAlternative K 0 (hk.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)) with
    ⟨g, hg, heq⟩ | ⟨R, p, e, g, hR, he', hz, hg, heq, hs⟩
  · obtain ⟨X, hX⟩ := trace_triples hr hk hl ha ht
    have hc := constant_of_entire_extension hX isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hr) hg heq
    have hk0 : k =ᶠ[𝓝 0] fun _ => g 0 := by
      have h0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto 0
      filter_upwards [he, h0.eventually heq] with t ht ht'
      exact ht.1.trans (ht'.trans (hc t 0))
    exact (hd (hk0.deriv_eq.trans (deriv_const _ _))).elim
  · refine ⟨R, hR, p, g, ?_, hg, heq, hs⟩
    have hp : p = -(e * R) := eq_neg_of_add_eq_zero_left hz.symm
    rw [hp, norm_neg, norm_mul, he', one_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]

theorem TracePath.finite_singularity (h : TracePath m 1 1 c k B W)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), SymmetricBlock (B t) ∧ SymmetricBlock (W t))
    (hd : deriv k 0 ≠ 0) : FiniteSingularity m c k := by
  let S := initialAlgebra B W
  obtain ⟨χ, hχ⟩ := exists_characters S (initialAlgebra_comm h.commute)
  obtain ⟨r, hr, l, a, hl, ha, he⟩ := exists_scalar_solution (blockTrace m) 1 1 c S
    (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)) h.hasDerivAt_blockField χ hχ
  let K := fun z => -(∑ i, l i z) / 3
  have hK : DifferentiableOn ℂ K (ball 0 r) :=
    ((DifferentiableOn.fun_sum fun i _ z hz =>
      (hl i z hz).differentiableAt.differentiableWithinAt).fun_neg).div_const 3
  refine finite_singular_of_trace (c := c) hr hK hl ?_ ?_ ?_ hd
  · intro i z hz
    refine (ha i z hz).congr_deriv ?_
    unfold K
    ring
  · intro z _
    unfold K
    ring
  · filter_upwards [he, hs, h.tr] with t ht ht' ht''
    obtain ⟨x, y, hx, hy, hxy⟩ := ht.2.2.2
    have hl' (i) : (l i t).im = 0 := by
      rw [(hxy i).1]
      exact SymmetricBlock.real S (χ i) (hx ▸ ht'.1 : SymmetricBlock (x : Block m)) x.property
    have ha' (i) : (a i t).im = 0 := by
      rw [(hxy i).2]
      exact SymmetricBlock.real S (χ i) (hy ▸ ht'.2 : SymmetricBlock (y : Block m)) y.property
    refine ⟨?_, ?_, fun i => ⟨hl' i, ha' i⟩⟩
    · unfold K
      have hb : (B t).trace = ∑ i, l i t := ht.1
      rw [← hb, ht'']
      ring
    · simp [K, Complex.im_sum, hl']

end Biharmonic
