-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Geometry.Sphere

@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped ContDiff

/-! # Auxiliary: Remark 2.4, the auxiliary curve in the unit sphere

`c = 1` and real data. `RealTriple` is the linear system (2.7). `SphereFrame` is an orthonormal
frame point, tangent, normal along a curve in the unit sphere `Sph 2` of `ℝ³`. Triples are exactly
the fixed linear forms on the frame (`SphereFrame.triple_iff`), and frames exist near each
parameter value (`exists_spherical_frame`). -/

namespace Biharmonic

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))

/-- Real solutions of `y' = τ`, `τ' = k ν - y`, `ν' = -k τ` on `J`. -/
structure RealTriple (k : ℝ → ℝ) (J : Set ℝ) (y t n : ℝ → ℝ) : Prop where
  dy : ∀ r ∈ J, HasDerivAt y (t r) r
  dt : ∀ r ∈ J, HasDerivAt t (k r * n r - y r) r
  dn : ∀ r ∈ J, HasDerivAt n (-k r * t r) r

/-- A curve `γ` in the unit sphere with orthonormal frame `γ, T, N` of `ℝ³` and with
`γ' = T`, `T' = k N - γ`, `N' = -k T`. So `γ` has unit speed and geodesic curvature `k`. -/
structure SphereFrame (k : ℝ → ℝ) (J : Set ℝ) (γ : ℝ → Sph 2) (T N : ℝ → E3) : Prop where
  γT : ∀ r ∈ J, inner ℝ (γ r : E3) (T r) = 0
  γN : ∀ r ∈ J, inner ℝ (γ r : E3) (N r) = 0
  TN : ∀ r ∈ J, inner ℝ (T r) (N r) = 0
  TT : ∀ r ∈ J, inner ℝ (T r) (T r) = 1
  NN : ∀ r ∈ J, inner ℝ (N r) (N r) = 1
  dγ : ∀ r ∈ J, HasDerivAt (fun r => (γ r : E3)) (T r) r
  dT : ∀ r ∈ J, HasDerivAt T (k r • N r - (γ r : E3)) r
  dN : ∀ r ∈ J, HasDerivAt N (-k r • T r) r

variable {k : ℝ → ℝ} {J : Set ℝ}

theorem sph_inner (p : Sph 2) : inner ℝ (p : E3) (p : E3) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p]; norm_num

/-- The quadratic invariant (2.10) of two real triples. -/
theorem RealTriple.invariant (hJ : IsOpen J) (hc : J.OrdConnected) {y t n y' t' n' : ℝ → ℝ}
    (X : RealTriple k J y t n) (X' : RealTriple k J y' t' n') {r r₀ : ℝ} (hr : r ∈ J)
    (h₀ : r₀ ∈ J) : y r * y' r + t r * t' r + n r * n' r =
      y r₀ * y' r₀ + t r₀ * t' r₀ + n r₀ * n' r₀ := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => y r * y' r + t r * t' r + n r * n' r) 0 r := by
    intro r hr
    refine ((((X.dy r hr).mul (X'.dy r hr)).add ((X.dt r hr).mul (X'.dt r hr))).add
      ((X.dn r hr).mul (X'.dn r hr))).congr_deriv ?_
    ring
  exact hJ.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hr h₀

/-- Local solutions of the linear system, on an interval which does not depend on the initial
values in the unit cube. -/
theorem exists_triple (hJ : IsOpen J) (hk : ContinuousOn k J) {r₀ : ℝ} (h₀ : r₀ ∈ J) :
    ∃ ε > 0, Ioo (r₀ - ε) (r₀ + ε) ⊆ J ∧ ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ 1 →
      ∃ y t n : ℝ → ℝ, RealTriple k (Ioo (r₀ - ε) (r₀ + ε)) y t n ∧
        y r₀ = v.1 ∧ t r₀ = v.2.1 ∧ n r₀ = v.2.2 := by
  set C : ℝ := |k r₀| + 1 with hC
  have hC0 : 0 < C := by positivity
  have hev : ∀ᶠ r in 𝓝 r₀, r ∈ J ∧ |k r| ≤ C := by
    have h1 : ContinuousAt (fun r => |k r|) r₀ := (hk.continuousAt (hJ.mem_nhds h₀)).abs
    have h2 : |k r₀| < C := by rw [hC]; linarith
    filter_upwards [hJ.mem_nhds h₀, h1.eventually_lt_const h2] with r h3 h4 using ⟨h3, h4.le⟩
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set K : ℝ := C + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min (d / 2) (1 / (K * 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hin : ∀ r ∈ Icc (r₀ - ε) (r₀ + ε), r ∈ J ∧ |k r| ≤ C := by
    intro r hr
    refine hball r ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |r - r₀| ≤ ε := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 : ε ≤ d / 2 := min_le_left _ _
    linarith
  refine ⟨ε, hε0, fun r hr => (hin r (Ioo_subset_Icc_self hr)).1, fun v hv => ?_⟩
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r x =>
    (x.2.1, k r * x.2.2 - x.1, -k r * x.2.1)
  have hf : ∀ r ∈ Icc (r₀ - ε) (r₀ + ε), ∀ x, ‖f r x‖ ≤ K * ‖x‖ := by
    intro r hr x
    have hkr := (hin r hr).2
    have a1 : |x.1| ≤ ‖x‖ := norm_fst_le x
    have a2 : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
    have a3 : |x.2.2| ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
    have b3 : |k r| * |x.2.2| ≤ C * ‖x‖ := mul_le_mul hkr a3 (abs_nonneg _) hC0.le
    have b2 : |k r| * |x.2.1| ≤ C * ‖x‖ := mul_le_mul hkr a2 (abs_nonneg _) hC0.le
    have h0 := norm_nonneg x
    have hCx : 0 ≤ C * ‖x‖ := by positivity
    have hKx : K * ‖x‖ = C * ‖x‖ + ‖x‖ := by rw [hK]; ring
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · change |x.2.1| ≤ _; linarith
    · change |k r * x.2.2 - x.1| ≤ _
      have := abs_sub (k r * x.2.2) x.1
      rw [abs_mul] at this
      linarith
    · change |-k r * x.2.1| ≤ _
      rw [abs_mul, abs_neg]
      linarith
  have hsub : ∀ r x z, f r x - f r z = f r (x - z) := by
    intro r x z
    ext <;> simp [f] <;> ring
  have h₀m : r₀ ∈ Icc (r₀ - ε) (r₀ + ε) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof f (tmin := r₀ - ε) (tmax := r₀ + ε) ⟨r₀, h₀m⟩ v 1 0
      ⟨K * 2, by positivity⟩ ⟨K, hK0.le⟩ := by
    refine ⟨fun r hr => ?_, fun x _ => ?_, fun r hr x hx => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x _ z _ => ?_
      rw [dist_eq_norm, dist_eq_norm, hsub]
      exact hf r hr _
    · have h1 : ContinuousOn k (Icc (r₀ - ε) (r₀ + ε)) := hk.mono fun r hr => (hin r hr).1
      exact continuousOn_const.prodMk
        (((h1.mul continuousOn_const).sub continuousOn_const).prodMk
          (h1.neg.mul continuousOn_const))
    · refine (hf r hr x).trans ?_
      have h1 : ‖x - v‖ ≤ 1 := by simpa [dist_eq_norm] using hx
      have h2 : ‖x‖ ≤ 2 := by
        have := norm_add_le (x - v) v
        rw [sub_add_cancel] at this
        linarith
      exact mul_le_mul_of_nonneg_left h2 hK0.le
    · have h1 : max (r₀ + ε - r₀) (r₀ - (r₀ - ε)) = ε := by
        rw [add_sub_cancel_left, sub_sub_cancel, max_self]
      change K * 2 * max (r₀ + ε - r₀) (r₀ - (r₀ - ε)) ≤ (1 : ℝ) - 0
      rw [h1, sub_zero]
      calc K * 2 * ε ≤ K * 2 * (1 / (K * 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 := by field_simp
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd : ∀ r ∈ Ioo (r₀ - ε) (r₀ + ε), HasDerivAt α (f r (α r)) r := fun r hr =>
    (hα r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  refine ⟨fun r => (α r).1, fun r => (α r).2.1, fun r => (α r).2.2,
    ⟨fun r hr => (hd r hr).fst, fun r hr => (hd r hr).snd.fst, fun r hr => (hd r hr).snd.snd⟩,
    ?_, ?_, ?_⟩ <;> simp [hα0]

/-- **Existence of the auxiliary curve.** For continuous `k` there is, near each parameter value,
a curve in the unit sphere with geodesic curvature `k`, with its orthonormal frame. -/
theorem exists_spherical_frame (hJ : IsOpen J) (hk : ContinuousOn k J) {r₀ : ℝ} (h₀ : r₀ ∈ J) :
    ∃ ε > 0, Ioo (r₀ - ε) (r₀ + ε) ⊆ J ∧
      ∃ (γ : ℝ → Sph 2) (T N : ℝ → E3), SphereFrame k (Ioo (r₀ - ε) (r₀ + ε)) γ T N := by
  classical
  obtain ⟨ε, hε, hsub, hex⟩ := exists_triple hJ hk h₀
  refine ⟨ε, hε, hsub, ?_⟩
  set I := Ioo (r₀ - ε) (r₀ + ε) with hI
  have hm : r₀ ∈ I := ⟨by linarith, by linarith⟩
  let v : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  have hv : ∀ j, ‖v j‖ ≤ 1 := by
    intro j; fin_cases j <;> simp [v, Prod.norm_def]
  choose y t n hX hy ht hn using fun j => hex (v j) (hv j)
  -- the matrix with the triples as columns is orthogonal
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun r => Matrix.of ![fun j => y j r, fun j => t j r,
    fun j => n j r]
  have hM : ∀ r ∈ I, (M r).transpose * M r = 1 := by
    intro r hr
    ext i j
    have h1 := (hX i).invariant isOpen_Ioo ordConnected_Ioo (hX j) hr hm
    rw [hy, hy, ht, ht, hn, hn] at h1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change y i r * y j r + t i r * t j r + n i r * n j r = _
    rw [h1]
    fin_cases i <;> fin_cases j <;> simp [v]
  have hM' : ∀ r ∈ I, M r * (M r).transpose = 1 := fun r hr =>
    mul_eq_one_comm.1 (hM r hr)
  have hG : ∀ r ∈ I, ∀ a b : Fin 3, ∑ j, M r a j * M r b j = if a = b then 1 else 0 := by
    intro r hr a b
    have := congrFun (congrFun (hM' r hr) a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  let row : (Fin 3 → ℝ → ℝ) → ℝ → E3 := fun f r => WithLp.toLp 2 fun j => f j r
  have hin : ∀ (f f' : Fin 3 → ℝ → ℝ) (r : ℝ),
      inner ℝ (row f r) (row f' r) = ∑ j, f j r * f' j r := by
    intro f f' r
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by
      change f' j r * f j r = _; ring
  have hrow : ∀ (f f' : Fin 3 → ℝ → ℝ) (r : ℝ), (∀ j, HasDerivAt (f j) (f' j r) r) →
      HasDerivAt (row f) (row f' r) r := by
    intro f f' r h
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_pi.2 h)
  have hyy : ∀ r ∈ I, ‖row y r‖ = 1 := by
    intro r hr
    have h1 : inner ℝ (row y r) (row y r) = 1 := by
      rw [hin]; exact hG r hr 0 0
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (row y r)]
  let γ : ℝ → Sph 2 := fun r => if h : ‖row y r‖ = 1 then ⟨row y r, by simpa using h⟩ else
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hγ : ∀ r ∈ I, (γ r : E3) = row y r := by
    intro r hr; simp only [γ, dite_eq_left (hyy r hr)]
  refine ⟨γ, row t, row n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro r hr
  · rw [hγ r hr, hin]; exact hG r hr 0 1
  · rw [hγ r hr, hin]; exact hG r hr 0 2
  · rw [hin]; exact hG r hr 1 2
  · rw [hin]; exact hG r hr 1 1
  · rw [hin]; exact hG r hr 2 2
  · refine (hrow y t r fun j => (hX j).dy r hr).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hγ x hx
  · rw [hγ r hr]
    exact hrow t (fun j r => k r * n j r - y j r) r fun j => (hX j).dt r hr
  · exact hrow n (fun j r => -k r * t j r) r fun j => (hX j).dn r hr

namespace SphereFrame
variable {γ : ℝ → Sph 2} {T N : ℝ → E3} (S : SphereFrame k J γ T N)
include S

theorem mono {I : Set ℝ} (hI : I ⊆ J) : SphereFrame k I γ T N where
  γT r hr := S.γT r (hI hr)
  γN r hr := S.γN r (hI hr)
  TN r hr := S.TN r (hI hr)
  TT r hr := S.TT r (hI hr)
  NN r hr := S.NN r (hI hr)
  dγ r hr := S.dγ r (hI hr)
  dT r hr := S.dT r (hI hr)
  dN r hr := S.dN r (hI hr)

/-- The frame spans `ℝ³`. -/
theorem expand {r : ℝ} (hr : r ∈ J) (v : E3) :
    v = inner ℝ (γ r : E3) v • (γ r : E3) + inner ℝ (T r) v • T r + inner ℝ (N r) v • N r := by
  have hon : Orthonormal ℝ ![(γ r : E3), T r, N r] := by
    rw [orthonormal_iff_ite]
    have h1 := S.γT r hr
    have h2 := S.γN r hr
    have h3 := S.TN r hr
    have h4 := S.TT r hr
    have h5 := S.NN r hr
    have h6 := sph_inner (γ r)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
      first | assumption | rwa [real_inner_comm]
  let b := (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hb : ⇑b = ![(γ r : E3), T r, N r] := by simp [b]
  have h := b.sum_repr v
  simp only [b.repr_apply_apply, hb, Fin.sum_univ_three] at h
  exact h.symm

/-- Every linear form on `ℝ³` gives a triple by its values on the frame. -/
theorem triple (L : E3 →L[ℝ] ℝ) :
    RealTriple k J (fun r => L (γ r)) (fun r => L (T r)) (fun r => L (N r)) where
  dy r hr := (L.hasFDerivAt.comp_hasDerivAt r (S.dγ r hr))
  dt r hr := (L.hasFDerivAt.comp_hasDerivAt r (S.dT r hr)).congr_deriv (by simp)
  dn r hr := (L.hasFDerivAt.comp_hasDerivAt r (S.dN r hr)).congr_deriv (by simp)

/-- A triple gives a fixed vector of `ℝ³`. -/
theorem constant (hJ : IsOpen J) (hc : J.OrdConnected) {y t n : ℝ → ℝ}
    (X : RealTriple k J y t n) {r r₀ : ℝ} (hr : r ∈ J) (h₀ : r₀ ∈ J) :
    y r • (γ r : E3) + t r • T r + n r • N r =
      y r₀ • (γ r₀ : E3) + t r₀ • T r₀ + n r₀ • N r₀ := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => y r • (γ r : E3) + t r • T r + n r • N r) 0 r := by
    intro r hr
    refine ((((X.dy r hr).smul (S.dγ r hr)).add ((X.dt r hr).smul (S.dT r hr))).add
      ((X.dn r hr).smul (S.dN r hr))).congr_deriv ?_
    module
  exact hJ.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hr h₀

/-- **Linear functions restricted to the curve.** For a triple there is exactly one linear form
`L` on `ℝ³` with `y = L γ`, `τ = L T` and `ν = L N`. -/
theorem existsUnique_form (hJ : IsOpen J) (hc : J.OrdConnected) (hne : J.Nonempty)
    {y t n : ℝ → ℝ} (X : RealTriple k J y t n) :
    ∃! L : E3 →L[ℝ] ℝ, ∀ r ∈ J, y r = L (γ r) ∧ t r = L (T r) ∧ n r = L (N r) := by
  obtain ⟨r₀, h₀⟩ := hne
  refine ⟨innerSL ℝ (y r₀ • (γ r₀ : E3) + t r₀ • T r₀ + n r₀ • N r₀), fun r hr => ?_, ?_⟩
  · rw [← S.constant hJ hc X hr h₀]
    have h1 := S.γT r hr
    have h2 := S.γN r hr
    have h3 := S.TN r hr
    have h1' : inner ℝ (T r) (γ r : E3) = 0 := by rw [real_inner_comm]; exact h1
    have h2' : inner ℝ (N r) (γ r : E3) = 0 := by rw [real_inner_comm]; exact h2
    have h3' : inner ℝ (N r) (T r) = 0 := by rw [real_inner_comm]; exact h3
    simp only [innerSL_apply_apply, inner_add_left, real_inner_smul_left, h1, h2, h3, h1', h2', h3',
      sph_inner, S.TT r hr, S.NN r hr]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro L hL
    ext v
    obtain ⟨a1, a2, a3⟩ := hL r₀ h₀
    conv_lhs => rw [S.expand h₀ v]
    simp only [map_add, map_smul, smul_eq_mul, a1, a2, a3, add_apply, smul_apply,
      innerSL_apply_apply]
    ring

/-- Triples are exactly the restrictions of linear functions. -/
theorem triple_iff (hJ : IsOpen J) (hc : J.OrdConnected) (hne : J.Nonempty) {y t n : ℝ → ℝ} :
    RealTriple k J y t n ↔
      ∃ L : E3 →L[ℝ] ℝ, ∀ r ∈ J, y r = L (γ r) ∧ t r = L (T r) ∧ n r = L (N r) := by
  refine ⟨fun X => (S.existsUnique_form hJ hc hne X).exists, fun ⟨L, hL⟩ => ?_⟩
  have X := S.triple L
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [(hL r hr).2.1]
    refine (X.dy r hr).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hr] with x hx using (hL x hx).1
  · rw [(hL r hr).2.2, (hL r hr).1]
    refine (X.dt r hr).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hr] with x hx using (hL x hx).2.1
  · rw [(hL r hr).2.1]
    refine (X.dn r hr).congr_of_eventuallyEq ?_
    filter_upwards [hJ.mem_nhds hr] with x hx using (hL x hx).2.2

end SphereFrame
end Biharmonic
