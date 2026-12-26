-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.Auxiliary.Frame
public import Biharmonic.Auxiliary.Conformal

@[expose] public section
noncomputable section
open Set Filter Topology Module Manifold
open scoped ContDiff
set_option maxSynthPendingDepth 3

/-! # Auxiliary: Remark 2.4

For `c = 1` and real data, triples `yᵢ, τᵢ, νᵢ` are fixed linear forms on the orthonormal frame
`γ, T, N` of a curve `γ` in the unit sphere with geodesic curvature `k`. Where no `yᵢ` vanishes,
the trace relation (A), `3 k = ∑ νᵢ / yᵢ`, holds if and only if a reparametrization of `γ` is a
geodesic of the metric `(∏ |yᵢ|)^(2/3) g`, where `g` is the round metric. The theorem is
`remark_2_4`, with `remark_2_4_local` for the existence of the frame and `remark_2_4_example` for a
case with `k ≠ 0`. No external inputs. -/

namespace Biharmonic

/-- `s` is a reparametrization of class `C²` from the open interval `I` onto `J`, with
derivative different from zero. -/
structure IsReparam (s : ℝ → ℝ) (I J : Set ℝ) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  bij : BijOn s I J
  smooth : ContDiffOn ℝ 2 s I
  deriv_ne : ∀ r ∈ I, deriv s r ≠ 0

section Calculus
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Set ℝ} {f f' f'' : ℝ → V}

theorem contDiffOn_one_of (hJ : IsOpen J) (h : ∀ r ∈ J, HasDerivAt f (f' r) r)
    (hc : ContinuousOn f' J) : ContDiffOn ℝ 1 f J := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_deriv_of_isOpen hJ]
  refine ⟨fun r hr => (h r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.2 (hc.congr fun r hr => (h r hr).deriv)

theorem contDiffOn_two_of (hJ : IsOpen J) (h : ∀ r ∈ J, HasDerivAt f (f' r) r)
    (h' : ContDiffOn ℝ 1 f' J) : ContDiffOn ℝ 2 f J := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from one_add_one_eq_two.symm,
    contDiffOn_succ_iff_deriv_of_isOpen hJ]
  refine ⟨fun r hr => (h r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact h'.congr fun r hr => (h r hr).deriv

/-- Reparametrization with speed `1 / W`: the inverse function of `∫ W`. -/
theorem exists_reparam (hJ : IsOpen J) (hc : J.OrdConnected) (hne : J.Nonempty) {W : ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W J) (hpos : ∀ r ∈ J, 0 < W r) :
    ∃ (s : ℝ → ℝ) (I : Set ℝ), IsReparam s I J ∧ ∀ r ∈ I, HasDerivAt s (W (s r))⁻¹ r := by
  obtain ⟨r₀, h₀⟩ := hne
  set u : ℝ → ℝ := fun r => ∫ x in r₀..r, W x with hu
  have hcW : ContinuousOn W J := hW.continuousOn
  have hdu : ∀ r ∈ J, HasDerivAt u (W r) r := by
    intro r hr
    refine intervalIntegral.integral_hasDerivAt_right
      ((hcW.mono (hc.uIcc_subset h₀ hr)).intervalIntegrable)
      (hcW.stronglyMeasurableAtFilter hJ r hr) (hcW.continuousAt (hJ.mem_nhds hr))
  have hcu : ContinuousOn u J := fun r hr => (hdu r hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn u J := by
    refine strictMonoOn_of_deriv_pos hc.convex hcu fun r hr => ?_
    rw [hJ.interior_eq] at hr
    rw [(hdu r hr).deriv]; exact hpos r hr
  set s := Function.invFunOn u J with hs
  have hsu : ∀ r ∈ J, s (u r) = r := fun r hr => hmono.injOn.leftInvOn_invFunOn hr
  have hus : ∀ x ∈ u '' J, u (s x) = x := fun x hx => Function.invFunOn_eq hx
  have hsJ : ∀ x ∈ u '' J, s x ∈ J := fun x hx => Function.invFunOn_mem hx
  have hIopen : IsOpen (u '' J) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨r, hr, rfl⟩
    have h1 : HasStrictDerivAt u (W r) r := by
      refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (f' := W) ?_ (hcW.continuousAt (hJ.mem_nhds hr))
      filter_upwards [hJ.mem_nhds hr] with x hx using hdu x hx
    rw [← h1.map_nhds_eq (hpos r hr).ne']
    exact image_mem_map (hJ.mem_nhds hr)
  have himg : s '' (u '' J) = J := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hsJ x hx
    · intro hr; exact ⟨u r, mem_image_of_mem u hr, hsu r hr⟩
  have hsmono : StrictMonoOn s (u '' J) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hsu a ha, hsu b hb]
    exact (hmono.lt_iff_lt ha hb).1 hab
  have hds : ∀ x ∈ u '' J, HasDerivAt s (W (s x))⁻¹ x := by
    intro x hx
    have hcs : ContinuousAt s x := hsmono.continuousAt_of_image_mem_nhds (hIopen.mem_nhds hx)
      (by rw [himg]; exact hJ.mem_nhds (hsJ x hx))
    refine HasDerivAt.of_local_left_inverse hcs (hdu _ (hsJ x hx)) (hpos _ (hsJ x hx)).ne' ?_
    filter_upwards [hIopen.mem_nhds hx] with z hz using hus z hz
  have hs1 : ContDiffOn ℝ 1 s (u '' J) := by
    refine contDiffOn_one_of hIopen hds ?_
    have h1 : ContinuousOn s (u '' J) := fun x hx => (hds x hx).continuousAt.continuousWithinAt
    exact (hcW.comp h1 fun x hx => hsJ x hx).inv₀ fun x hx => (hpos _ (hsJ x hx)).ne'
  refine ⟨s, u '' J, ⟨hIopen, ?_, ?_, ?_, ?_⟩, hds⟩
  · exact (hc.isPreconnected.image u hcu).ordConnected
  · exact ⟨fun x hx => hsJ x hx, hsmono.injOn, himg.ge⟩
  · exact contDiffOn_two_of hIopen hds
      ((hW.comp hs1 fun x hx => hsJ x hx).inv fun x hx => (hpos _ (hsJ x hx)).ne')
  · intro x hx
    rw [(hds x hx).deriv]
    exact inv_ne_zero (hpos _ (hsJ x hx)).ne'

end Calculus

namespace SphereFrame
variable {m : ℕ} {k : ℝ → ℝ} {J : Set ℝ} {γ : ℝ → Sph 2} {T N : ℝ → E3}
  {L : Fin m → E3 →L[ℝ] ℝ} (S : SphereFrame k J γ T N)
include S

/-- `k` is the geodesic curvature of `γ` for the round metric: the covariant derivative of the
velocity is `k N`. -/
theorem round_curvature (hJ : IsOpen J)
    {e : OpenPartialHomeomorph (Sph 2) (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2)) {r : ℝ} (hr : r ∈ J)
    (hs : γ r ∈ e.source) :
    fderiv ℝ (((↑) : Sph 2 → E3) ∘ e.symm) ((e ∘ γ) r)
      (covAlong ((roundMetric 2).coord e) (e ∘ γ) (deriv (e ∘ γ)) r 1) = k r • N r := by
  have hσ : ∀ᶠ x in 𝓝 r, HasDerivAt (fun x => (γ x : E3)) (T x) x := by
    filter_upwards [hJ.mem_nhds hr] with x hx using S.dγ x hx
  obtain ⟨h1, c', c'', h2, h3⟩ := chart_curve he hσ (S.dT r hr) hs
  have ht : (e ∘ γ) r ∈ e.target := e.map_source hs
  have hb : e.symm ((e ∘ γ) r) = γ r := e.left_inv hs
  have key := conf_accel (G := (roundMetric 2).coord e) (w := fun _ => (1 : ℝ))
    (sph_patch he).toIsoImm (fun v => (one_smul ℝ _).symm) ht (differentiableAt_const _)
    one_ne_zero h2 h3 hσ (S.dT r hr) h1
  set A := covAlong ((roundMetric 2).coord e) (e ∘ γ) (deriv (e ∘ γ)) r 1
  set D := fderiv ℝ (((↑) : Sph 2 → E3) ∘ e.symm) ((e ∘ γ) r) with hD
  have horth : ∀ Z, inner ℝ (γ r : E3) (D Z) = 0 := fun Z => by
    have := (tangent_surj he ht _).1 ⟨Z, rfl⟩
    rwa [hb] at this
  have h4 : ∀ Z, inner ℝ (D A - k r • N r) (D Z) = 0 := by
    intro Z
    have h5 := key Z
    have h6 : (roundMetric 2).coord e ((e ∘ γ) r) A Z = inner ℝ (D A) (D Z) := by
      change induced (flat E3) _ _ A Z = _
      rw [induced_apply, flat_apply]
    rw [h6, fderiv_fun_const] at h5
    simp only [zero_apply, inner_sub_left, horth] at h5
    rw [inner_sub_left, h5]; ring
  obtain ⟨Z, hZ⟩ := (tangent_surj he ht (D A - k r • N r)).2 (by
    rw [hb, inner_sub_right, horth, real_inner_smul_right, S.γN r hr]; simp)
  have h7 := h4 Z
  rw [← hD] at hZ
  rw [hZ, inner_self_eq_zero, sub_eq_zero] at h7
  exact h7

/-- The geodesic equation of the conformal metric for a reparametrization `γ ∘ s`, split into its
tangential and its normal part. -/
theorem geodesic_iff (hJ : IsOpen J) (hk : ContinuousOn k J) (hL : ∀ r ∈ J, γ r ∈ offLines L)
    {s : ℝ → ℝ} {I : Set ℝ} (hs : IsReparam s I J) :
    (conformalMetric L).IsGeodesicOn (γ ∘ s) I ↔ ∀ r ∈ I,
      deriv (deriv s) r + 1 / 3 * deriv s r ^ 2 * ∑ i, L i (T (s r)) / L i (γ (s r)) = 0 ∧
      3 * k (s r) = ∑ i, L i (N (s r)) / L i (γ (s r)) := by
  have hds : ∀ r ∈ I, HasDerivAt s (deriv s r) r := fun r hr =>
    ((hs.smooth.contDiffAt (hs.isOpen.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hs1 : ContDiffOn ℝ 1 (deriv s) I := by
    have h := hs.smooth
    rw [show (2 : ℕ∞ω) = 1 + 1 from one_add_one_eq_two.symm,
      contDiffOn_succ_iff_deriv_of_isOpen hs.isOpen] at h
    exact h.2.2
  have hdds : ∀ r ∈ I, HasDerivAt (deriv s) (deriv (deriv s) r) r := fun r hr =>
    ((hs1.contDiffAt (hs.isOpen.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hsJ : ∀ r ∈ I, s r ∈ J := fun r hr => hs.bij.mapsTo hr
  have hσ : ∀ r ∈ I, HasDerivAt (fun x => ((γ ∘ s) x : E3)) (deriv s r • T (s r)) r :=
    fun r hr => (S.dγ _ (hsJ r hr)).scomp r (hds r hr)
  have hσ' : ∀ r ∈ I, HasDerivAt (fun x => deriv s x • T (s x))
      (deriv s r • (deriv s r • (k (s r) • N (s r) - (γ (s r) : E3))) +
        deriv (deriv s) r • T (s r)) r :=
    fun r hr => (hdds r hr).smul ((S.dT _ (hsJ r hr)).scomp r (hds r hr))
  -- the curve is of class `C²`
  have hTc : ContDiffOn ℝ 1 T J := by
    refine contDiffOn_one_of hJ S.dT ?_
    exact (hk.smul fun r hr => (S.dN r hr).continuousAt.continuousWithinAt).sub
      fun r hr => (S.dγ r hr).continuousAt.continuousWithinAt
  have hγc : ContDiffOn ℝ 2 (fun r => (γ r : E3)) J := contDiffOn_two_of hJ S.dγ hTc
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 2 (γ ∘ s) I := fun r hr =>
    (sph_contMDiffAt (((hγc.comp hs.smooth hs.bij.mapsTo) r hr).contDiffAt
      (hs.isOpen.mem_nhds hr))).contMDiffWithinAt
  -- the vector equation in the frame
  have hvec : ∀ r ∈ I, (∀ u : E3, inner ℝ ((γ ∘ s) r : E3) u = 0 →
      weight L ((γ ∘ s) r) * inner ℝ (deriv s r • (deriv s r • (k (s r) • N (s r) -
        (γ (s r) : E3))) + deriv (deriv s) r • T (s r)) u +
      fderiv ℝ (weight L) ((γ ∘ s) r) (deriv s r • T (s r)) * inner ℝ (deriv s r • T (s r)) u -
      1 / 2 * inner ℝ (deriv s r • T (s r)) (deriv s r • T (s r)) *
        fderiv ℝ (weight L) ((γ ∘ s) r) u = 0) ↔
      deriv (deriv s) r + 1 / 3 * deriv s r ^ 2 * ∑ i, L i (T (s r)) / L i (γ (s r)) = 0 ∧
      3 * k (s r) = ∑ i, L i (N (s r)) / L i (γ (s r)) := by
    intro r hr
    have hq := hsJ r hr
    have hw := (weight_pos (hL _ hq)).ne'
    have hs0 := hs.deriv_ne r hr
    have h1 := S.γT _ hq
    have h2 := S.γN _ hq
    have h3 := S.TN _ hq
    have h3' : inner ℝ (N (s r)) (T (s r)) = 0 := by rw [real_inner_comm]; exact h3
    have h4 := S.TT _ hq
    have h5 := S.NN _ hq
    have dT := weight_fderiv (hL _ hq) (T (s r))
    have dN := weight_fderiv (hL _ hq) (N (s r))
    simp only [Function.comp_apply, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, map_smul, smul_eq_mul, h4]
    constructor
    · intro h
      have e1 := h _ h1
      have e2 := h _ h2
      rw [h1, h3', h4, dT] at e1
      rw [h2, h3, h5, dT, dN] at e2
      constructor
      · refine (mul_eq_zero.1 (?_ : weight L (γ (s r)) * _ = 0)).resolve_left hw
        linear_combination e1
      · have e3 : weight L (γ (s r)) * deriv s r ^ 2 *
            (3 * k (s r) - ∑ i, L i (N (s r)) / L i (γ (s r))) = 0 := by
          linear_combination 3 * e2
        exact sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left (mul_ne_zero hw (pow_ne_zero 2 hs0)))
    · rintro ⟨e1, e2⟩ u hu
      have hu' := S.expand hq u
      rw [hu, zero_smul, zero_add] at hu'
      have h6 : fderiv ℝ (weight L) (γ (s r)) u =
          inner ℝ (T (s r)) u * fderiv ℝ (weight L) (γ (s r)) (T (s r)) +
          inner ℝ (N (s r)) u * fderiv ℝ (weight L) (γ (s r)) (N (s r)) := by
        conv_lhs => rw [hu']
        simp only [map_add, map_smul, smul_eq_mul]
      rw [h6, hu, dT, dN]
      linear_combination weight L (γ (s r)) * inner ℝ (T (s r)) u * e1 +
        1 / 3 * weight L (γ (s r)) * deriv s r ^ 2 * inner ℝ (N (s r)) u * e2
  have hcov : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) (Sph 2), ∀ r ∈ I, (γ ∘ s) r ∈ e.source →
      (covAlong ((conformalMetric L).coord e) (e ∘ (γ ∘ s)) (deriv (e ∘ (γ ∘ s))) r 1 = 0 ↔
      deriv (deriv s) r + 1 / 3 * deriv s r ^ 2 * ∑ i, L i (T (s r)) / L i (γ (s r)) = 0 ∧
      3 * k (s r) = ∑ i, L i (N (s r)) / L i (γ (s r))) := by
    intro e he r hr hsrc
    refine (cov_eq_zero_iff he ?_ (hσ' r hr) hsrc (hL _ (hsJ r hr))).trans (hvec r hr)
    filter_upwards [hs.isOpen.mem_nhds hr] with x hx using hσ x hx
  constructor
  · intro G r hr
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) ((γ ∘ s) r)
    have hsrc := mem_chart_source (EuclideanSpace ℝ (Fin 2)) ((γ ∘ s) r)
    exact (hcov _ he r hr hsrc).1 (G.cov _ he r hr hsrc)
  · intro h
    exact ⟨fun r hr => hL _ (hsJ r hr), hsm, fun e he r hr hsrc =>
      (hcov e he r hr hsrc).2 (h r hr)⟩

/-- **Remark 2.4 for linear forms.** The trace relation (A) along `γ` holds if and only if a
reparametrization of `γ` is a geodesic of the metric `(∏ |Lᵢ|)^(2/3) g`. -/
theorem trace_iff_geodesic (hJ : IsOpen J) (hc : J.OrdConnected) (hne : J.Nonempty)
    (hk : ContinuousOn k J) (hL : ∀ r ∈ J, γ r ∈ offLines L) :
    (∀ r ∈ J, 3 * k r = ∑ i, L i (N r) / L i (γ r)) ↔
      ∃ (s : ℝ → ℝ) (I : Set ℝ), IsReparam s I J ∧
        (conformalMetric L).IsGeodesicOn (γ ∘ s) I := by
  constructor
  · intro hA
    -- the speed is the square root of the conformal factor
    let W : ℝ → ℝ := fun r => Real.exp (1 / 3 * ∑ i, Real.log (L i (γ r)))
    have hdW : ∀ r ∈ J, HasDerivAt W (W r * (1 / 3 * ∑ i, L i (T r) / L i (γ r))) r := by
      intro r hr
      exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((L i).hasFDerivAt.comp_hasDerivAt r (S.dγ r hr)).log (hL r hr i)).const_mul
          (1 / 3 : ℝ)).exp
    have hcW : ContinuousOn W J := fun r hr => (hdW r hr).continuousAt.continuousWithinAt
    have hW : ContDiffOn ℝ 1 W J := by
      refine contDiffOn_one_of hJ hdW (hcW.mul (continuousOn_const.mul ?_))
      refine continuousOn_finsetSum _ fun i _ => ContinuousOn.div ?_ ?_ fun r hr => hL r hr i
      · exact (L i).continuous.comp_continuousOn
          fun r hr => (S.dT r hr).continuousAt.continuousWithinAt
      · exact (L i).continuous.comp_continuousOn
          fun r hr => (S.dγ r hr).continuousAt.continuousWithinAt
    obtain ⟨s, I, hs, hds⟩ := exists_reparam hJ hc hne hW fun r _ => Real.exp_pos _
    refine ⟨s, I, hs, (S.geodesic_iff hJ hk hL hs).2 fun r hr => ⟨?_, hA _ (hs.bij.mapsTo hr)⟩⟩
    have hW0 : W (s r) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : deriv s =ᶠ[𝓝 r] fun x => (W (s x))⁻¹ := by
      filter_upwards [hs.isOpen.mem_nhds hr] with x hx using (hds x hx).deriv
    have h2 := ((hdW _ (hs.bij.mapsTo hr)).comp r (hds r hr)).inv hW0
    have h3 : deriv (deriv s) r = _ := h1.deriv_eq.trans h2.deriv
    rw [h3, h1.self_of_nhds]
    simp only [Function.comp_apply]
    field_simp
    ring
  · rintro ⟨s, I, hs, hg⟩ r hr
    obtain ⟨x, hx, rfl⟩ := hs.bij.surjOn hr
    exact ((S.geodesic_iff hJ hk hL hs).1 hg x hx).2

end SphereFrame

variable {m : ℕ} {k : ℝ → ℝ} {J : Set ℝ}

/-- **Remark 2.4.** Let `c = 1`, let `k` be a continuous real function on the open interval `J`,
and let `(yᵢ, τᵢ, νᵢ)` be real triples without zeros of `yᵢ`. Let `γ` be a curve in the unit sphere
with frame `γ, T, N` and geodesic curvature `k`. Then there are unique linear forms `Lᵢ` on `ℝ³`
with `yᵢ = Lᵢ γ`, `τᵢ = Lᵢ T`, `νᵢ = Lᵢ N`. The trace relation (A) holds on the nonempty open interval `J` if and only if
`γ` is, up to parametrization, a geodesic for the metric `(∏ |Lᵢ|)^(2/3) g` on the part of the
sphere where no `Lᵢ` vanishes. -/
theorem remark_2_4 (hJ : IsOpen J) (hc : J.OrdConnected) (hne : J.Nonempty)
    (hk : ContinuousOn k J) {y t n : Fin m → ℝ → ℝ}
    (X : ∀ i, RealTriple k J (y i) (t i) (n i)) (hy : ∀ i, ∀ r ∈ J, y i r ≠ 0)
    {γ : ℝ → Sph 2} {T N : ℝ → E3} (S : SphereFrame k J γ T N) :
    ∃ L : Fin m → E3 →L[ℝ] ℝ,
      (∀ i, ∀ r ∈ J, y i r = L i (γ r) ∧ t i r = L i (T r) ∧ n i r = L i (N r)) ∧
      (∀ L' : Fin m → E3 →L[ℝ] ℝ, (∀ i, ∀ r ∈ J,
        y i r = L' i (γ r) ∧ t i r = L' i (T r) ∧ n i r = L' i (N r)) → L' = L) ∧
      ((∀ r ∈ J, 3 * k r = ∑ i, n i r / y i r) ↔
        ∃ (s : ℝ → ℝ) (I : Set ℝ), IsReparam s I J ∧
          (conformalMetric L).IsGeodesicOn (γ ∘ s) I) := by
  choose L hL huniq using fun i => S.existsUnique_form hJ hc hne (X i)
  refine ⟨L, hL, fun L' h' => funext fun i => huniq i (L' i) (h' i), ?_⟩
  have hoff : ∀ r ∈ J, γ r ∈ offLines L := fun r hr i => by
    rw [← (hL i r hr).1]; exact hy i r hr
  rw [← S.trace_iff_geodesic hJ hc hne hk hoff]
  refine forall₂_congr fun r hr => ?_
  rw [Finset.sum_congr rfl fun i _ => by rw [(hL i r hr).1, (hL i r hr).2.2]]

/-- **Remark 2.4 near a point.** For continuous curvature, the curve and frame exist locally
at each interior point where all denominators are nonzero. -/
theorem remark_2_4_local (hJ : IsOpen J) (hk : ContinuousOn k J) {y t n : Fin m → ℝ → ℝ}
    (X : ∀ i, RealTriple k J (y i) (t i) (n i)) {r₀ : ℝ} (h₀ : r₀ ∈ J)
    (hy : ∀ i, y i r₀ ≠ 0) :
    ∃ ε > 0, Ioo (r₀ - ε) (r₀ + ε) ⊆ J ∧ ∃ (γ : ℝ → Sph 2) (T N : ℝ → E3)
      (L : Fin m → E3 →L[ℝ] ℝ), SphereFrame k (Ioo (r₀ - ε) (r₀ + ε)) γ T N ∧
      (∀ i, ∀ r ∈ Ioo (r₀ - ε) (r₀ + ε),
        y i r ≠ 0 ∧ y i r = L i (γ r) ∧ t i r = L i (T r) ∧ n i r = L i (N r)) ∧
      ((∀ r ∈ Ioo (r₀ - ε) (r₀ + ε), 3 * k r = ∑ i, n i r / y i r) ↔
        ∃ (s : ℝ → ℝ) (I : Set ℝ), IsReparam s I (Ioo (r₀ - ε) (r₀ + ε)) ∧
          (conformalMetric L).IsGeodesicOn (γ ∘ s) I) := by
  obtain ⟨d, hd, hdJ, γ, T, N, S⟩ := exists_spherical_frame hJ hk h₀
  have hev : ∀ᶠ r in 𝓝 r₀, ∀ i, y i r ≠ 0 :=
    eventually_all.2 fun i => ((X i).dy r₀ h₀).continuousAt.eventually_ne (hy i)
  obtain ⟨d', hd', hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsub : Ioo (r₀ - min d d') (r₀ + min d d') ⊆ Ioo (r₀ - d) (r₀ + d) := fun r hr =>
    ⟨by linarith [hr.1, min_le_left d d'], by linarith [hr.2, min_le_left d d']⟩
  have hsub' : ∀ r ∈ Ioo (r₀ - min d d') (r₀ + min d d'), ∀ i, y i r ≠ 0 := fun r hr =>
    hball r (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1, min_le_right d d'], by linarith [hr.2, min_le_right d d']⟩)
  have hε : 0 < min d d' := lt_min hd hd'
  have hJ' := hsub.trans hdJ
  obtain ⟨L, h1, -, h2⟩ := remark_2_4 isOpen_Ioo ordConnected_Ioo ⟨r₀, by simpa using hε⟩
    (hk.mono hJ') (fun i => ⟨fun r hr => (X i).dy r (hJ' hr), fun r hr => (X i).dt r (hJ' hr),
      fun r hr => (X i).dn r (hJ' hr)⟩) (fun i r hr => hsub' r hr i) (S.mono hsub)
  exact ⟨_, hε, hJ', γ, T, N, L, S.mono hsub, fun i r hr => ⟨hsub' r hr i, h1 i r hr⟩, h2⟩

/-- **Example with nonzero curvature.** For one triple, the constant solution `y = 1`, `τ = 0`,
`ν = √3` with `k = 1 / √3` satisfies the trace relation. The curve is an arc of the circle `L = 1`
on the unit sphere. Its curvature `k` is not zero, so it is not a great circle, but it is a geodesic
of the metric `|L|^(2/3) g`. -/
theorem remark_2_4_example : ∃ ε > 0, ∃ (γ : ℝ → Sph 2) (T N : ℝ → E3)
    (L : Fin 1 → E3 →L[ℝ] ℝ) (s : ℝ → ℝ) (I : Set ℝ),
    SphereFrame (fun _ => 1 / √3) (Ioo (0 - ε) (0 + ε)) γ T N ∧
    (∀ r ∈ Ioo (0 - ε) (0 + ε), L 0 (γ r) = 1) ∧ IsReparam s I (Ioo (0 - ε) (0 + ε)) ∧
    (conformalMetric L).IsGeodesicOn (γ ∘ s) I := by
  have h3 : √3 ≠ 0 := by positivity
  have X : RealTriple (fun _ => 1 / √3) univ (fun _ => 1) (fun _ => 0) (fun _ => √3) :=
    ⟨fun r _ => hasDerivAt_const r 1,
      fun r _ => (hasDerivAt_const r 0).congr_deriv (by field_simp; ring),
      fun r _ => (hasDerivAt_const r √3).congr_deriv (by ring)⟩
  obtain ⟨ε, hε, -, γ, T, N, L, S, hL, h⟩ := remark_2_4_local (m := 1) isOpen_univ
    continuousOn_const (fun _ => X) (mem_univ 0) (fun _ => one_ne_zero)
  obtain ⟨s, I, hs, hg⟩ := h.1 fun r _ => by
    rw [Fin.sum_univ_one, mul_one_div, div_one, div_eq_iff h3, Real.mul_self_sqrt (by norm_num)]
  exact ⟨ε, hε, γ, T, N, L, s, I, S, fun r hr => (hL 0 r hr).2.1.symm, hs, hg⟩

end Biharmonic
