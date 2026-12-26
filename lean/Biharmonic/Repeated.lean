-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic

private theorem repeated_elimination (n q d c L : ℂ) (hq : q * n = 3) (hd : d = 1 + n/3)
    {k a : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hk : ∀ x ∈ U, HasDerivAt k (d * k x * a x) x)
    (ha : ∀ x ∈ U, HasDerivAt a (a x ^ 2 - q * k x ^ 2 + c) x)
    (he : ∀ x ∈ U, HasDerivAt (deriv k)
      (deriv k x * (n * a x) + k x * ((1 + n * q ^ 2) * k x ^ 2 - L)) x)
    (hn : 0 < n.re) {z : ℂ} (hz : z ∈ U) : deriv k z = 0 := by
  let A := d * (d + 1 - n)
  let B := d * q + 1 + n * q ^ 2
  have dd : ∀ x ∈ U, deriv k x = d * k x * a x := fun x hx => (hk x hx).deriv
  have eq1 : ∀ x ∈ U, k x ≠ 0 →
      A * a x ^ 2 - B * k x ^ 2 + (d * c + L) = 0 := by
    intro x hx hne
    have hlocal : deriv k =ᶠ[𝓝 x] fun y => d * k y * a y :=
      (ho.eventually_mem hx).mono dd
    have hh := (((hk x hx).const_mul d).mul (ha x hx)).congr_of_eventuallyEq hlocal
    have hu := hh.unique (he x hx)
    rw [dd x hx] at hu
    apply mul_left_cancel₀ hne
    dsimp [A, B]
    linear_combination hu
  have eq2 : ∀ x ∈ U, deriv k x ≠ 0 →
      (A*q + (d - 1)*B) * k x ^ 2 = A*c - d*c - L := by
    intro x hx hnx
    have hprod : d * k x * a x ≠ 0 := (dd x hx) ▸ hnx
    have hxk : k x ≠ 0 := by intro hh; simp [hh] at hprod
    have hxa : a x ≠ 0 := by intro hh; simp [hh] at hprod
    have hv : (fun y => A * a y ^ 2 - B * k y ^ 2 + (d * c + L)) =ᶠ[𝓝 x]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [ho.eventually_mem hx, (hk x hx).continuousAt.eventually_ne hxk]
        with y hy hny using eq1 y hy hny
    have hdiff := ((((ha x hx).pow 2).const_mul A).sub
      (((hk x hx).pow 2).const_mul B)).add_const (d*c + L)
    have hu := hdiff.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hv)
    have hother : A * (a x ^ 2 - q * k x ^ 2 + c) - B*d*k x ^ 2 = 0 := by
      apply mul_left_cancel₀ (show 2 * a x ≠ 0 from mul_ne_zero (by norm_num) hxa)
      linear_combination hu
    linear_combination eq1 x hx hxk - hother
  have hcoef : A*q + (d - 1)*B ≠ 0 := by
    have ht : (A*q + (d - 1)*B)*n = 6 + 4*n := by
      dsimp [A, B]
      rw [hd]
      linear_combination (2 + n ^ 2 * q / 3 + 4*n/3 - n^2/9) * hq
    intro h
    rw [h, zero_mul] at ht
    have hr := congrArg Complex.re ht
    norm_num [Complex.mul_re] at hr
    linarith
  by_contra hnd
  have hv : (fun x => (A*q + (d - 1)*B) * k x ^ 2) =ᶠ[𝓝 z]
      (fun _ => A*c - d*c - L) := by
    filter_upwards [ho.eventually_mem hz, (he z hz).continuousAt.eventually_ne hnd]
      with x hx hxne using eq2 x hx hxne
  have hu := (((hk z hz).differentiableAt.hasDerivAt.pow 2).const_mul
    (A*q + (d - 1)*B)).unique ((hasDerivAt_const z (A*c - d*c - L)).congr_of_eventuallyEq hv)
  have hkz : k z ≠ 0 := by
    intro h0
    exact hnd (by rw [dd z hz, h0]; ring)
  simp [hcoef, hkz, hnd] at hu

/-- Theorem 2.3 when the transverse principal curvature functions all coincide. -/
theorem Solves.repeated {m : ℕ} (hm : 1 ≤ m) {c L : ℂ} {k : ℂ → ℂ}
    {l a : Fin m → ℂ → ℂ} {U : Set ℂ} (h : Solves m c L k l a U)
    (ho : IsOpen U) (heq : ∀ i j x, x ∈ U → l i x = l j x) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ w in 𝓝 z, k w = k z := by
  let i : Fin m := ⟨0, hm⟩
  let n : ℂ := m
  let q := 3 / n
  let d := 1 + n / 3
  have n0 : n ≠ 0 := by simpa [n] using (show m ≠ 0 by omega)
  have qn : q * n = 3 := div_mul_cancel₀ _ n0
  have hl : ∀ j x, x ∈ U → l j x = -q * k x := by
    intro j x hx
    have hh := h.trace x hx
    simp only [heq _ j x hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    apply mul_left_cancel₀ n0
    change n * l j x = -3 * k x at hh
    linear_combination hh + k x * qn
  have hk : ∀ j x, x ∈ U → HasDerivAt k (d * k x * a j x) x := by
    intro j x hx
    have h1 := (h.holo.differentiableAt (ho.mem_nhds hx)).hasDerivAt
    have h2 : l j =ᶠ[𝓝 x] fun y => -q * k y := (ho.eventually_mem hx).mono (hl j)
    have he := (h.dl j x hx).unique ((h1.const_mul (-q)).congr_of_eventuallyEq h2)
    rw [hl j x hx] at he
    suffices deriv k x = d * k x * a j x by rwa [← this]
    dsimp [d]
    linear_combination n/3 * he + (k x * a j x - deriv k x)/3 * qn
  have ha : ∀ x ∈ U, HasDerivAt (a i) (a i x ^ 2 - q * k x ^ 2 + c) x := by
    intro x hx
    convert h.da i x hx using 1
    rw [hl i x hx]
    ring
  have he : ∀ x ∈ U, HasDerivAt (deriv k)
      (deriv k x * (n * a i x) + k x * ((1 + n * q ^ 2) * k x ^ 2 - L)) x := by
    intro x hx
    have hsum : deriv k x * (∑ j, a j x) = deriv k x * (n * a i x) := by
      by_cases h0 : deriv k x = 0
      · simp [h0]
      have hne : d * k x ≠ 0 := fun hdk => h0 (by rw [(hk i x hx).deriv, hdk, zero_mul])
      have heqa (j : Fin m) : a j x = a i x :=
        mul_left_cancel₀ hne ((hk j x hx).unique (hk i x hx))
      simp [heqa, n]
    convert h.dd x hx using 1
    rw [hsum]
    simp only [fun j => hl j x hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, n]
    ring
  have hd := fun {x : ℂ} (hx : x ∈ U) =>
    repeated_elimination n q d c L qn rfl ho (hk i) ha he
      (by simpa [n] using (show 0 < m by omega)) hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (h.holo.mono hsub) (fun _ hmem => hd (hsub hmem)) hw (Metric.mem_ball_self hr)

/-- The one-index case of Theorem 2.3. -/
theorem Solves.one {c L : ℂ} {k : ℂ → ℂ} {l a : Fin 1 → ℂ → ℂ} {U : Set ℂ}
    (h : Solves 1 c L k l a U) (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ w in 𝓝 z, k w = k z :=
  h.repeated le_rfl ho (fun i j _ _ => by rw [Subsingleton.elim i j]) hz

end Biharmonic
