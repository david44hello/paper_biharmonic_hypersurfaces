-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
variable {m : ℕ} {U : Set ℂ} {k : ℂ → ℂ} {c L : ℂ} {l a : Fin m → ℂ → ℂ}
  {X : Fin m → Triple} {z : ℂ}

/-- Pairing preserved by the linear equation, including the degenerate case c = 0. -/
def pairing (c : ℂ) (x y : Triple) (z : ℂ) : ℂ :=
  c * x.y z * y.y z + x.t z * y.t z + x.n z * y.n z

theorem pairing_deriv {x y : Triple} (hx : x.Linear c k U) (hy : y.Linear c k U)
    (hz : z ∈ U) : HasDerivAt (pairing c x y) 0 z := by
  have h := ((((hx.dy z hz).const_mul c).mul (hy.dy z hz)).add
    ((hx.dt z hz).mul (hy.dt z hz))).add ((hx.dn z hz).mul (hy.dn z hz))
  convert h using 1 <;> first | rfl | ring

/-- Equation (2.10) is constant on each connected domain of two solutions. -/
theorem pairing_eq {x y : Triple} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hx : x.Linear c k U) (hy : y.Linear c k U) {w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    pairing c x y z = pairing c x y w :=
  hU.is_const_of_deriv_eq_zero hconn
    (fun _ ht => (pairing_deriv hx hy ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (pairing_deriv hx hy ht).deriv) hz hw

def liftTriple (l a y : ℂ → ℂ) : Triple :=
  ⟨y, fun z => -a z * y z, fun z => -l z * y z⟩

theorem Solves.lift (h : Solves m c L k l a U) (i : Fin m) {y : ℂ → ℂ}
    (hy : ∀ z ∈ U, HasDerivAt y (-a i z * y z) z) :
    (liftTriple (l i) (a i) y).Linear c k U := by
  refine ⟨hy, ?_, ?_⟩
  · intro w hw
    convert (h.da i w hw).neg.mul (hy w hw) using 1
    · rfl
    simp only [liftTriple, Pi.neg_apply]
    ring
  · intro w hw
    convert (h.dl i w hw).neg.mul (hy w hw) using 1
    · rfl
    simp only [liftTriple, Pi.neg_apply]
    ring

/-- Passing to the linear variables preserves both equations wherever y is nonzero. -/
theorem Solves.full_lift (h : Solves m c L k l a U) (y : Fin m → ℂ → ℂ)
    (hy : ∀ i z, z ∈ U → HasDerivAt (y i) (-a i z * y i z) z)
    (hne : ∀ i, ∃ z ∈ U, y i z ≠ 0) :
    FullSystem c L k (fun i => liftTriple (l i) (a i) (y i)) U := by
  refine ⟨⟨h.holo, fun i => h.lift i (hy i), hne, ?_⟩, ?_⟩
  · intro w hw hr
    change ∀ i, y i w ≠ 0 at hr
    simp only [liftTriple, mul_div_cancel_right₀ _ (hr _), Finset.sum_neg_distrib, h.trace w hw]
    ring
  · intro w hw hr
    change ∀ i, y i w ≠ 0 at hr
    simp only [liftTriple, mul_pow, neg_sq, mul_div_cancel_right₀ _ (hr _),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (hr _)), Finset.sum_neg_distrib, (h.dd w hw).deriv]
    ring

def Triple.lam (x : Triple) (z : ℂ) : ℂ := -x.n z / x.y z
def Triple.aux (x : Triple) (z : ℂ) : ℂ := -x.t z / x.y z

theorem Triple.Linear.riccati {x : Triple} (h : x.Linear c k U)
    (hz : z ∈ U) (hne : x.y z ≠ 0) :
    HasDerivAt x.lam ((x.lam z - k z) * x.aux z) z ∧
    HasDerivAt x.aux (x.aux z ^ 2 + k z * x.lam z + c) z := by
  constructor
  · convert (h.dn z hz).neg.div (h.dy z hz) hne using 1
    · rfl
    simp only [Triple.lam, Triple.aux, Pi.neg_apply]
    field_simp
    ring
  · convert (h.dt z hz).neg.div (h.dy z hz) hne using 1
    · rfl
    simp only [Triple.lam, Triple.aux, Pi.neg_apply]
    field_simp
    ring

/-- The inverse construction on any open region free of denominator zeros. -/
theorem FullSystem.solves (h : FullSystem c L k X U) (hU : IsOpen U)
    (hr : ∀ w ∈ U, Regular X w) :
    Solves m c L k (fun i => (X i).lam) (fun i => (X i).aux) U := by
  refine ⟨h.holo, fun i w hw => ((h.lin i).riccati hw (hr w hw i)).1,
    fun i w hw => ((h.lin i).riccati hw (hr w hw i)).2, ?_, ?_⟩
  · intro w hw
    simp only [Triple.lam, neg_div, Finset.sum_neg_distrib, ← h.trace w hw (hr w hw)]
    ring
  · intro w hw
    have hd := (h.holo.deriv hU).differentiableAt (hU.mem_nhds hw)
    convert hd.hasDerivAt using 1
    simp only [Triple.aux, Triple.lam, neg_div, div_pow, neg_sq, Finset.sum_neg_distrib]
    linear_combination -(h.second w hw (hr w hw))

end Biharmonic
