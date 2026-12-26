-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Germs
public import Biharmonic.QuotientField
public import Biharmonic.Linear
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
namespace Mero
variable {z : ℂ} {m : ℕ}

theorem diff {f : ℂ → ℂ} (hf : MeromorphicAt f z) :
    derivative z (germ f hf) = germ (deriv f) hf.deriv := d_eq hf

theorem sum (f : Fin m → ℂ → ℂ) (hf : ∀ i, MeromorphicAt (f i) z) :
    (∑ i, germ (f i) (hf i)) =
    germ (fun w => ∑ i, f i w) (MeromorphicAt.fun_sum (G := f) fun i _ => hf i) := by
  apply (ringAt z).subtype.injective
  rw [map_sum]
  change (∑ i, Germ.coeRingHom (𝓝[≠] z) (f i)) = Germ.coeRingHom (𝓝[≠] z) (fun w => ∑ i, f i w)
  rw [← map_sum]
  congr 1
  funext w
  rw [Finset.sum_apply]

theorem sq (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
    germ f hf ^ 2 = germ (fun w => f w ^ 2) (hf.pow 2) := by
  rw [pow_two]
  change germ (f * f) (hf.mul hf) = _
  apply eq_iff.mpr
  simp only [pow_two]
  exact Filter.EventuallyEq.rfl

theorem germ_ne_zero {f : ℂ → ℂ} (hf : MeromorphicAt f z) (hc : ContinuousAt f z)
    (hn : f z ≠ 0) : germ f hf ≠ 0 := by
  intro he
  change germ f hf = germ (fun _ => 0) analyticAt_const.meromorphicAt at he
  obtain ⟨w, hw, hw'⟩ := ((eq_iff.mp he).and
    ((hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds)).exists
  exact hw' hw

end Mero

open Mero
variable {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {l a : Fin m → ℂ → ℂ}
    {z : ℂ} {U : Set ℂ}

theorem Solves.germ_system (s : Solves m 0 0 k l a U) (ho : IsOpen U) (hz : z ∈ U)
    (ha : ∀ i, MeromorphicAt (a i) z) (hl : ∀ i, MeromorphicAt (l i) z)
    (hk : MeromorphicAt k z) :
    Homogeneous (derivative z) (fun i => germ (a i) (ha i)) (fun i => germ (l i) (hl i))
      (germ k hk) := by
  have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ U := (ho.eventually_mem hz).filter_mono nhdsWithin_le_nhds
  constructor
  · intro i
    rw [diff, Mero.sq]
    change _ = germ ((fun w => a i w ^ 2) + k * l i) ((ha i).pow 2 |>.add (hk.mul (hl i)))
    apply eq_iff.mpr
    filter_upwards [hev] with w hw
    simpa using (s.da i w hw).deriv
  · intro i
    rw [diff]
    change _ = germ ((l i - k) * a i) (((hl i).sub hk).mul (ha i))
    apply eq_iff.mpr
    filter_upwards [hev] with w hw using (s.dl i w hw).deriv
  · rw [Mero.sum]
    have h3 : (-3 : Local z) = germ (fun _ => -3) analyticAt_const.meromorphicAt := by
      change (-3 : Local z) = constants z (-3)
      rw [map_neg, map_ofNat]
    rw [h3]
    change _ = germ ((fun _ => -3) * k) (analyticAt_const.meromorphicAt.mul hk)
    apply eq_iff.mpr
    filter_upwards [hev] with w hw using s.trace w hw
  · simp only [diff, Mero.sq]
    rw [Mero.sum, Mero.sum (fun i w => l i w ^ 2) (fun i => (hl i).pow 2)]
    have hs : MeromorphicAt (fun w => ∑ i, a i w) z :=
      MeromorphicAt.fun_sum (G := a) fun i _ => ha i
    have ht : MeromorphicAt (fun w => ∑ i, l i w ^ 2) z :=
      MeromorphicAt.fun_sum (G := fun i w => l i w ^ 2) fun i _ => (hl i).pow 2
    change _ = germ (deriv k * (fun w => ∑ i, a i w) + k * ((k ^ 2) + (fun w => ∑ i, l i w ^ 2)))
      ((hk.deriv.mul hs).add (hk.mul ((hk.pow 2).add ht)))
    apply eq_iff.mpr
    filter_upwards [hev] with w hw
    simpa using (s.dd w hw).deriv

/-- A zero-parameter solution with `k z ≠ 0` forces transcendence degree at least two for the normalized germs. -/
theorem Solves.degree_obstruction (s : Solves m 0 0 k l a U) (ho : IsOpen U) (hz : z ∈ U)
    (hn : k z ≠ 0)
    (ha : ∀ i, MeromorphicAt (a i) z) (hl : ∀ i, MeromorphicAt (l i) z)
    (hk : MeromorphicAt k z) :
    1 < Algebra.trdeg ℂ (ratioField (fun i => germ (a i) (ha i) / germ k hk)
      (fun i => germ (l i) (hl i) / germ k hk)) := by
  by_contra! hdeg
  have hnz := germ_ne_zero hk (s.holo.continuousOn.continuousAt (ho.mem_nhds hz)) hn
  exact (s.germ_system ho hz ha hl hk).impossible hnz hdeg

end Biharmonic
