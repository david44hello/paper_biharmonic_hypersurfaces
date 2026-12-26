-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Continuation
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Biharmonic
variable {m : ℕ} {U V : Set ℂ} {k g : ℂ → ℂ} {c L : ℂ} {z : ℂ}
  {l a : Fin m → ℂ → ℂ}

theorem Solves.restrict (h : Solves m c L k l a U) (hs : V ⊆ U) :
    Solves m c L k l a V :=
  ⟨h.holo.mono hs, fun i _ hw => h.dl i _ (hs hw), fun i _ hw => h.da i _ (hs hw),
    fun _ hw => h.trace _ (hs hw), fun _ hw => h.dd _ (hs hw)⟩

theorem Solves.on_ball {r : ℝ} (h : Solves m c L k l a (ball z r)) (hr : 0 < r) :
    ∃ X : Fin m → Triple, FullSystem c L k X (ball z r) ∧ ∀ w, Regular X w := by
  have hprim (i : Fin m) : ∃ y : ℂ → ℂ,
      (∀ w ∈ ball z r, HasDerivAt y (-a i w * y w) w) ∧ ∀ w, y w ≠ 0 := by
    have ha : DifferentiableOn ℂ (a i) (ball z r) :=
      fun w hw => (h.da i w hw).differentiableAt.differentiableWithinAt
    obtain ⟨A, hA⟩ := ha.isExactOn_ball
    refine ⟨fun w => Complex.exp (-A w), ?_, fun _ => Complex.exp_ne_zero _⟩
    intro w hw
    simpa only [Pi.neg_apply, mul_comm] using (hA w hw).neg.cexp
  choose y hy hn using hprim
  exact ⟨_, h.full_lift y hy (fun i => ⟨z, mem_ball_self hr, hn i z⟩), fun w i => hn i w⟩

def Triple.A (c : ℂ) (g : ℂ → ℂ) : Fin 3 → Fin 3 → ℂ → ℂ :=
  ![![0, 1, 0], ![fun _ => -c, 0, g], ![0, -g, 0]]

def Triple.vec (x : Triple) : Fin 3 → ℂ → ℂ := ![x.y, x.t, x.n]

theorem Triple.extend (lin : Inputs.LinearContinuation) (ho : IsOpen V) (hc : Convex ℝ V)
    (hz : z ∈ V) (hg : DifferentiableOn ℂ g V) (he : k =ᶠ[𝓝 z] g)
    {x : Triple} (hx : x.Linear c k U) (hu : U ∈ 𝓝 z) :
    ∃ y : Triple, y.Linear c g V ∧ x.y =ᶠ[𝓝 z] y.y ∧ x.t =ᶠ[𝓝 z] y.t ∧ x.n =ᶠ[𝓝 z] y.n := by
  have ha : ∀ i j, DifferentiableOn ℂ (A c g i j) V := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, hg, hg.neg, differentiableOn_const]
  have hf : ∀ᶠ w in 𝓝 z, ∀ i, HasDerivAt (x.vec i)
      (∑ j, A c g i j w * x.vec j w) w := by
    filter_upwards [hu, he] with w hw hwg
    intro i
    fin_cases i
    · simpa [A, vec, Fin.sum_univ_succ] using hx.dy w hw
    · simpa [A, vec, Fin.sum_univ_succ, hwg, sub_eq_add_neg, add_comm] using hx.dt w hw
    · simpa [A, vec, Fin.sum_univ_succ, hwg] using hx.dn w hw
  obtain ⟨F, heq, hF⟩ := lin V ho hc (A c g) ha z hz x.vec hf
  refine ⟨⟨F 0, F 1, F 2⟩, ⟨?_, ?_, ?_⟩, heq 0, heq 1, heq 2⟩
  · intro w hw
    simpa [A, Fin.sum_univ_succ] using hF w hw 0
  · intro w hw
    simpa [A, Fin.sum_univ_succ, sub_eq_add_neg, add_comm] using hF w hw 1
  · intro w hw
    simpa [A, Fin.sum_univ_succ] using hF w hw 2

/-- A continuation of the germ of k to a convex domain carries both meromorphic identities. -/
theorem Solves.continue (h : Solves m c L k l a U) (lin : Inputs.LinearContinuation)
    (hu : IsOpen U) (hz : z ∈ U) (ho : IsOpen V) (hc : Convex ℝ V)
    (hzv : z ∈ V) (hg : DifferentiableOn ℂ g V) (he : k =ᶠ[𝓝 z] g) :
    ∃ X : Fin m → Triple, FullSystem c L g X V := by
  obtain ⟨r, hr, hs⟩ := isOpen_iff.mp hu z hz
  obtain ⟨X, hX, hreg⟩ := (h.restrict hs).on_ball hr
  choose Y hY heq using fun i => Triple.extend lin ho hc hzv hg he (hX.lin i) (ball_mem_nhds z hr)
  have hv : ∀ᶠ w in 𝓝 z, ∀ i, (X i).y w = (Y i).y w ∧ (X i).t w = (Y i).t w ∧
      (X i).n w = (Y i).n w :=
    eventually_all.mpr fun i => (heq i).1.and ((heq i).2.1.and (heq i).2.2)
  refine ⟨Y, propagate ho hc.isPreconnected hzv hg hY
    (fun i => (hv.self_of_nhds i).1 ▸ hreg z i) ?_ ?_⟩
  · filter_upwards [hv, he, ball_mem_nhds z hr] with w hw hkw hwz
    simpa only [hkw, fun i => (hw i).1, fun i => (hw i).2.2] using hX.trace w hwz (hreg w)
  · filter_upwards [hv, he, he.deriv, he.deriv.deriv, ball_mem_nhds z hr] with w hw hkw hd hdd hwz
    simpa only [hkw, hd, hdd, fun i => (hw i).1, fun i => (hw i).2.1, fun i => (hw i).2.2]
      using hX.second w hwz (hreg w)

end Biharmonic
