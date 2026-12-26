-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Germs

@[expose] public section
noncomputable section
open Set Filter Metric MvPolynomial
open scoped Topology

namespace Biharmonic

private theorem punctured_open (p : ℂ → Prop) :
    IsOpen {x | ∀ᶠ y in 𝓝[≠] x, p y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝[≠] x, p y at hx
  apply Filter.eventually_iff.mp
  filter_upwards [eventually_nhds_nhdsWithin.mpr hx] with w hw
  by_cases he : w = x
  · subst w; exact hx
  · have hm : {x}ᶜ ∈ 𝓝 w := isOpen_compl_singleton.mem_nhds he
    rw [nhdsWithin_eq_nhds.mpr hm] at hw
    exact hw.filter_mono nhdsWithin_le_nhds

/-- The identity theorem for meromorphic germs on a connected complex domain. -/
theorem continue_zero {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hc : IsPreconnected U) (hf : MeromorphicOn f U) (hz : z ∈ U)
    (he : ∀ᶠ x in 𝓝[≠] z, f x = 0) (hw : w ∈ U) :
    ∀ᶠ x in 𝓝[≠] w, f x = 0 := by
  let S := {x | ∀ᶠ y in 𝓝[≠] x, f y = 0}
  have hs : IsOpen S := punctured_open _
  refine hc.subset_of_closure_inter_subset hs ⟨z, hz, he⟩ ?_ hw
  rintro t ⟨ht, hu⟩
  rcases (hf t hu).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · let V := {x | ∀ᶠ y in 𝓝[≠] x, f y ≠ 0}
    have hv : IsOpen V := punctured_open _
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp ht V hv h
    obtain ⟨y, hy, hy'⟩ := (Filter.Eventually.and (f := 𝓝[≠] x) hx hx').exists
    exact (hy hy').elim

variable {ι : Type} {z : ℂ} {U : Set ℂ}

theorem mero_eval (P : MvPolynomial ι ℂ) {x : ι → ℂ → ℂ}
    (hx : ∀ i, MeromorphicAt (x i) z) :
    MeromorphicAt (fun w => aeval (fun i => x i w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact analyticAt_const.meromorphicAt
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, aeval_X]; exact hp.mul (hx i)

theorem eval_germs (P : MvPolynomial ι ℂ) {x : ι → ℂ → ℂ}
    (hx : ∀ i, MeromorphicAt (x i) z) :
    aeval (fun i => Mero.germ (x i) (hx i)) P =
      Mero.germ (fun w => aeval (fun i => x i w) P) (mero_eval P hx) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    change Mero.germ (fun _ => c) analyticAt_const.meromorphicAt = _
    exact Mero.eq_iff.mpr (Eventually.of_forall fun w => by simp)
  | add P Q hp hq =>
    rw [map_add, hp, hq]
    change Mero.germ _ ((mero_eval P hx).add (mero_eval Q hx)) = _
    exact Mero.eq_iff.mpr (Eventually.of_forall fun w => by simp)
  | mul_X P i hp =>
    rw [map_mul, aeval_X, hp]
    change Mero.germ _ ((mero_eval P hx).mul (hx i)) = _
    exact Mero.eq_iff.mpr (Eventually.of_forall fun w => by simp)

theorem transfer_relation (P : MvPolynomial ι ℂ) {x : ι → ℂ → ℂ}
    (hc : IsPreconnected U) (hx : ∀ i, MeromorphicOn (x i) U) (hz : z ∈ U)
    (hp : aeval (fun i => Mero.germ (x i) (hx i z hz)) P = 0)
    {w : ℂ} (hw : w ∈ U) (hcont : ∀ i, ContinuousAt (x i) w) :
    aeval (fun i => x i w) P = 0 := by
  rw [eval_germs] at hp
  change _ = Mero.germ (fun _ => 0) analyticAt_const.meromorphicAt at hp
  have he := continue_zero (f := fun t => aeval (fun i => x i t) P) hc
    (fun t ht => mero_eval P fun i => hx i t ht) hz (Mero.eq_iff.mp hp) hw
  have ht : ContinuousAt (fun t => aeval (fun i => x i t) P) w := by
    clear hp he
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact continuousAt_const
    | add P Q ha hb => simp only [map_add]; exact ha.add hb
    | mul_X P i ha => simp only [map_mul, aeval_X]; exact ha.mul (hcont i)
  exact tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds) ((tendsto_const_nhds (x := (0 : ℂ))).congr' (he.mono fun _ hh => hh.symm))

/-- Pointwise convergence of all coordinates is sufficient to pass polynomial identities
from regular values of a meromorphic family to another germ. -/
theorem transfer_limit (P : MvPolynomial ι ℂ) {x y : ι → ℂ → ℂ}
    (hc : IsPreconnected U) (hx : ∀ i, MeromorphicOn (x i) U) (hz : z ∈ U)
    (hp : aeval (fun i => Mero.germ (x i) (hx i z hz)) P = 0)
    {w : ℂ} (hy : ∀ i, MeromorphicAt (y i) w)
    (hlim : ∀ᶠ t in 𝓝[≠] w, ∃ (𝓕 : Ultrafilter ℕ) (u : ℕ → ℂ),
      (∀ᶠ n in (𝓕 : Filter ℕ), u n ∈ U ∧ ∀ i, ContinuousAt (x i) (u n)) ∧
      ∀ i, Tendsto (fun n => x i (u n)) (𝓕 : Filter ℕ) (𝓝 (y i t))) :
    aeval (fun i => Mero.germ (y i) (hy i)) P = 0 := by
  rw [eval_germs]
  change _ = Mero.germ (fun _ => 0) analyticAt_const.meromorphicAt
  apply Mero.eq_iff.mpr
  filter_upwards [hlim] with t ht
  obtain ⟨𝓕, u, hu, hv⟩ := ht
  have hzero : ∀ᶠ n in (𝓕 : Filter ℕ), aeval (fun i => x i (u n)) P = (0 : ℂ) :=
    hu.mono fun _ hn => transfer_relation P hc hx hz hp hn.1 hn.2
  have he : Tendsto (fun n => aeval (fun i => x i (u n)) P)
      (𝓕 : Filter ℕ) (𝓝 (aeval (fun i => y i t) P)) := by
    clear hp hzero
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact tendsto_const_nhds
    | add P Q ha hb => simp only [map_add]; exact ha.add hb
    | mul_X P i ha => simp only [map_mul, aeval_X]; exact ha.mul (hv i)
  exact tendsto_nhds_unique he
    ((tendsto_const_nhds (x := (0 : ℂ))).congr' (hzero.mono fun _ hh => hh.symm))

namespace Mero
theorem div_eq {f g : ℂ → ℂ} (hf : MeromorphicAt f z) (hg : MeromorphicAt g z)
    (hn : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0) :
    germ (fun w => f w / g w) (hf.div hg) = germ f hf / germ g hg := by
  have hne : germ g hg ≠ 0 := by
    intro he
    change _ = germ (fun _ => 0) analyticAt_const.meromorphicAt at he
    obtain ⟨w, hw, hw'⟩ := (hn.and (eq_iff.mp he)).exists
    exact hw hw'
  apply (eq_div_iff hne).mpr
  change germ _ ((hf.div hg).mul hg) = _
  apply eq_iff.mpr
  filter_upwards [hn] with w hw using div_mul_cancel₀ _ hw
end Mero

end Biharmonic
