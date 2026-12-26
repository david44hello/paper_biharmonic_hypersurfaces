-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology

namespace Biharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The segment from z to w, as a path in the plane. -/
def seg (z w : ℂ) (t : ℝ) : ℂ := z + t * (w - z)

@[simp] theorem seg_zero (z w : ℂ) : seg z w 0 = z := by simp [seg]
@[simp] theorem seg_one (z w : ℂ) : seg z w 1 = w := by simp [seg]

theorem seg_mem {U : Set ℂ} (hc : Convex ℝ U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : seg z w t ∈ U := by
  have h := hc.add_smul_sub_mem hz hw ht
  simpa [seg, Complex.real_smul] using h

theorem seg_hasDerivAt (z w : ℂ) (t : ℝ) : HasDerivAt (seg z w) (w - z) t := by
  have h : HasDerivAt (fun s : ℝ => z + (s : ℂ) * (w - z)) (1 * (w - z)) t :=
    ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
  rw [one_mul] at h
  exact h

theorem continuous_seg (z : ℂ) : Continuous fun p : ℝ × ℂ => seg z p.2 p.1 := by
  unfold seg
  fun_prop

/-- Chain rule along a segment. -/
theorem hasDerivAt_comp_seg {g : ℂ → E} {g' : E} {z w : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (seg z w t)) :
    HasDerivAt (fun s => g (seg z w s)) ((w - z) • g') t :=
  hg.scomp t (seg_hasDerivAt z w t)

/-- Exponential comparison along a segment. -/
theorem norm_le_exp_seg {g g' : ℂ → E} {z w : ℂ} {C κ : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' (seg z w t)) (seg z w t))
    (h0 : ‖g z‖ ≤ C)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖w - z‖ * ‖g' (seg z w t)‖ ≤ C * (Real.exp (κ * t) * κ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖g (seg z w t)‖ ≤ C * Real.exp (κ * t) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => g (seg z w s)) ((w - z) • g' (seg z w t)) t :=
    fun t ht => hasDerivAt_comp_seg (hg t ht)
  have hB : ∀ t : ℝ, HasDerivAt (fun s => C * Real.exp (κ * s)) (C * (Real.exp (κ * t) * κ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => κ * s) κ t := by simpa using (hasDerivAt_id t).const_mul κ
    exact h1.exp.const_mul C
  intro t ht
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => g (seg z w s)) (f' := fun s => (w - z) • g' (seg z w s))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simpa using h0) hB
    (fun s hs => ?_) ht
  rw [norm_smul]
  exact hb s (Ico_subset_Icc_self hs)

/-- A continuous coefficient is bounded on all segments from z to points of a compact set. -/
theorem exists_seg_bound {A : ℂ → E →L[ℂ] E} {U : Set ℂ} (hc : Convex ℝ U)
    (hA : ContinuousOn A U) {z : ℂ} (hz : z ∈ U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ w ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖w - z‖ * ‖A (seg z w t)‖ ≤ κ := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hcont : ContinuousOn (fun p : ℝ × ℂ => ‖p.2 - z‖ * ‖A (seg z p.2 p.1)‖)
      (Icc (0 : ℝ) 1 ×ˢ K) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.norm ?_)
    exact hA.comp (continuous_seg z).continuousOn
      (fun p hp => seg_mem hc hz (hKU hp.2) hp.1)
  obtain ⟨κ, hκ⟩ := hcomp.bddAbove_image hcont
  refine ⟨max κ 0, le_max_right _ _, fun w hw t ht => le_max_of_le_left ?_⟩
  exact hκ ⟨(t, w), ⟨ht, hw⟩, rfl⟩

/-- Uniqueness for homogeneous linear equations on a convex domain. -/
theorem linear_solution_unique {A : ℂ → E →L[ℂ] E} {U : Set ℂ} (hc : Convex ℝ U)
    (hA : ContinuousOn A U) {z : ℂ} (hz : z ∈ U) {f g : ℂ → E}
    (hf : ∀ w ∈ U, HasDerivAt f (A w (f w)) w) (hg : ∀ w ∈ U, HasDerivAt g (A w (g w)) w)
    (h0 : f z = g z) : EqOn f g U := by
  intro w hw
  obtain ⟨κ, -, hκ⟩ := exists_seg_bound hc hA hz (isCompact_singleton (x := w))
    (singleton_subset_iff.mpr hw)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f (seg z w s) - g (seg z w s))
      ((w - z) • A (seg z w t) (f (seg z w t) - g (seg z w t))) t := by
    intro t ht
    have hm := seg_mem hc hz hw ht
    have h1 := (hasDerivAt_comp_seg (hf _ hm)).sub (hasDerivAt_comp_seg (hg _ hm))
    rw [map_sub, smul_sub]
    exact h1
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := κ)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (by simp [h0])
    (fun s hs => by
      rw [norm_smul]
      calc ‖w - z‖ * ‖A (seg z w s) (f (seg z w s) - g (seg z w s))‖
          ≤ ‖w - z‖ * (‖A (seg z w s)‖ * ‖f (seg z w s) - g (seg z w s)‖) := by
            gcongr
            exact (A (seg z w s)).le_opNorm _
        _ = (‖w - z‖ * ‖A (seg z w s)‖) * ‖f (seg z w s) - g (seg z w s)‖ := by ring
        _ ≤ κ * ‖f (seg z w s) - g (seg z w s)‖ := by
            gcongr
            exact hκ w rfl s (Ico_subset_Icc_self hs))
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [sub_eq_zero] using h

/-- Existence for homogeneous linear equations on an arbitrary convex domain, by Picard
iteration on the whole domain. -/
theorem exists_linear_solution [CompleteSpace E] {A : ℂ → E →L[ℂ] E} {U : Set ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (hA : DifferentiableOn ℂ A U) {z : ℂ} (hz : z ∈ U)
    (v : E) : ∃ f : ℂ → E, f z = v ∧ ∀ w ∈ U, HasDerivAt f (A w (f w)) w := by
  have step : ∀ u : ℂ → E, DifferentiableOn ℂ u U →
      ∃ y : ℂ → E, y z = v ∧ ∀ w ∈ U, HasDerivAt y (A w (u w)) w := by
    intro u hu
    obtain ⟨g, hg⟩ := hc.exists_forall_hasDerivWithinAt (hA.clm_apply hu)
    refine ⟨fun w => g w - g z + v, by simp, fun w hw => ?_⟩
    exact (((hg w hw).hasDerivAt (ho.mem_nhds hw)).sub_const (g z)).add_const v
  choose T hT0 hT using step
  let seq : ℕ → {u : ℂ → E // DifferentiableOn ℂ u U} := fun n => Nat.rec
    ⟨fun _ => 0, differentiableOn_const 0⟩
    (fun _ u => ⟨T u.1 u.2, fun w hw => (hT u.1 u.2 w hw).differentiableAt.differentiableWithinAt⟩) n
  have hs0 : ∀ n, (seq (n + 1)).1 z = v := fun n => hT0 (seq n).1 (seq n).2
  have hsd : ∀ n, ∀ w ∈ U, HasDerivAt (seq (n + 1)).1 (A w ((seq n).1 w)) w :=
    fun n => hT (seq n).1 (seq n).2
  -- the basic estimate on a segment
  have key : ∀ w ∈ U, ∀ κ : ℝ, 0 ≤ κ →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖w - z‖ * ‖A (seg z w t)‖ ≤ κ) → ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(seq (n + 1)).1 (seg z w t) - (seq n).1 (seg z w t)‖ ≤
          ‖v‖ * (1 / 2) ^ n * Real.exp (2 * κ * t) := by
    intro w hw κ hκ0 hκ n
    induction n with
    | zero =>
      refine norm_le_exp_seg (g := fun x => (seq 1).1 x - (seq 0).1 x) (g' := fun _ => 0)
        (fun t ht => ?_) ?_ (fun t ht => ?_)
      · have h1 := (hsd 0 _ (seg_mem hc hz hw ht)).sub (hasDerivAt_const (seg z w t) (0 : E))
        have h2 : A (seg z w t) ((seq 0).1 (seg z w t)) - 0 = 0 := by
          change A (seg z w t) 0 - 0 = 0
          simp
        rw [h2] at h1
        exact h1
      · have e : ‖(seq 1).1 z - 0‖ = ‖v‖ := by
          rw [sub_zero]
          exact congrArg norm (hs0 0)
        exact e.le.trans (by simp)
      · simp only [norm_zero, mul_zero]
        positivity
    | succ n ih =>
      refine norm_le_exp_seg (g := fun x => (seq (n + 1 + 1)).1 x - (seq (n + 1)).1 x)
        (g' := fun x => A x ((seq (n + 1)).1 x - (seq n).1 x)) (fun t ht => ?_) ?_
        (fun t ht => ?_)
      · have hm := seg_mem hc hz hw ht
        have h1 := (hsd (n + 1) _ hm).sub (hsd n _ hm)
        rw [map_sub]
        exact h1
      · have e : (seq (n + 1 + 1)).1 z - (seq (n + 1)).1 z = 0 :=
          sub_eq_zero.mpr ((hs0 (n + 1)).trans (hs0 n).symm)
        exact (norm_eq_zero.mpr e).trans_le (by positivity)
      · calc ‖w - z‖ * ‖A (seg z w t) ((seq (n + 1)).1 (seg z w t) - (seq n).1 (seg z w t))‖
            ≤ ‖w - z‖ * (‖A (seg z w t)‖ *
                ‖(seq (n + 1)).1 (seg z w t) - (seq n).1 (seg z w t)‖) := by
              gcongr
              exact (A (seg z w t)).le_opNorm _
          _ = (‖w - z‖ * ‖A (seg z w t)‖) *
                ‖(seq (n + 1)).1 (seg z w t) - (seq n).1 (seg z w t)‖ := by ring
          _ ≤ κ * (‖v‖ * (1 / 2) ^ n * Real.exp (2 * κ * t)) :=
              mul_le_mul (hκ t ht) (ih t ht) (norm_nonneg _) hκ0
          _ = ‖v‖ * (1 / 2) ^ (n + 1) * (Real.exp (2 * κ * t) * (2 * κ)) := by ring
  -- uniform geometric convergence on compact sets
  have hgeo : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ n, ∀ w ∈ K,
      dist ((seq n).1 w) ((seq (n + 1)).1 w) ≤ C * (1 / 2) ^ n := by
    intro K hKU hK
    obtain ⟨κ, hκ0, hκ⟩ := exists_seg_bound hc hA.continuousOn hz hK hKU
    refine ⟨‖v‖ * Real.exp (2 * κ), fun n w hw => ?_⟩
    have h1 := key w (hKU hw) κ hκ0 (hκ w hw) n 1 (right_mem_Icc.mpr zero_le_one)
    rw [seg_one, mul_one] at h1
    rw [dist_comm, dist_eq_norm]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hlim : ∀ w, ∃ a, w ∈ U → Tendsto (fun n => (seq n).1 w) atTop (𝓝 a) := by
    intro w
    by_cases hw : w ∈ U
    · obtain ⟨C, hC⟩ := hgeo {w} (singleton_subset_iff.mpr hw) isCompact_singleton
      obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric (1 / 2 : ℝ) C (by norm_num) (fun n => hC n w rfl))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose F hF using hlim
  have hunif : TendstoLocallyUniformlyOn (fun n => (seq n).1) F atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    intro K hKU hK
    obtain ⟨C, hC⟩ := hgeo K hKU hK
    have hgeom : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul C).div_const (1 - 1 / 2)
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [hgeom.eventually_lt_const he] with n hn w hw
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) C (by norm_num)
      (fun n => hC n w hw) (hF w (hKU hw)) n).trans_lt hn
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (seq n).1 U := Eventually.of_forall fun n => (seq n).2
  have hFd := hunif.differentiableOn hdiff ho
  have hderiv := hunif.deriv hdiff ho
  refine ⟨F, ?_, fun w hw => ?_⟩
  · refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hF z hz)) ?_
    simp only [hs0]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun n => deriv (seq (n + 1)).1 w) atTop (𝓝 (deriv F w)) :=
      (tendsto_add_atTop_iff_nat (f := fun n => deriv (seq n).1 w) 1).mpr (hderiv.tendsto_at hw)
    have h2 : Tendsto (fun n => deriv (seq (n + 1)).1 w) atTop (𝓝 (A w (F w))) := by
      simp only [(hsd _ w hw).deriv]
      exact ((A w).continuous.tendsto _).comp (hF w hw)
    rw [← tendsto_nhds_unique h1 h2]
    exact (hFd.differentiableAt (ho.mem_nhds hw)).hasDerivAt

end Biharmonic
