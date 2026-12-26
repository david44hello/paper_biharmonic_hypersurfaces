-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
@[expose] public section
noncomputable section

/-!
# An analytic germ is entire or has a singular boundary point

`taylorAlternative` proves `Inputs.TaylorAlternative` with no external input.
If the Taylor series has infinite radius of convergence, its sum is entire. Otherwise its
sum lives on the disc of convergence. If it extended across every boundary point, the local
extensions would glue to a holomorphic function on a larger disc, and the radius of
convergence would be larger.
-/

open Set Filter Metric
open scoped Topology ENNReal NNReal

namespace Biharmonic

/-- Two intersecting discs centred in a closed disc intersect inside the open disc. -/
theorem exists_mem_ball_inter {z p q w : ℂ} {R rp rq : ℝ} (hR : 0 < R)
    (hp : p ∈ closedBall z R) (hq : q ∈ closedBall z R)
    (hwp : w ∈ ball p rp) (hwq : w ∈ ball q rq) :
    ∃ x ∈ ball p rp ∩ ball q rq, x ∈ ball z R := by
  have hrp : 0 < rp := pos_of_mem_ball hwp
  have hrq : 0 < rq := pos_of_mem_ball hwq
  have hsum : 0 < rp + rq := add_pos hrp hrq
  have hpq : ‖q - p‖ < rp + rq := by
    have htri := dist_triangle_left q p w
    rw [mem_ball] at hwp hwq
    rw [← dist_eq_norm]
    linarith
  set s : ℝ := rp / (rp + rq) with hs
  have hs0 : 0 < s := div_pos hrp hsum
  have hs1 : 0 < 1 - s := by
    have : 1 - s = rq / (rp + rq) := by rw [hs]; field_simp; ring
    rw [this]; exact div_pos hrq hsum
  set y : ℂ := (1 - s) • p + s • q with hy
  have hyK : y ∈ closedBall z R :=
    convex_closedBall z R hp hq hs1.le hs0.le (by ring)
  have hyp : y ∈ ball p rp := by
    have heq : y - p = s • (q - p) := by rw [hy]; module
    rw [mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hs0.le]
    calc s * ‖q - p‖ < s * (rp + rq) := mul_lt_mul_of_pos_left hpq hs0
      _ = rp := by rw [hs]; field_simp
  have hyq : y ∈ ball q rq := by
    have heq : y - q = (1 - s) • (p - q) := by rw [hy]; module
    rw [mem_ball, dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hs1.le, norm_sub_rev]
    calc (1 - s) * ‖q - p‖ < (1 - s) * (rp + rq) := mul_lt_mul_of_pos_left hpq hs1
      _ = rq := by rw [hs]; field_simp; ring
  rw [← closure_ball z hR.ne'] at hyK
  obtain ⟨x, hx, hxz⟩ := mem_closure_iff.1 hyK _ (isOpen_ball.inter isOpen_ball) ⟨hyp, hyq⟩
  exact ⟨x, hx, hxz⟩

/-- Local extensions of one function across the boundary of a disc agree with each other. -/
theorem eqOn_of_boundary_extensions {g fp fq : ℂ → ℂ} {z p q : ℂ} {R rp rq : ℝ} (hR : 0 < R)
    (hp : p ∈ closedBall z R) (hq : q ∈ closedBall z R)
    (hfp : DifferentiableOn ℂ fp (ball p rp)) (hfq : DifferentiableOn ℂ fq (ball q rq))
    (hgp : EqOn fp g (ball p rp ∩ ball z R)) (hgq : EqOn fq g (ball q rq ∩ ball z R)) :
    EqOn fp fq (ball p rp ∩ ball q rq) := by
  rintro w ⟨hwp, hwq⟩
  obtain ⟨x, ⟨hxp, hxq⟩, hxz⟩ := exists_mem_ball_inter hR hp hq hwp hwq
  have hopen : IsOpen (ball p rp ∩ ball q rq) := isOpen_ball.inter isOpen_ball
  have hconn : IsPreconnected (ball p rp ∩ ball q rq) :=
    ((convex_ball p rp).inter (convex_ball q rq)).isPreconnected
  have hap := (hfp.mono inter_subset_left).analyticOnNhd hopen
  have haq := (hfq.mono inter_subset_right).analyticOnNhd hopen
  refine hap.eqOn_of_preconnected_of_eventuallyEq haq hconn ⟨hxp, hxq⟩ ?_ ⟨hwp, hwq⟩
  filter_upwards [isOpen_ball.mem_nhds hxp, isOpen_ball.mem_nhds hxq,
    isOpen_ball.mem_nhds hxz] with u hup huq huz
  rw [hgp ⟨hup, huz⟩, hgq ⟨huq, huz⟩]

/-- An extension across a boundary point, on a disc. -/
theorem ExtendsAt.exists_ball {g : ℂ → ℂ} {z p : ℂ} {R : ℝ} (hext : ExtendsAt g (ball z R) p) :
    ∃ (f : ℂ → ℂ) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ f (ball p r) ∧
      EqOn f g (ball p r ∩ ball z R) := by
  obtain ⟨f, hf, hfg⟩ := hext
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hfg))
  exact ⟨f, r, hr, fun w hw => (hball w hw).1.differentiableAt.differentiableWithinAt,
    fun w hw => (hball w hw.1).2 hw.2⟩

/-- A holomorphic function on a disc that extends across every boundary point extends to a
larger concentric disc. -/
theorem exists_larger_ball {g : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball z R))
    (hext : ∀ p ∈ sphere z R, ExtendsAt g (ball z R) p) :
    ∃ (R' : ℝ) (G : ℂ → ℂ), R < R' ∧ DifferentiableOn ℂ G (ball z R') ∧
      EqOn G g (ball z R) := by
  classical
  choose! f r hr hf hfg using fun p hp => (hext p hp).exists_ball
  let G : ℂ → ℂ := fun w =>
    if w ∈ ball z R then g w
    else if hw : ∃ p ∈ sphere z R, w ∈ ball p (r p) then f hw.choose w else 0
  have hGg : EqOn G g (ball z R) := fun w hw => ite_eq_left hw
  have hGf : ∀ p ∈ sphere z R, EqOn G (f p) (ball p (r p)) := by
    intro p hp w hw
    by_cases hwz : w ∈ ball z R
    · rw [hGg hwz, hfg p hp ⟨hw, hwz⟩]
    · have hex : ∃ q ∈ sphere z R, w ∈ ball q (r q) := ⟨p, hp, hw⟩
      have hval : G w = f hex.choose w := by
        simp only [G, ite_eq_right hwz, dite_eq_left hex]
      obtain ⟨hq, hwq⟩ := hex.choose_spec
      rw [hval]
      exact eqOn_of_boundary_extensions hR (sphere_subset_closedBall hq)
        (sphere_subset_closedBall hp) (hf _ hq) (hf p hp) (hfg _ hq) (hfg p hp) ⟨hwq, hw⟩
  let V : Set ℂ := ball z R ∪ ⋃ p ∈ sphere z R, ball p (r p)
  have hV : IsOpen V := isOpen_ball.union (isOpen_biUnion fun _ _ => isOpen_ball)
  have hKV : closedBall z R ⊆ V := by
    rw [← ball_union_sphere]
    exact union_subset_union_right _ fun p hp => mem_biUnion hp (mem_ball_self (hr p hp))
  have hGV : DifferentiableOn ℂ G V := by
    rintro w (hw | hw)
    · have hnhds := isOpen_ball.mem_nhds hw
      exact ((hg.differentiableAt hnhds).congr_of_eventuallyEq
        (hGg.eventuallyEq_of_mem hnhds)).differentiableWithinAt
    · obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 hw
      have hnhds := isOpen_ball.mem_nhds hwp
      exact (((hf p hp).differentiableAt hnhds).congr_of_eventuallyEq
        ((hGf p hp).eventuallyEq_of_mem hnhds)).differentiableWithinAt
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall z R).exists_thickening_subset_open hV hKV
  rw [thickening_closedBall hδ hR.le] at hthick
  exact ⟨δ + R, G, by linarith, hGV.mono hthick, hGg⟩

/-- An analytic germ either extends to an entire function, or it extends to a disc of finite
radius with a boundary point across which there is no extension. -/
theorem taylorAlternative : Inputs.TaylorAlternative := by
  rintro k z ⟨P, hP⟩
  have hPpos : 0 < P.radius := hP.radius_pos
  have hsum : HasFPowerSeriesOnBall (fun w => P.sum (w - z)) P z P.radius := by
    simpa using (P.hasFPowerSeriesOnBall hPpos).comp_sub z
  have hgerm : k =ᶠ[𝓝 z] fun w => P.sum (w - z) := by
    obtain ⟨ρ, hρ⟩ := hP
    filter_upwards [Metric.eball_mem_nhds z hρ.r_pos] with w hw
    exact (hρ.hasSum_sub hw).tsum_eq.symm
  by_cases htop : P.radius = ⊤
  · left
    refine ⟨_, fun w => ?_, hgerm⟩
    exact (hsum.analyticAt_of_mem (by simp [htop])).differentiableAt
  · right
    set R : ℝ := P.radius.toReal with hRdef
    have hR : 0 < R := ENNReal.toReal_pos hPpos.ne' htop
    have hball : Metric.eball z P.radius = ball z R := by
      rw [← ENNReal.ofReal_toReal htop, Metric.eball_ofReal]
    have hdiff : DifferentiableOn ℂ (fun w => P.sum (w - z)) (ball z R) := by
      rw [← hball]; exact hsum.differentiableOn
    obtain ⟨p, hp, hnot⟩ : ∃ p ∈ sphere z R,
        ¬ ExtendsAt (fun w => P.sum (w - z)) (ball z R) p := by
      by_contra hcon
      push Not at hcon
      obtain ⟨R', G, hRR', hG, hGg⟩ := exists_larger_ball hR hdiff hcon
      obtain ⟨ρ, hRρ, hρR'⟩ := exists_between hRR'
      have hρ : 0 < ρ := hR.trans hRρ
      lift ρ to ℝ≥0 using hρ.le
      have hseries := (hG.mono (closedBall_subset_ball hρR')).hasFPowerSeriesOnBall
        (by exact_mod_cast hρ)
      have hGk : k =ᶠ[𝓝 z] G :=
        hgerm.trans (hGg.eventuallyEq_of_mem (ball_mem_nhds z hR)).symm
      have hPG : P = cauchyPowerSeries G z ρ :=
        HasFPowerSeriesAt.eq_formalMultilinearSeries (hP.congr hGk) hseries.hasFPowerSeriesAt
      have hle : (ρ : ℝ≥0∞) ≤ P.radius := hPG ▸ hseries.r_le
      have hle' : (ρ : ℝ) ≤ R := by
        simpa [hRdef] using ENNReal.toReal_mono htop hle
      exact absurd hle' (not_le.2 hRρ)
    have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨R, p, (z - p) / R, _, hR, ?_, ?_, hdiff, hgerm, hnot⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_sub_rev,
        mem_sphere_iff_norm.1 hp, div_self hR.ne']
    · rw [div_mul_cancel₀ _ hRne]; ring

end Biharmonic
