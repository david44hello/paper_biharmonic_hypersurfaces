-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Radial.Basic
public import Biharmonic.Radial.Asymptotics

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace Biharmonic

/-!
## Exact Radial Identities `(5.3)–(5.6)` before Section 5.3
-/

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {f' : ι → ℂ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℂ)
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert hj] using! h1.add h2

/-- Openness of the regular locus along `(0, 2R)`. -/
theorem eventually_nhds_regular_of_regular {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    ∀ᶠ u in 𝓝 r, u ∈ Ioo (0 : ℝ) (2 * R) ∧ ∀ i, radialY X p e i u ≠ 0 := by
  have hmem : ∀ᶠ u in 𝓝 r, u ∈ Ioo (0 : ℝ) (2 * R) := isOpen_Ioo.mem_nhds hr
  have hall : ∀ᶠ u in 𝓝 r, ∀ i, radialY X p e i u ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (hasDerivAt_radialY he ht i hr).continuousAt.tendsto.eventually_ne (hreg i)
  exact hmem.and hall

/-- Equation `(5.3)`: `3 K' = - K ∑ (T_i / Y_i) - ∑ (T_i N_i / Y_i^2)`. -/
theorem radial_deriv_K_eq {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    3 * deriv (radialK k p e) r =
      -radialK k p e r * (∑ i, radialT X p e i r / radialY X p e i r) -
        ∑ i, (radialT X p e i r * radialN X p e i r) / radialY X p e i r ^ 2 := by
  have hquot : ∀ i : Fin m,
      HasDerivAt (fun u => radialN X p e i u / radialY X p e i u)
        (-radialK k p e r * (radialT X p e i r / radialY X p e i r) -
          (radialT X p e i r * radialN X p e i r) / radialY X p e i r ^ 2) r := by
    intro i
    have hdn := hasDerivAt_radialN he ht i hr
    have hdy := hasDerivAt_radialY he ht i hr
    have hy := hreg i
    refine (hdn.div hdy hy).congr_deriv ?_
    field_simp [hy]
  have hsum := hasDerivAt_finset_sum Finset.univ fun i _ => hquot i
  have heq : (fun u => 3 * radialK k p e u) =ᶠ[𝓝 r]
      (fun u => ∑ i, radialN X p e i u / radialY X p e i u) := by
    filter_upwards [eventually_nhds_regular_of_regular he ht hr hreg] with u hu
    exact radial_trace he ht hu.1 hu.2
  have hd3K : HasDerivAt (fun u => 3 * radialK k p e u) (3 * deriv (radialK k p e) r) r :=
    (hasDerivAt_radialK he ht hr).deriv ▸ (hasDerivAt_radialK he ht hr).const_mul 3
  have hderiv_eq : 3 * deriv (radialK k p e) r =
      ∑ i, (-radialK k p e r * (radialT X p e i r / radialY X p e i r) -
        (radialT X p e i r * radialN X p e i r) / radialY X p e i r ^ 2) :=
    (hd3K.congr_of_eventuallyEq heq.symm).unique hsum
  rw [hderiv_eq]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Equation `(5.4)`: `3 r K' = - K (3 + ∑ w_i) - ∑ (w_i - 1) (N_i / Y_i)`. -/
theorem radial_r_deriv_K_eq {m : ℕ} {c : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (ht : TraceSystem c k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    3 * (r : ℂ) * deriv (radialK k p e) r =
      -radialK k p e r * (3 + ∑ i, radialW X p e i r) -
        ∑ i, (radialW X p e i r - 1) * (radialN X p e i r / radialY X p e i r) := by
  have hd1 := radial_deriv_K_eq he ht hr hreg
  have htr := radial_trace he ht hr hreg
  have hlhs : 3 * (r : ℂ) * deriv (radialK k p e) r = (r : ℂ) * (3 * deriv (radialK k p e) r) := by
    ring
  rw [hlhs, hd1]
  have h1 : (r : ℂ) * (∑ i, radialT X p e i r / radialY X p e i r) = ∑ i, radialW X p e i r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [radialW, mul_div_assoc]
  have h2 : (r : ℂ) * (∑ i, (radialT X p e i r * radialN X p e i r) / radialY X p e i r ^ 2) =
      ∑ i, radialW X p e i r * (radialN X p e i r / radialY X p e i r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy := hreg i
    unfold radialW
    field_simp [hy]
  have h3 : ∑ i, radialW X p e i r * (radialN X p e i r / radialY X p e i r) =
      (∑ i, (radialW X p e i r - 1) * (radialN X p e i r / radialY X p e i r)) +
        3 * radialK k p e r := by
    rw [htr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc
    (r : ℂ) * (-radialK k p e r * ∑ i, radialT X p e i r / radialY X p e i r -
        ∑ i, radialT X p e i r * radialN X p e i r / radialY X p e i r ^ 2)
      = -radialK k p e r * ((r : ℂ) * ∑ i, radialT X p e i r / radialY X p e i r) -
          (r : ℂ) * ∑ i, radialT X p e i r * radialN X p e i r / radialY X p e i r ^ 2 := by ring
    _ = -radialK k p e r * (∑ i, radialW X p e i r) -
          ((∑ i, (radialW X p e i r - 1) * (radialN X p e i r / radialY X p e i r)) +
            3 * radialK k p e r) := by rw [h1, h2, h3]
    _ = -radialK k p e r * (3 + ∑ i, radialW X p e i r) -
          ∑ i, (radialW X p e i r - 1) * (radialN X p e i r / radialY X p e i r) := by ring

/-- Equation `(5.5)`: cancellation of `K ∑ N_i^2 / Y_i^2` between `(3 K)''` and `(B)`. -/
theorem radial_deriv2_K_eq {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    2 * deriv (deriv (radialK k p e)) r =
      -deriv (radialK k p e) r * (∑ i, radialT X p e i r / radialY X p e i r) -
        radialK k p e r ^ 3 +
        ((((m : ℂ) + 3) * e ^ 2 * c - e ^ 2 * L) / 2) * radialK k p e r +
        radialK k p e r * (∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2) +
        ∑ i, (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3 := by
  have ht := h.toTraceSystem
  have hd_TY : ∀ i : Fin m,
      HasDerivAt (fun u => radialT X p e i u / radialY X p e i u)
        (radialK k p e r * (radialN X p e i r / radialY X p e i r) - e ^ 2 * c -
          radialT X p e i r ^ 2 / radialY X p e i r ^ 2) r := by
    intro i
    have hdt := hasDerivAt_radialT he ht i hr
    have hdy := hasDerivAt_radialY he ht i hr
    have hy := hreg i
    refine (hdt.div hdy hy).congr_deriv ?_
    field_simp [hy]
  have hd_TNY2 : ∀ i : Fin m,
      HasDerivAt (fun u => (radialT X p e i u * radialN X p e i u) / radialY X p e i u ^ 2)
        (radialK k p e r * (radialN X p e i r ^ 2 / radialY X p e i r ^ 2) -
          e ^ 2 * c * (radialN X p e i r / radialY X p e i r) -
          radialK k p e r * (radialT X p e i r ^ 2 / radialY X p e i r ^ 2) -
          2 * (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3) r := by
    intro i
    have hdt := hasDerivAt_radialT he ht i hr
    have hdn := hasDerivAt_radialN he ht i hr
    have hdy := hasDerivAt_radialY he ht i hr
    have hy := hreg i
    have hy2 : radialY X p e i r ^ 2 ≠ 0 := pow_ne_zero 2 hy
    refine ((hdt.mul hdn).div (hdy.pow 2) hy2).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp [hy]
    ring
  have hdK : HasDerivAt (radialK k p e) (deriv (radialK k p e) r) r :=
    (hasDerivAt_radialK he ht hr).deriv ▸ hasDerivAt_radialK he ht hr
  have hsum_TY := hasDerivAt_finset_sum Finset.univ fun i _ => hd_TY i
  have hsum_TNY2 := hasDerivAt_finset_sum Finset.univ fun i _ => hd_TNY2 i
  have hrhs_deriv := ((hdK.neg.mul hsum_TY).sub hsum_TNY2)
  have heq : (fun u => 3 * deriv (radialK k p e) u) =ᶠ[𝓝 r]
      (fun u => -radialK k p e u * (∑ i, radialT X p e i u / radialY X p e i u) -
        ∑ i, (radialT X p e i u * radialN X p e i u) / radialY X p e i u ^ 2) := by
    filter_upwards [eventually_nhds_regular_of_regular he ht hr hreg] with u hu
    exact radial_deriv_K_eq he ht hu.1 hu.2
  have hd_3K' : HasDerivAt (fun u => 3 * deriv (radialK k p e) u)
      (3 * deriv (deriv (radialK k p e)) r) r :=
    (hasDerivAt_deriv_radialK he ht hr).deriv ▸ (hasDerivAt_deriv_radialK he ht hr).const_mul 3
  have h3K'' : 3 * deriv (deriv (radialK k p e)) r =
      -deriv (radialK k p e) r * (∑ i, radialT X p e i r / radialY X p e i r) +
        -radialK k p e r *
          (∑ i, (radialK k p e r * (radialN X p e i r / radialY X p e i r) - e ^ 2 * c -
            radialT X p e i r ^ 2 / radialY X p e i r ^ 2)) -
        ∑ i, (radialK k p e r * (radialN X p e i r ^ 2 / radialY X p e i r ^ 2) -
          e ^ 2 * c * (radialN X p e i r / radialY X p e i r) -
          radialK k p e r * (radialT X p e i r ^ 2 / radialY X p e i r ^ 2) -
          2 * (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3) :=
    (hd_3K'.congr_of_eventuallyEq heq.symm).unique hrhs_deriv
  have htr := radial_trace he ht hr hreg
  have hsec := radial_second he h hr hreg
  have hsum1 : ∑ i, (radialK k p e r * (radialN X p e i r / radialY X p e i r) - e ^ 2 * c -
      radialT X p e i r ^ 2 / radialY X p e i r ^ 2) =
      3 * radialK k p e r ^ 2 - (m : ℂ) * (e ^ 2 * c) -
        ∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2 := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum2 : ∑ i, (radialK k p e r * (radialN X p e i r ^ 2 / radialY X p e i r ^ 2) -
      e ^ 2 * c * (radialN X p e i r / radialY X p e i r) -
      radialK k p e r * (radialT X p e i r ^ 2 / radialY X p e i r ^ 2) -
      2 * (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3) =
      radialK k p e r * (∑ i, radialN X p e i r ^ 2 / radialY X p e i r ^ 2) -
        3 * e ^ 2 * c * radialK k p e r -
        radialK k p e r * (∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2) -
        2 * ∑ i, (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3 := by
    have hmul2 : ∀ i : Fin m,
        2 * (radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3 =
          2 * ((radialT X p e i r ^ 2 * radialN X p e i r) / radialY X p e i r ^ 3) :=
      fun _ => mul_div_assoc _ _ _
    simp only [hmul2, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← htr]
    ring
  rw [hsum1, hsum2] at h3K''
  linear_combination (1 / 2 : ℂ) * h3K'' + (1 / 2 : ℂ) * hsec

/-- Equation `(5.6)`: the exact radial Euler equation. -/
theorem radial_exact_euler_eq {m : ℕ} {c L : ℂ} {k : ℂ → ℂ} {X : Fin m → Triple}
    {p e : ℂ} {R r : ℝ} (he : ‖e‖ = 1)
    (h : FullSystem c L k X (Metric.ball (p + e * (R : ℂ)) R))
    (hr : r ∈ Ioo (0 : ℝ) (2 * R)) (hreg : ∀ i, radialY X p e i r ≠ 0) :
    2 * (r : ℂ) ^ 2 * deriv (deriv (radialK k p e)) r +
        ((∑ i, radialW X p e i r) + 6) * ((r : ℂ) * deriv (radialK k p e) r) +
        (3 + 2 * (∑ i, radialW X p e i r) - (∑ i, radialW X p e i r ^ 2) +
          (r : ℂ) ^ 2 * radialK k p e r ^ 2 -
          ((((m : ℂ) + 3) * e ^ 2 * c - e ^ 2 * L) / 2) * (r : ℂ) ^ 2) * radialK k p e r =
      ∑ i, (radialW X p e i r - 1) ^ 2 * (radialN X p e i r / radialY X p e i r) := by
  have hd2 := radial_deriv2_K_eq he h hr hreg
  have hd1 := radial_r_deriv_K_eq he h.toTraceSystem hr hreg
  have htr := radial_trace he h.toTraceSystem hr hreg
  have hw1 : (r : ℂ) * (∑ i, radialT X p e i r / radialY X p e i r) = ∑ i, radialW X p e i r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [radialW, mul_div_assoc]
  have hw2 : (r : ℂ) ^ 2 * (∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2) =
      ∑ i, radialW X p e i r ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by unfold radialW; ring
  have hw3 : (r : ℂ) ^ 2 * (∑ i, (radialT X p e i r ^ 2 * radialN X p e i r) /
      radialY X p e i r ^ 3) =
      ∑ i, radialW X p e i r ^ 2 * (radialN X p e i r / radialY X p e i r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy := hreg i
    unfold radialW
    field_simp [hy]
  have hw_expand : ∑ i, radialW X p e i r ^ 2 * (radialN X p e i r / radialY X p e i r) =
      (∑ i, (radialW X p e i r - 1) ^ 2 * (radialN X p e i r / radialY X p e i r)) +
        2 * (∑ i, (radialW X p e i r - 1) * (radialN X p e i r / radialY X p e i r)) +
        3 * radialK k p e r := by
    rw [htr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_r2 : 2 * (r : ℂ) ^ 2 * deriv (deriv (radialK k p e)) r =
      (r : ℂ) ^ 2 * (2 * deriv (deriv (radialK k p e)) r) := by ring
  rw [hmul_r2, hd2]
  have hstep :
      (r : ℂ) ^ 2 *
        (-deriv (radialK k p e) r * ∑ i, radialT X p e i r / radialY X p e i r -
          radialK k p e r ^ 3 +
          (((m : ℂ) + 3) * e ^ 2 * c - e ^ 2 * L) / 2 * radialK k p e r +
          radialK k p e r * ∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2 +
          ∑ i, radialT X p e i r ^ 2 * radialN X p e i r / radialY X p e i r ^ 3) =
      -((r : ℂ) * deriv (radialK k p e) r) * ((r : ℂ) * ∑ i, radialT X p e i r / radialY X p e i r) -
        (r : ℂ) ^ 2 * radialK k p e r ^ 3 +
        ((((m : ℂ) + 3) * e ^ 2 * c - e ^ 2 * L) / 2) * (r : ℂ) ^ 2 * radialK k p e r +
        radialK k p e r * ((r : ℂ) ^ 2 * ∑ i, radialT X p e i r ^ 2 / radialY X p e i r ^ 2) +
        (r : ℂ) ^ 2 * ∑ i, radialT X p e i r ^ 2 * radialN X p e i r / radialY X p e i r ^ 3 := by
    ring
  rw [hstep, hw1, hw2, hw3, hw_expand]
  linear_combination 2 * hd1

end Biharmonic
