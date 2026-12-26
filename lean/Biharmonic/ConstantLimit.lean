-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.ExpTrace
public import Biharmonic.Linear
@[expose] public section
noncomputable section
open Set Filter Complex
open scoped Topology

namespace Biharmonic
variable {k : ℂ} {x : Triple}

private theorem const_of_zero {f : ℂ → ℂ} (h : ∀ t, HasDerivAt f 0 t) (w : ℂ) :
    f w = f 0 :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    (fun t _ => (h t).deriv) (mem_univ w) (mem_univ 0)

theorem Triple.Linear.phase (hx : x.Linear 0 (fun _ => k) univ)
    {j : ℂ} (hj : j ^ 2 = -1) (w : ℂ) :
    x.t w - j * x.n w = (x.t 0 - j * x.n 0) * Complex.exp (j * k * w) := by
  let f (u : ℂ) := (x.t u - j * x.n u) * Complex.exp (-(j * k * u))
  have hf (u : ℂ) : HasDerivAt f 0 u := by
    have hp := (hx.dt u (mem_univ _)).sub ((hx.dn u (mem_univ _)).const_mul j)
    have he := ((hasDerivAt_id' u).const_mul (j*k)).neg.cexp
    convert hp.mul he using 1
    simp only [Pi.neg_apply, Pi.sub_apply]
    linear_combination -(k * x.n u * Complex.exp (-(j * k * u))) * hj
  have h := const_of_zero hf w
  simp only [f, mul_zero, Complex.exp_zero, mul_one, Complex.exp_neg, inv_one] at h
  rw [← h, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]

theorem Triple.Linear.expansion (hx : x.Linear 0 (fun _ => k) univ) (hk : k ≠ 0) :
    ∃ A B C : ℂ, ∀ w : ℂ,
      let u := B * Complex.exp (I*k*w) + C / Complex.exp (I*k*w)
      x.y w = A + u ∧ x.n w = -k * u := by
  let A := x.y 0 + x.n 0 / k
  let B := (x.t 0 - I * x.n 0) / (2 * I * k)
  let C := -(x.t 0 + I * x.n 0) / (2 * I * k)
  refine ⟨A, B, C, ?_⟩
  intro w
  have hc : x.y w + x.n w / k = A := by
    apply const_of_zero (f := fun u => x.y u + x.n u / k) _ w
    intro u
    convert (hx.dy u (mem_univ _)).add ((hx.dn u (mem_univ _)).div_const k) using 1
    field_simp
    ring
  have hp := hx.phase I_sq w
  have hm := hx.phase (j := -I) (by rw [neg_sq, I_sq]) w
  simp only [neg_mul, sub_neg_eq_add, Complex.exp_neg] at hm
  let u := B * Complex.exp (I*k*w) + C / Complex.exp (I*k*w)
  have hnu : x.n w = -k * u := by
    have hi := I_ne_zero
    unfold u B C
    rw [div_eq_mul_inv (-(x.t 0 + I * x.n 0) / _)]
    generalize (Complex.exp (I*k*w))⁻¹ = v at hm ⊢
    generalize Complex.exp (I*k*w) = v₀ at hp ⊢
    field_simp
    linear_combination hm - hp
  exact ⟨by rw [hnu] at hc; field_simp at hc; change x.y w = A + u; linear_combination hc, hnu⟩

/-- Final contradiction in Lemma 3.1 for the constant nonzero limit. -/
theorem constant_limit_absurd {m : ℕ} (k : ℂ) (X : Fin m → Triple)
    (hk : ‖k‖ = 1) (h : TraceSystem 0 (fun _ => k) X univ) : False := by
  have hn : k ≠ 0 := by intro hzero; simp [hzero] at hk
  choose A B C he using fun i => (h.lin i).expansion hn
  apply exp_trace_impossible A B C
  · intro i
    by_contra! hz
    obtain ⟨w, _, hw⟩ := h.nonzero i
    exact hw (by simpa [hz.1, hz.2.1, hz.2.2] using (he i w).1)
  intro z hz hyd
  let w := Complex.log z / (I * k)
  have hw : Complex.exp (I*k*w) = z := by
    unfold w
    rw [mul_div_cancel₀ _ (mul_ne_zero I_ne_zero hn), Complex.exp_log hz]
  have hy (i) : (X i).y w = A i + (B i * z + C i / z) := by
    simpa only [hw] using (he i w).1
  have hv (i) : (X i).n w = -k * (B i * z + C i / z) := by
    simpa only [hw] using (he i w).2
  have hr : Regular X w := fun i => by rw [hy]; exact hyd i
  have ht := h.trace w (mem_univ w) hr
  simp only [hy, hv, mul_div_assoc, ← Finset.mul_sum] at ht
  apply mul_left_cancel₀ hn
  linear_combination ht

end Biharmonic
