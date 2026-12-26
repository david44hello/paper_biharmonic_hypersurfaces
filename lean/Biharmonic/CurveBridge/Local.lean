-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Defs
public import Biharmonic.CurveBridge.Laurent
@[expose] public section
noncomputable section

namespace Biharmonic.Laurent

variable {K : Type} [Field K] [Algebra ℂ K] (e : K →ₐ[ℂ] LaurentSeries ℂ)

/-- The coefficient of `z^(-r)` in the expansion. -/
def poleCoeff (r : ℕ) : K →ₗ[ℂ] ℂ where
  toFun f := (e f).coeff (-(r : ℤ))
  map_add' f g := by simp
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, e.commutes, algebraMap_eq, HahnSeries.C_mul_eq_smul]
    rfl

theorem poleCoeff_apply (r : ℕ) (f : K) : poleCoeff e r f = (e f).coeff (-(r : ℤ)) := rfl

/-- Pole order at most `r`. -/
def PoleBound (r : ℕ) (f : K) : Prop := From (-(r : ℤ)) (e f)

variable {e}

theorem PoleBound.mono {r s : ℕ} {f : K} (hf : PoleBound e r f) (hrs : r ≤ s) :
    PoleBound e s f := From.mono hf (by omega)

theorem PoleBound.pred {r : ℕ} {f : K} (hf : PoleBound e (r + 1) f)
    (h0 : poleCoeff e (r + 1) f = 0) : PoleBound e r f := by
  intro j hj
  rcases eq_or_ne j (-((r + 1 : ℕ) : ℤ)) with h | h
  · rw [h]; exact h0
  · exact hf j (by push_cast at h ⊢; omega)

variable (e)

theorem poleBound_exists (f : K) : ∃ r, PoleBound e r f :=
  ⟨(-(e f).order).toNat, (from_order (e f)).mono (by omega)⟩

/-- A common pole order bound for a finite set, attained by a member if positive. -/
theorem max_pole (S : Finset K) : ∃ r : ℕ, (∀ x ∈ S, PoleBound e r x) ∧
    (0 < r → ∃ x ∈ S, poleCoeff e r x ≠ 0) := by
  classical
  have hex : ∃ r : ℕ, ∀ x ∈ S, PoleBound e r x := by
    choose ord hord using poleBound_exists e
    exact ⟨S.sup ord, fun x hx => (hord x).mono (Finset.le_sup hx)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun hr => ?_⟩
  by_contra! h0
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  refine Nat.find_min hex (m := s) (by omega) fun x hx => ?_
  have hb := Nat.find_spec hex x hx
  have hc := h0 x hx
  rw [hs] at hb hc
  exact hb.pred hc

/-- The shift `max(0, 1 - ord v)` for the vector field `v d/dz`. -/
def shift (v : LaurentSeries ℂ) : ℕ := (1 - v.order).toNat

theorem from_shift (v : LaurentSeries ℂ) : From (1 - (shift v : ℤ)) v :=
  (from_order v).mono (by unfold shift; omega)

theorem shift_order {v : LaurentSeries ℂ} (h : 0 < shift v) : 1 - (shift v : ℤ) = v.order := by
  unfold shift at *; omega

theorem inv_shift {v : LaurentSeries ℂ} (hv : v ≠ 0) (h : 0 < shift v) :
    From ((shift v : ℤ) - 1) v⁻¹ ∧
      v⁻¹.coeff ((shift v : ℤ) - 1) = (v.coeff (1 - (shift v : ℤ)))⁻¹ := by
  have he : (shift v : ℤ) - 1 = -v.order := by rw [← shift_order h]; ring
  rw [he, shift_order h]
  exact ⟨(From.inv hv).1, eq_inv_of_mul_eq_one_right (From.inv hv).2⟩

/-- All local facts of `LaurentData`, for a derivation that is `v d/dz` in the coordinate `z`. -/
def localData (D : Derivation ℂ K K) (v : LaurentSeries ℂ) (hv : v ≠ 0)
    (hD : ∀ f, e (D f) = v * der (e f)) : Inputs.LaurentData K D where
  bound := PoleBound e
  coeff := poleCoeff e
  shift := shift v
  γ := v.coeff (1 - (shift v : ℤ))
  nonzero h := by
    rw [shift_order h]
    exact left_ne_zero_of_mul_eq_one (From.inv hv).2
  unit j hj := by
    have hj' : j ≠ 0 := by simp at hj; omega
    simp [HahnSeries.coeff_one, hj']
  one := by simp [poleCoeff_apply]
  lower h hrs := h _ (by omega)
  mul {r s x y} hx hy := by
    have := From.mul hx hy
    rw [← map_mul] at this
    exact this.mono (by push_cast; omega)
  product {r s x y} hx hy := by
    simp only [poleCoeff_apply]
    rw [← From.coeff_mul hx hy, ← map_mul]
    congr 1; push_cast; ring
  diff {r x} hx := by
    have := (from_shift v).mul (From.der hx)
    rw [← hD] at this
    exact this.mono (by push_cast; omega)
  leading {r x} hx := by
    have := (from_shift v).coeff_mul (From.der hx)
    rw [← hD, der_coeff] at this
    simp only [poleCoeff_apply]
    rw [show -((r + shift v : ℕ) : ℤ) = 1 - (shift v : ℤ) + (-(r : ℤ) - 1) by push_cast; ring,
      this, sub_add_cancel]
    push_cast; ring
  common := max_pole e
  hasOrder x hx := by
    obtain ⟨r, hr, h0⟩ := max_pole e {x}
    have hb := hr x (Finset.mem_singleton_self x)
    have hpos : 0 < r := Nat.pos_of_ne_zero fun h => hx (h ▸ hb)
    obtain ⟨y, hy, hne⟩ := h0 hpos
    exact ⟨r, hpos, hb, Finset.mem_singleton.mp hy ▸ hne⟩
  residue x := (e x * v⁻¹).coeff (-1)
  res_lt {r x} hx hr := by
    exact (From.mul hx (inv_shift hv (by omega)).1) _ (by omega)
  res_eq {x} hx h := by
    have hi := inv_shift hv h
    have := From.coeff_mul hx hi.1
    rw [show -(shift v : ℤ) + ((shift v : ℤ) - 1) = -1 by ring, hi.2] at this
    rw [this, div_eq_mul_inv, poleCoeff_apply]

end Biharmonic.Laurent
