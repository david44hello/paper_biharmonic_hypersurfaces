-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace Biharmonic.Mero

/-- Meromorphic germs, identifying functions on a punctured neighbourhood. -/
def ringAt (z : ℂ) : Subring (Germ (𝓝[≠] z) ℂ) where
  carrier := {x | ∃ f : ℂ → ℂ, MeromorphicAt f z ∧ Germ.ofFun f = x}
  zero_mem' := ⟨fun _ => 0, analyticAt_const.meromorphicAt, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const.meromorphicAt, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

abbrev Local (z : ℂ) := ↥(ringAt z)

variable {z : ℂ} {f g : ℂ → ℂ}

def germ (f : ℂ → ℂ) (hf : MeromorphicAt f z) : Local z :=
  ⟨Germ.ofFun f, f, hf, rfl⟩

theorem repr (x : Local z) : ∃ f : ℂ → ℂ, ∃ hf : MeromorphicAt f z, germ f hf = x := by
  obtain ⟨f, hf, h⟩ := x.property
  exact ⟨f, hf, Subtype.ext h⟩

theorem eq_iff {hf : MeromorphicAt f z} {hg : MeromorphicAt g z} :
    germ f hf = germ g hg ↔ f =ᶠ[𝓝[≠] z] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

theorem isField (z : ℂ) : IsField (Local z) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := repr x
    refine ⟨germ f⁻¹ hf.inv, ?_⟩
    change germ (f * f⁻¹) (hf.mul hf.inv) = germ (fun _ => 1) analyticAt_const.meromorphicAt
    apply eq_iff.mpr
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with he | hn
    · exact (hx (eq_iff (g := fun _ => 0) (hg := analyticAt_const.meromorphicAt) |>.mpr he)).elim
    · filter_upwards [hn] with w hw using mul_inv_cancel₀ hw

instance (z : ℂ) : Field (Local z) := (isField z).toField

def constants (z : ℂ) : ℂ →+* Local z where
  toFun a := germ (fun _ => a) analyticAt_const.meromorphicAt
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance (z : ℂ) : Algebra ℂ (Local z) := (constants z).toAlgebra
instance (z : ℂ) : CharZero (Local z) := by
  constructor
  intro x y h
  have he : (x : ℂ) = y := (constants z).injective (by simpa using h)
  exact_mod_cast he

def dgerm (x : Local z) : Local z := germ (deriv (repr x).choose) (repr x).choose_spec.choose.deriv

theorem d_eq (hf : MeromorphicAt f z) : dgerm (germ f hf) = germ (deriv f) hf.deriv := by
  unfold dgerm
  apply eq_iff.mpr
  exact (eq_iff.mp (repr (germ f hf)).choose_spec.choose_spec).nhdsNE_deriv

def derivative (z : ℂ) : Derivation ℂ (Local z) (Local z) where
  toFun := dgerm
  map_add' := by
    intro x y
    obtain ⟨f, hf, rfl⟩ := repr x
    obtain ⟨g, hg, rfl⟩ := repr y
    change dgerm (germ (f + g) (hf.add hg)) = _
    rw [d_eq, d_eq, d_eq]
    change _ = germ (deriv f + deriv g) (hf.deriv.add hg.deriv)
    apply eq_iff.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with w hw hw'
    exact deriv_add hw.differentiableAt hw'.differentiableAt
  map_smul' := by
    intro r x
    obtain ⟨f, hf, rfl⟩ := repr x
    change dgerm (germ ((fun _ => r) * f) (analyticAt_const.meromorphicAt.mul hf)) = r • dgerm (germ f hf)
    rw [d_eq, d_eq]
    change _ = germ ((fun _ => r) * deriv f) (analyticAt_const.meromorphicAt.mul hf.deriv)
    apply eq_iff.mpr
    filter_upwards [hf.eventually_analyticAt] with w hw
    exact deriv_const_mul r hw.differentiableAt
  map_one_eq_zero' := by
    change dgerm (germ (fun _ => 1) analyticAt_const.meromorphicAt) = 0
    rw [d_eq]
    change _ = germ (fun _ => 0) analyticAt_const.meromorphicAt
    apply eq_iff.mpr
    simp
  leibniz' := by
    intro x y
    obtain ⟨f, hf, rfl⟩ := repr x
    obtain ⟨g, hg, rfl⟩ := repr y
    change dgerm (germ (f * g) (hf.mul hg)) =
      germ f hf * dgerm (germ g hg) + germ g hg * dgerm (germ f hf)
    rw [d_eq, d_eq, d_eq]
    change _ = germ (f * deriv g + g * deriv f) ((hf.mul hg.deriv).add (hg.mul hf.deriv))
    apply eq_iff.mpr
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with w hw hw'
    rw [deriv_mul hw.differentiableAt hw'.differentiableAt]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

end Biharmonic.Mero
