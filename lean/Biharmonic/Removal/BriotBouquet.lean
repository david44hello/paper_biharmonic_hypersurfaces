-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Biharmonic.Defs
public import Biharmonic.Removal.Euler

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace Biharmonic

/-- State space `(T, N, F, κ, ξ)` of the Section 5.4 Briot–Bouquet system, with `(T_i, N_i, F_i)`
for each of the `m` triples and `(κ, ξ) = (κ, r κ')`. -/
abbrev BBState (m : ℕ) : Type :=
  (Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ) × ℂ × ℂ

section Projections

variable (m : ℕ)

def bbProjT : BBState m →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.fst ℂ (Fin m → ℂ) _

def bbProjN : BBState m →L[ℂ] (Fin m → ℂ) :=
  (ContinuousLinearMap.fst ℂ (Fin m → ℂ) _).comp (ContinuousLinearMap.snd ℂ (Fin m → ℂ) _)

def bbProjF : BBState m →L[ℂ] (Fin m → ℂ) :=
  (ContinuousLinearMap.fst ℂ (Fin m → ℂ) _).comp
    ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) _).comp (ContinuousLinearMap.snd ℂ (Fin m → ℂ) _))

def bbProjK : BBState m →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) _).comp
      ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) _).comp (ContinuousLinearMap.snd ℂ (Fin m → ℂ) _)))

def bbProjXi : BBState m →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) _).comp
      ((ContinuousLinearMap.snd ℂ (Fin m → ℂ) _).comp (ContinuousLinearMap.snd ℂ (Fin m → ℂ) _)))

def bbProjTi (i : Fin m) : BBState m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (bbProjT m)

def bbProjNi (i : Fin m) : BBState m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (bbProjN m)

def bbProjFi (i : Fin m) : BBState m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (bbProjF m)

@[simp] lemma bbProjT_apply (u : BBState m) : bbProjT m u = u.1 := rfl
@[simp] lemma bbProjN_apply (u : BBState m) : bbProjN m u = u.2.1 := rfl
@[simp] lemma bbProjF_apply (u : BBState m) : bbProjF m u = u.2.2.1 := rfl
@[simp] lemma bbProjK_apply (u : BBState m) : bbProjK m u = u.2.2.2.1 := rfl
@[simp] lemma bbProjXi_apply (u : BBState m) : bbProjXi m u = u.2.2.2.2 := rfl
@[simp] lemma bbProjTi_apply (i : Fin m) (u : BBState m) : bbProjTi m i u = u.1 i := rfl
@[simp] lemma bbProjNi_apply (i : Fin m) (u : BBState m) : bbProjNi m i u = u.2.1 i := rfl
@[simp] lemma bbProjFi_apply (i : Fin m) (u : BBState m) : bbProjFi m i u = u.2.2.1 i := rfl

lemma norm_bbProjTi_le (i : Fin m) (u : BBState m) : ‖u.1 i‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.1 i).trans (le_max_left _ _)

lemma norm_bbProjNi_le (i : Fin m) (u : BBState m) : ‖u.2.1 i‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma norm_bbProjFi_le (i : Fin m) (u : BBState m) : ‖u.2.2.1 i‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.2.2.1 i).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma norm_bbProjK_le (u : BBState m) : ‖u.2.2.2.1‖ ≤ ‖u‖ :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma norm_bbProjXi_le (u : BBState m) : ‖u.2.2.2.2‖ ≤ ‖u‖ :=
  (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma norm_bbState_le_iff {u : BBState m} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔
      (∀ i, ‖u.1 i‖ ≤ C) ∧ (∀ i, ‖u.2.1 i‖ ≤ C) ∧ (∀ i, ‖u.2.2.1 i‖ ≤ C) ∧
        ‖u.2.2.2.1‖ ≤ C ∧ ‖u.2.2.2.2‖ ≤ C := by
  constructor
  · intro h
    exact ⟨fun i => (norm_bbProjTi_le m i u).trans h,
      fun i => (norm_bbProjNi_le m i u).trans h,
      fun i => (norm_bbProjFi_le m i u).trans h,
      (norm_bbProjK_le m u).trans h,
      (norm_bbProjXi_le m u).trans h⟩
  · rintro ⟨hT, hN, hF, hK, hXi⟩
    have h1 : ‖u.1‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr hT
    have h2 : ‖u.2.1‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr hN
    have h3 : ‖u.2.2.1‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr hF
    have h4 : ‖u.2.2.2‖ ≤ C := max_le hK hXi
    exact max_le h1 (max_le h2 (max_le h3 h4))

end Projections

section BBField

variable {m : ℕ}

/-- Number `m_J` of indices `i` with `y_star i = 0`. -/
def bbCardJ (y_star : Fin m → ℂ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => y_star i = 0)).card

/-- Limiting curvature `κ_* = (∑_{i ∉ J} ν_i^* / y_i^*) / (m_J + 3)`. -/
def bbKStar (y_star n_star : Fin m → ℂ) : ℂ :=
  (∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else n_star i / y_star i) /
    ((bbCardJ y_star : ℂ) + 3)

/-- Limiting second-order triple remainder `F_{i,*} = (κ_* ν_i^* - c y_i^*) / 2`. -/
def bbFStar (c : ℂ) (y_star n_star : Fin m → ℂ) : Fin m → ℂ :=
  fun i => (bbKStar y_star n_star * n_star i - c * y_star i) / 2

/-- Equilibrium point `U_* = (τ^*, ν^*, F_*, κ_*, 0)` at `r = 0`. -/
def bbBase (c : ℂ) (y_star t_star n_star : Fin m → ℂ) : BBState m :=
  (t_star, n_star, bbFStar c y_star n_star, bbKStar y_star n_star, 0)

/-- Reconstructed `y_i = y_i^* + z (T_i - z F_i)`. -/
def bbY (y_star : Fin m → ℂ) (i : Fin m) (p : ℂ × BBState m) : ℂ :=
  y_star i + p.1 * (bbProjTi m i p.2 - p.1 * bbProjFi m i p.2)

/-- Reconstructed `w_i = z T_i / y_i`, written without removable `0/0` at `z = 0`. -/
def bbW (y_star : Fin m → ℂ) (i : Fin m) (p : ℂ × BBState m) : ℂ :=
  if y_star i = 0 then
    1 + p.1 * bbProjFi m i p.2 / (bbProjTi m i p.2 - p.1 * bbProjFi m i p.2)
  else
    p.1 * bbProjTi m i p.2 / bbY y_star i p

/-- Reconstructed `(w_i - 1)^2 N_i / y_i`, written analytically near `(0, U_*)`. -/
def bbRhs (y_star : Fin m → ℂ) (i : Fin m) (p : ℂ × BBState m) : ℂ :=
  if y_star i = 0 then
    p.1 * (bbProjFi m i p.2 ^ 2 * bbProjNi m i p.2) /
      (bbProjTi m i p.2 - p.1 * bbProjFi m i p.2) ^ 3
  else
    (bbW y_star i p - 1) ^ 2 * (bbProjNi m i p.2 / bbY y_star i p)

/-- Nonlinear Briot–Bouquet right-hand side `𝓕(z, U)` of Section 5.4. -/
def bbField (c L : ℂ) (y_star : Fin m → ℂ) (p : ℂ × BBState m) : BBState m :=
  let S : ℂ := ∑ i : Fin m, bbW y_star i p
  let S₂ : ℂ := ∑ i : Fin m, bbW y_star i p ^ 2
  (fun i => p.1 * (bbProjK m p.2 * bbProjNi m i p.2 - c * bbY y_star i p),
   fun i => -p.1 * bbProjK m p.2 * bbProjTi m i p.2,
   fun i => -2 * bbProjFi m i p.2 + bbProjK m p.2 * bbProjNi m i p.2 - c * bbY y_star i p,
   bbProjXi m p.2,
   (1 / 2 : ℂ) * ((∑ i : Fin m, bbRhs y_star i p) - (S + 4) * bbProjXi m p.2 -
     (3 + 2 * S - S₂ + p.1 ^ 2 * bbProjK m p.2 ^ 2 -
       (((m : ℂ) + 3) * c - L) / 2 * p.1 ^ 2) * bbProjK m p.2))

lemma bbCardJ_add_three_ne_zero (y_star : Fin m → ℂ) :
    ((bbCardJ y_star : ℂ) + 3) ≠ 0 := by
  have hpos : (0 : ℝ) < (bbCardJ y_star : ℝ) + 3 := by positivity
  exact_mod_cast hpos.ne'

lemma sum_bbW_zero (y_star : Fin m → ℂ) (u : BBState m) :
    (∑ i : Fin m, bbW y_star i (0, u)) = (bbCardJ y_star : ℂ) := by
  have hpt : ∀ i : Fin m, bbW y_star i (0, u) = if y_star i = 0 then (1 : ℂ) else 0 := by
    intro i; unfold bbW bbY; split_ifs <;> simp
  simp_rw [hpt]
  simp [bbCardJ]

lemma sum_bbW_sq_zero (y_star : Fin m → ℂ) (u : BBState m) :
    (∑ i : Fin m, bbW y_star i (0, u) ^ 2) = (bbCardJ y_star : ℂ) := by
  have hpt : ∀ i : Fin m, bbW y_star i (0, u) ^ 2 = if y_star i = 0 then (1 : ℂ) else 0 := by
    intro i; unfold bbW bbY; split_ifs <;> simp
  simp_rw [hpt]
  simp [bbCardJ]

lemma bbRhs_zero (y_star : Fin m → ℂ) (i : Fin m) (u : BBState m) :
    bbRhs y_star i (0, u) = if y_star i = 0 then (0 : ℂ) else u.2.1 i / y_star i := by
  unfold bbRhs bbW bbY
  split_ifs <;> simp

/-- Exact polynomial expression for `bbField c L y_star (0, u)` globally in `u`. -/
lemma bbField_zero_eq (c L : ℂ) (y_star : Fin m → ℂ) (u : BBState m) :
    bbField c L y_star (0, u) =
      (0,
       0,
       fun i => -2 * u.2.2.1 i + u.2.2.2.1 * u.2.1 i - c * y_star i,
       u.2.2.2.2,
       (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else u.2.1 i / y_star i) -
         ((bbCardJ y_star : ℂ) + 4) * u.2.2.2.2 -
         ((bbCardJ y_star : ℂ) + 3) * u.2.2.2.1)) := by
  unfold bbField
  dsimp only
  rw [sum_bbW_zero, sum_bbW_sq_zero]
  simp_rw [bbRhs_zero]
  have hY0 : ∀ i : Fin m, bbY y_star i (0, u) = y_star i := fun i => by simp [bbY]
  ext : 1
  · ext j; simp [hY0]
  · ext : 1
    · ext j; simp
    · ext : 1
      · ext j; simp [hY0]
      · ext : 1
        · simp
        · dsimp; ring

/-- Equilibrium property `𝓕(0, U_*) = 0`. -/
lemma bbField_at_base (c L : ℂ) (y_star t_star n_star : Fin m → ℂ) :
    bbField c L y_star (0, bbBase c y_star t_star n_star) = 0 := by
  rw [bbField_zero_eq]
  unfold bbBase bbFStar bbKStar
  have hne := bbCardJ_add_three_ne_zero y_star
  ext : 1
  · rfl
  · ext : 1
    · rfl
    · ext : 1
      · ext i; dsimp; ring
      · ext : 1
        · rfl
        · dsimp
          field_simp [hne]
          ring

/-- Analyticity of `bbField` at `(0, U_*)` whenever `y_star i = 0 → t_star i ≠ 0`. -/
lemma analyticAt_bbField (c L : ℂ) (y_star t_star n_star : Fin m → ℂ)
    (ht_ne : ∀ i : Fin m, y_star i = 0 → t_star i ≠ 0) :
    AnalyticAt ℂ (bbField c L y_star) (0, bbBase c y_star t_star n_star) := by
  let p₀ : ℂ × BBState m := (0, bbBase c y_star t_star n_star)
  have hz : AnalyticAt ℂ Prod.fst p₀ :=
    (ContinuousLinearMap.fst ℂ ℂ (BBState m)).analyticAt p₀
  have hTi : ∀ i : Fin m, AnalyticAt ℂ (fun p : ℂ × BBState m => bbProjTi m i p.2) p₀ :=
    fun i => ((bbProjTi m i).analyticAt p₀.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (BBState m)).analyticAt p₀)
  have hNi : ∀ i : Fin m, AnalyticAt ℂ (fun p : ℂ × BBState m => bbProjNi m i p.2) p₀ :=
    fun i => ((bbProjNi m i).analyticAt p₀.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (BBState m)).analyticAt p₀)
  have hFi : ∀ i : Fin m, AnalyticAt ℂ (fun p : ℂ × BBState m => bbProjFi m i p.2) p₀ :=
    fun i => ((bbProjFi m i).analyticAt p₀.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (BBState m)).analyticAt p₀)
  have hK : AnalyticAt ℂ (fun p : ℂ × BBState m => bbProjK m p.2) p₀ :=
    ((bbProjK m).analyticAt p₀.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (BBState m)).analyticAt p₀)
  have hXi : AnalyticAt ℂ (fun p : ℂ × BBState m => bbProjXi m p.2) p₀ :=
    ((bbProjXi m).analyticAt p₀.2).comp
      ((ContinuousLinearMap.snd ℂ ℂ (BBState m)).analyticAt p₀)
  have hY : ∀ i : Fin m, AnalyticAt ℂ (bbY y_star i) p₀ := fun i =>
    analyticAt_const.add (hz.mul ((hTi i).sub (hz.mul (hFi i))))
  have hW : ∀ i : Fin m, AnalyticAt ℂ (bbW y_star i) p₀ := by
    intro i
    unfold bbW
    split_ifs with hy0
    · refine analyticAt_const.add ((hz.mul (hFi i)).div ((hTi i).sub (hz.mul (hFi i))) ?_)
      simpa [p₀, bbBase] using ht_ne i hy0
    · refine (hz.mul (hTi i)).div (hY i) ?_
      simpa [p₀, bbY] using hy0
  have hRhs : ∀ i : Fin m, AnalyticAt ℂ (bbRhs y_star i) p₀ := by
    intro i
    unfold bbRhs
    split_ifs with hy0
    · refine (hz.mul (((hFi i).pow 2).mul (hNi i))).div
        (((hTi i).sub (hz.mul (hFi i))).pow 3) ?_
      have ht0 : t_star i ≠ 0 := ht_ne i hy0
      simpa [p₀, bbBase] using pow_ne_zero 3 ht0
    · refine (((hW i).sub analyticAt_const).pow 2).mul ((hNi i).div (hY i) ?_)
      simpa [p₀, bbY] using hy0
  have hS : AnalyticAt ℂ (fun p => ∑ i : Fin m, bbW y_star i p) p₀ := by
    have h0 := Finset.analyticAt_sum Finset.univ fun i _ => hW i
    have hfn : (∑ i : Fin m, bbW y_star i) = (fun p => ∑ i : Fin m, bbW y_star i p) := by
      ext p; simp
    rwa [hfn] at h0
  have hS2 : AnalyticAt ℂ (fun p => ∑ i : Fin m, bbW y_star i p ^ 2) p₀ := by
    have h0 := Finset.analyticAt_sum Finset.univ fun i _ => (hW i).pow 2
    have hfn : (∑ i : Fin m, bbW y_star i ^ 2) =
        (fun p => ∑ i : Fin m, bbW y_star i p ^ 2) := by
      ext p; simp
    rwa [hfn] at h0
  have hRsum : AnalyticAt ℂ (fun p => ∑ i : Fin m, bbRhs y_star i p) p₀ := by
    have h0 := Finset.analyticAt_sum Finset.univ fun i _ => hRhs i
    have hfn : (∑ i : Fin m, bbRhs y_star i) = (fun p => ∑ i : Fin m, bbRhs y_star i p) := by
      ext p; simp
    rwa [hfn] at h0
  have h1 : AnalyticAt ℂ
      (fun p : ℂ × BBState m => fun i : Fin m =>
        p.1 * (bbProjK m p.2 * bbProjNi m i p.2 - c * bbY y_star i p)) p₀ :=
    AnalyticAt.pi fun i => hz.mul ((hK.mul (hNi i)).sub (analyticAt_const.mul (hY i)))
  have h2 : AnalyticAt ℂ
      (fun p : ℂ × BBState m => fun i : Fin m => -p.1 * bbProjK m p.2 * bbProjTi m i p.2) p₀ :=
    AnalyticAt.pi fun i => ((hz.neg).mul hK).mul (hTi i)
  have h3 : AnalyticAt ℂ
      (fun p : ℂ × BBState m => fun i : Fin m =>
        -2 * bbProjFi m i p.2 + bbProjK m p.2 * bbProjNi m i p.2 - c * bbY y_star i p) p₀ :=
    AnalyticAt.pi fun i =>
      ((analyticAt_const.mul (hFi i)).add (hK.mul (hNi i))).sub (analyticAt_const.mul (hY i))
  have h5 : AnalyticAt ℂ
      (fun p : ℂ × BBState m =>
        (1 / 2 : ℂ) * ((∑ i : Fin m, bbRhs y_star i p) -
          ((∑ i : Fin m, bbW y_star i p) + 4) * bbProjXi m p.2 -
          (3 + 2 * (∑ i : Fin m, bbW y_star i p) - (∑ i : Fin m, bbW y_star i p ^ 2) +
            p.1 ^ 2 * bbProjK m p.2 ^ 2 -
            (((m : ℂ) + 3) * c - L) / 2 * p.1 ^ 2) * bbProjK m p.2)) p₀ := by
    refine analyticAt_const.mul ((hRsum.sub ((hS.add analyticAt_const).mul hXi)).sub ?_)
    refine ((((analyticAt_const.add (analyticAt_const.mul hS)).sub hS2).add
      ((hz.pow 2).mul (hK.pow 2))).sub (analyticAt_const.mul (hz.pow 2))).mul hK
  exact h1.prod (h2.prod (h3.prod (hXi.prod h5)))

/-- Explicit continuous linear operator `L = D₂ 𝓕(0, U_*)` on `BBState m`. -/
def bbLinear (y_star n_star : Fin m → ℂ) : BBState m →L[ℂ] BBState m :=
  let L_T : BBState m →L[ℂ] (Fin m → ℂ) := 0
  let L_N : BBState m →L[ℂ] (Fin m → ℂ) := 0
  let L_F : BBState m →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      (-2 : ℂ) • bbProjFi m i + n_star i • bbProjK m + bbKStar y_star n_star • bbProjNi m i
  let L_K : BBState m →L[ℂ] ℂ := bbProjXi m
  let L_Xi : BBState m →L[ℂ] ℂ :=
    (1 / 2 : ℂ) •
      ((∑ i : Fin m,
          if y_star i = 0 then (0 : BBState m →L[ℂ] ℂ) else (y_star i)⁻¹ • bbProjNi m i) -
        ((bbCardJ y_star : ℂ) + 4) • bbProjXi m -
        ((bbCardJ y_star : ℂ) + 3) • bbProjK m)
  L_T.prod (L_N.prod (L_F.prod (L_K.prod L_Xi)))

lemma bbLinear_apply (y_star n_star : Fin m → ℂ) (v : BBState m) :
    bbLinear y_star n_star v =
      (0,
       0,
       fun i => -2 * v.2.2.1 i + n_star i * v.2.2.2.1 + bbKStar y_star n_star * v.2.1 i,
       v.2.2.2.2,
       (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i) -
         ((bbCardJ y_star : ℂ) + 4) * v.2.2.2.2 -
         ((bbCardJ y_star : ℂ) + 3) * v.2.2.2.1)) := by
  unfold bbLinear
  ext : 1
  · rfl
  · ext : 1
    · rfl
    · ext : 1
      · ext i; simp
      · ext : 1
        · rfl
        · simp [div_eq_inv_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp

/-- Fréchet derivative of `u ↦ bbField c L y_star (0, u)` at `bbBase`. -/
lemma hasFDerivAt_bbField_zero (c L : ℂ) (y_star t_star n_star : Fin m → ℂ) :
    HasFDerivAt (fun u : BBState m => bbField c L y_star (0, u))
      (bbLinear y_star n_star) (bbBase c y_star t_star n_star) := by
  let u₀ : BBState m := bbBase c y_star t_star n_star
  have hfun : (fun u : BBState m => bbField c L y_star (0, u)) =
      fun u : BBState m =>
        ((0 : Fin m → ℂ),
         (0 : Fin m → ℂ),
         fun i => -2 * u.2.2.1 i + u.2.2.2.1 * u.2.1 i - c * y_star i,
         u.2.2.2.2,
         (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else u.2.1 i / y_star i) -
           ((bbCardJ y_star : ℂ) + 4) * u.2.2.2.2 -
           ((bbCardJ y_star : ℂ) + 3) * u.2.2.2.1)) := by
    ext u : 1
    exact bbField_zero_eq c L y_star u
  rw [hfun]
  unfold bbLinear
  have hT : HasFDerivAt (fun _ : BBState m => (0 : Fin m → ℂ))
      (0 : BBState m →L[ℂ] (Fin m → ℂ)) u₀ := hasFDerivAt_const _ _
  have hN : HasFDerivAt (fun _ : BBState m => (0 : Fin m → ℂ))
      (0 : BBState m →L[ℂ] (Fin m → ℂ)) u₀ := hasFDerivAt_const _ _
  have hF : HasFDerivAt
      (fun u : BBState m => fun i : Fin m =>
        -2 * u.2.2.1 i + u.2.2.2.1 * u.2.1 i - c * y_star i)
      (ContinuousLinearMap.pi fun i =>
        (-2 : ℂ) • bbProjFi m i + n_star i • bbProjK m +
          bbKStar y_star n_star • bbProjNi m i) u₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 : HasFDerivAt (fun u : BBState m => -2 * u.2.2.1 i)
        ((-2 : ℂ) • bbProjFi m i) u₀ := ((bbProjFi m i).hasFDerivAt).const_mul (-2 : ℂ)
    have h2 : HasFDerivAt (fun u : BBState m => u.2.2.2.1 * u.2.1 i)
        (u₀.2.2.2.1 • bbProjNi m i + u₀.2.1 i • bbProjK m) u₀ := by
      have hm := ((bbProjK m).hasFDerivAt (x := u₀)).mul ((bbProjNi m i).hasFDerivAt (x := u₀))
      exact hm
    have h3 : HasFDerivAt (fun _ : BBState m => c * y_star i)
        (0 : BBState m →L[ℂ] ℂ) u₀ := hasFDerivAt_const _ _
    have h123 : HasFDerivAt
        (fun u : BBState m => -2 * u.2.2.1 i + u.2.2.2.1 * u.2.1 i - c * y_star i)
        ((-2 : ℂ) • bbProjFi m i + (u₀.2.2.2.1 • bbProjNi m i + u₀.2.1 i • bbProjK m) - 0)
        u₀ := (h1.add h2).sub h3
    have heqL : (-2 : ℂ) • bbProjFi m i + n_star i • bbProjK m +
        bbKStar y_star n_star • bbProjNi m i =
        (-2 : ℂ) • bbProjFi m i + (u₀.2.2.2.1 • bbProjNi m i + u₀.2.1 i • bbProjK m) - 0 := by
      dsimp [u₀, bbBase]
      abel
    rwa [heqL]
  have hK : HasFDerivAt (fun u : BBState m => u.2.2.2.2) (bbProjXi m) u₀ :=
    (bbProjXi m).hasFDerivAt
  let L_Xi : BBState m →L[ℂ] ℂ :=
    (1 / 2 : ℂ) •
      ((∑ i : Fin m,
          if y_star i = 0 then (0 : BBState m →L[ℂ] ℂ) else (y_star i)⁻¹ • bbProjNi m i) -
        ((bbCardJ y_star : ℂ) + 4) • bbProjXi m -
        ((bbCardJ y_star : ℂ) + 3) • bbProjK m)
  have hXi : HasFDerivAt
      (fun u : BBState m =>
        (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else u.2.1 i / y_star i) -
          ((bbCardJ y_star : ℂ) + 4) * u.2.2.2.2 -
          ((bbCardJ y_star : ℂ) + 3) * u.2.2.2.1))
      L_Xi u₀ := by
    have heq : (fun u : BBState m =>
        (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else u.2.1 i / y_star i) -
          ((bbCardJ y_star : ℂ) + 4) * u.2.2.2.2 -
          ((bbCardJ y_star : ℂ) + 3) * u.2.2.2.1)) = ⇑L_Xi := by
      ext u
      dsimp [L_Xi]
      simp [div_eq_inv_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [heq]
    exact L_Xi.hasFDerivAt
  exact hT.prodMk (hN.prodMk (hF.prodMk (hK.prodMk hXi)))

lemma fderiv_bbField_zero (c L : ℂ) (y_star t_star n_star : Fin m → ℂ) :
    fderiv ℂ (fun u : BBState m => bbField c L y_star (0, u))
      (bbBase c y_star t_star n_star) = bbLinear y_star n_star :=
  (hasFDerivAt_bbField_zero c L y_star t_star n_star).fderiv

/-- Non-resonance condition for Briot–Bouquet: `(n : ℂ) • id - D₂ 𝓕(0, U_*)` is injective for every
positive integer `n ≥ 1`. -/
lemma bbLinear_no_pos_nat_eigenvalue (c L : ℂ) (y_star t_star n_star : Fin m → ℂ) :
    ∀ n : ℕ, 1 ≤ n →
      Function.Injective
        ((n : ℂ) • ContinuousLinearMap.id ℂ (BBState m) -
          fderiv ℂ (fun u : BBState m => bbField c L y_star (0, u))
            (bbBase c y_star t_star n_star)) := by
  rw [fderiv_bbField_zero]
  intro n hn v₁ v₂ hEq
  have hv : ((n : ℂ) • ContinuousLinearMap.id ℂ (BBState m) - bbLinear y_star n_star)
      (v₁ - v₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
  set v := v₁ - v₂
  have hLv : (n : ℂ) • v = bbLinear y_star n_star v := by
    simpa [sub_eq_zero] using hv
  rw [bbLinear_apply] at hLv
  have hn0 : (n : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    exact_mod_cast hpos.ne'
  have hT : v.1 = 0 := by
    have h1 : (n : ℂ) • v.1 = 0 := congr_arg Prod.fst hLv
    ext i
    have hi : (n : ℂ) * v.1 i = 0 := congr_fun h1 i
    exact (mul_eq_zero.mp hi).resolve_left hn0
  have hN : v.2.1 = 0 := by
    have h2 : (n : ℂ) • v.2.1 = 0 := congr_arg (fun x => x.2.1) hLv
    ext i
    have hi : (n : ℂ) * v.2.1 i = 0 := congr_fun h2 i
    exact (mul_eq_zero.mp hi).resolve_left hn0
  have hK_eq : (n : ℂ) * v.2.2.2.1 = v.2.2.2.2 :=
    congr_arg (fun x => x.2.2.2.1) hLv
  have hXi_eq : (n : ℂ) * v.2.2.2.2 =
      (1 / 2 : ℂ) * ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i) -
        ((bbCardJ y_star : ℂ) + 4) * v.2.2.2.2 -
        ((bbCardJ y_star : ℂ) + 3) * v.2.2.2.1) :=
    congr_arg (fun x => x.2.2.2.2) hLv
  have hsumN0 : (∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i) = 0 := by
    rw [hN]
    simp
  rw [hsumN0, ← hK_eq] at hXi_eq
  have hpoly : (2 * (n : ℂ) ^ 2 + ((bbCardJ y_star : ℂ) + 4) * (n : ℂ) +
      ((bbCardJ y_star : ℂ) + 3)) * v.2.2.2.1 = 0 := by
    linear_combination 2 * hXi_eq
  have hpoly_ne : (2 * (n : ℂ) ^ 2 + ((bbCardJ y_star : ℂ) + 4) * (n : ℂ) +
      ((bbCardJ y_star : ℂ) + 3)) ≠ 0 := by
    have hpos : (0 : ℝ) <
        2 * (n : ℝ) ^ 2 + ((bbCardJ y_star : ℝ) + 4) * (n : ℝ) +
          ((bbCardJ y_star : ℝ) + 3) := by positivity
    exact_mod_cast hpos.ne'
  have hK : v.2.2.2.1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hpoly_ne
  have hXi : v.2.2.2.2 = 0 := by rw [← hK_eq, hK, mul_zero]
  have hF : v.2.2.1 = 0 := by
    have h3 := congr_arg (fun x => x.2.2.1) hLv
    ext i
    have hi : (n : ℂ) * v.2.2.1 i =
        -2 * v.2.2.1 i + n_star i * v.2.2.2.1 + bbKStar y_star n_star * v.2.1 i :=
      congr_fun h3 i
    rw [hK, hN] at hi
    simp only [Pi.zero_apply, mul_zero, add_zero] at hi
    have hi' : ((n : ℂ) + 2) * v.2.2.1 i = 0 := by linear_combination hi
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact_mod_cast hpos.ne'
    exact (mul_eq_zero.mp hi').resolve_left hn2
  ext : 1
  · exact hT
  · ext : 1
    · exact hN
    · ext : 1
      · exact hF
      · ext : 1
        · exact hK
        · exact hXi

end BBField

section Uniqueness

/-- Real Euclidean inner product on `ℂ` defined via real and imaginary parts, avoiding any
`NormedSpace ℝ ℂ` instance diamond. -/
def cInnerRe (z w : ℂ) : ℝ :=
  z.re * w.re + z.im * w.im

lemma cInnerRe_self (z : ℂ) : cInnerRe z z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

lemma cInnerRe_comm (z w : ℂ) : cInnerRe z w = cInnerRe w z := by
  unfold cInnerRe; ring

lemma cInnerRe_add_right (z w₁ w₂ : ℂ) :
    cInnerRe z (w₁ + w₂) = cInnerRe z w₁ + cInnerRe z w₂ := by
  unfold cInnerRe; simp; ring

lemma cInnerRe_sub_right (z w₁ w₂ : ℂ) :
    cInnerRe z (w₁ - w₂) = cInnerRe z w₁ - cInnerRe z w₂ := by
  unfold cInnerRe; simp; ring

lemma cInnerRe_zero_right (z : ℂ) : cInnerRe z 0 = 0 := by
  unfold cInnerRe; simp

lemma cInnerRe_real_smul_right (z : ℂ) (a : ℝ) (w : ℂ) :
    cInnerRe z ((a : ℂ) * w) = a * cInnerRe z w := by
  unfold cInnerRe; simp; ring

lemma cInnerRe_real_smul_self (z : ℂ) (a : ℝ) :
    cInnerRe z ((a : ℂ) * z) = a * ‖z‖ ^ 2 := by
  rw [cInnerRe_real_smul_right, cInnerRe_self]

lemma two_mul_cInnerRe_le_add_sq (z w : ℂ) :
    2 * cInnerRe z w ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [ ← cInnerRe_self z, ← cInnerRe_self w]
  unfold cInnerRe
  have h1 : 0 ≤ (z.re - w.re) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (z.im - w.im) ^ 2 := sq_nonneg _
  linarith

lemma abs_cInnerRe_le_mul_norm (z w : ℂ) :
    |cInnerRe z w| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (cInnerRe z w) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, ← cInnerRe_self z, ← cInnerRe_self w]
    unfold cInnerRe
    have hlag : 0 ≤ (z.re * w.im - z.im * w.re) ^ 2 := sq_nonneg _
    nlinarith
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hnn)

lemma clm_comp_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {f' : E} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => L (f t)) (L f') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt L (f' ) := L.continuous.continuousAt
  have h1 := hcont.tendsto.comp hf
  convert h1 using 1
  ext t
  simp [map_smul, map_sub]

lemma hasDerivAt_norm_sq_for_bb {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * cInnerRe (f x) f') x := by
  have hfn : (fun t => ‖f t‖ ^ 2) = fun t => (f t).re * (f t).re + (f t).im * (f t).im := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hfn]
  have hre : HasDerivAt (fun t => (f t).re) f'.re x :=
    clm_comp_hasDerivAt Complex.reCLM hf
  have him : HasDerivAt (fun t => (f t).im) f'.im x :=
    clm_comp_hasDerivAt Complex.imCLM hf
  have hd := (hre.mul hre).add (him.mul him)
  convert hd using 1
  unfold cInnerRe
  ring

/-- Local `O(|z| + ‖u - u₀‖)` Lipschitz estimate in `u` for `Ψ(z, u) = 𝓕(z, u) - D₂ 𝓕(0, u₀) u`
whenever `𝓕` is analytic at `(0, u₀)`. -/
lemma exists_remainder_lipschitz_of_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {𝓕 : ℂ × E → E} {u₀ : E} (h𝓕 : AnalyticAt ℂ 𝓕 (0, u₀)) :
    let L : E →L[ℂ] E := fderiv ℂ (fun u => 𝓕 (0, u)) u₀
    let Ψ : ℂ × E → E := fun p => 𝓕 p - L p.2
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ z : ℂ, ‖z‖ < δ → ∀ u₁ u₂ : E, ‖u₁ - u₀‖ < δ → ‖u₂ - u₀‖ < δ →
        ‖Ψ (z, u₁) - Ψ (z, u₂)‖ ≤ K * (‖z‖ + max ‖u₁ - u₀‖ ‖u₂ - u₀‖) * ‖u₁ - u₂‖ := by
  intro L Ψ
  have hΨ_ana : AnalyticAt ℂ Ψ (0, u₀) :=
    h𝓕.sub ((L.comp (ContinuousLinearMap.snd ℂ ℂ E)).analyticAt (0, u₀))
  let inrE : E →L[ℂ] ℂ × E := ContinuousLinearMap.inr ℂ ℂ E
  have hΨ0_zero : (fderiv ℂ Ψ (0, u₀)).comp inrE = 0 := by
    have hcomp1 : HasFDerivAt (fun u : E => Ψ (0, u))
        ((fderiv ℂ Ψ (0, u₀)).comp inrE) u₀ := by
      have hp : HasFDerivAt Ψ (fderiv ℂ Ψ (0, u₀)) (inrE u₀) :=
        hΨ_ana.differentiableAt.hasFDerivAt
      exact hp.comp u₀ inrE.hasFDerivAt
    have h𝓕0_ana : AnalyticAt ℂ (fun u : E => 𝓕 (0, u)) u₀ := by
      have hp : AnalyticAt ℂ 𝓕 (inrE u₀) := h𝓕
      exact hp.comp (inrE.analyticAt u₀)
    have hcomp2 : HasFDerivAt (fun u : E => Ψ (0, u)) (0 : E →L[ℂ] E) u₀ := by
      have h1 : HasFDerivAt (fun u : E => 𝓕 (0, u)) L u₀ :=
        h𝓕0_ana.differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun u : E => 𝓕 (0, u) - L u) (L - L) u₀ :=
        h1.sub L.hasFDerivAt
      rw [sub_self] at h2
      exact h2
    exact hcomp1.unique hcomp2
  obtain ⟨δ₁, hδ₁, hΨ_ball⟩ := hΨ_ana.exists_ball_analyticOnNhd
  have hΨ_c2 : ContDiffAt ℂ ((2 : ℕ) : ℕ∞ω) Ψ (0, u₀) := hΨ_ana.contDiffAt
  have hfderiv_c1 : ContDiffAt ℂ ((1 : ℕ) : ℕ∞ω) (fderiv ℂ Ψ) (0, u₀) :=
    hΨ_c2.fderiv_right (m := ((1 : ℕ) : ℕ∞ω)) (by norm_num)
  have hfderiv_diff : DifferentiableAt ℂ (fderiv ℂ Ψ) (0, u₀) :=
    hfderiv_c1.differentiableAt (by norm_num)
  obtain ⟨K₀, hK₀_pos, hK₀_ev⟩ := hfderiv_diff.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hK₀_ev
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.eventually_nhds_iff.mp hK₀_ev
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, K₀, hK₀_pos.le, ?_⟩
  intro z hz u₁ u₂ hu₁ hu₂
  let ρ : ℝ := max ‖u₁ - u₀‖ ‖u₂ - u₀‖
  have hρ_lt : ρ < δ := max_lt hu₁ hu₂
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left (norm_nonneg _)
  let B : Set E := Metric.closedBall u₀ ρ
  have hB_conv : Convex ℝ B := convex_closedBall u₀ ρ
  have hu₁_B : u₁ ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_left _ _
  have hu₂_B : u₂ ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_right _ _
  have hdiff_on : ∀ u ∈ B,
      HasFDerivWithinAt (fun w : E => Ψ (z, w))
        ((fderiv ℂ Ψ (z, u)).comp inrE) B u := by
    intro u hu
    have hmem1 : (z, u) ∈ Metric.ball ((0 : ℂ), u₀) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      have hu_lt : dist u u₀ < δ₁ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (hρ_lt.trans_le (min_le_left _ _))
      have hz_lt : dist z 0 < δ₁ := by
        simpa [dist_zero_right] using hz.trans_le (min_le_left _ _)
      exact max_lt hz_lt hu_lt
    have hdΨ : HasFDerivAt Ψ (fderiv ℂ Ψ (z, u)) (z, u) :=
      (hΨ_ball (z, u) hmem1).differentiableAt.hasFDerivAt
    have haff : HasFDerivAt (fun w : E => (z, w)) inrE u := by
      have hconst : HasFDerivAt (fun _ : E => z) (0 : E →L[ℂ] ℂ) u := hasFDerivAt_const z u
      have hid : HasFDerivAt (fun w : E => w) (ContinuousLinearMap.id ℂ E) u := hasFDerivAt_id u
      exact hconst.prodMk hid
    exact (hdΨ.comp u haff).hasFDerivWithinAt
  have hnorm_on : ∀ u ∈ B,
      ‖(fderiv ℂ Ψ (z, u)).comp inrE‖ ≤ K₀ * (‖z‖ + ρ) := by
    intro u hu
    have hdist_lt : dist (z, u) ((0 : ℂ), u₀) < δ₂ := by
      rw [Prod.dist_eq]
      have hu_lt : dist u u₀ < δ₂ :=
        lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (hρ_lt.trans_le (min_le_right _ _))
      have hz_lt : dist z 0 < δ₂ := by
        simpa [dist_zero_right] using hz.trans_le (min_le_right _ _)
      exact max_lt hz_lt hu_lt
    have hbig := hδ₂_sub hdist_lt
    have heq_sub : (fderiv ℂ Ψ (z, u)).comp inrE =
        (fderiv ℂ Ψ (z, u) - fderiv ℂ Ψ (0, u₀)).comp inrE := by
      rw [ContinuousLinearMap.sub_comp, hΨ0_zero, sub_zero]
    have hinr_le : ‖inrE‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound inrE zero_le_one fun v => ?_
      simp [inrE]
    calc ‖(fderiv ℂ Ψ (z, u)).comp inrE‖
        = ‖(fderiv ℂ Ψ (z, u) - fderiv ℂ Ψ (0, u₀)).comp inrE‖ := by rw [heq_sub]
      _ ≤ ‖fderiv ℂ Ψ (z, u) - fderiv ℂ Ψ (0, u₀)‖ * ‖inrE‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℂ Ψ (z, u) - fderiv ℂ Ψ (0, u₀)‖ * 1 := by
          gcongr
      _ = ‖fderiv ℂ Ψ (z, u) - fderiv ℂ Ψ (0, u₀)‖ := mul_one _
      _ ≤ K₀ * ‖(z, u) - ((0 : ℂ), u₀)‖ := hbig
      _ ≤ K₀ * (‖z‖ + ρ) := by
          have hprod_norm : ‖(z, u) - ((0 : ℂ), u₀)‖ ≤ ‖z‖ + ρ := by
            have hp : ‖(z, u) - ((0 : ℂ), u₀)‖ = max ‖z‖ ‖u - u₀‖ := by
              simp [Prod.norm_def]
            rw [hp]
            have hu_ρ : ‖u - u₀‖ ≤ ρ := by
              simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
            exact max_le (le_add_of_nonneg_right hρ_nn)
              (hu_ρ.trans (le_add_of_nonneg_left (norm_nonneg z)))
          exact mul_le_mul_of_nonneg_left hprod_norm hK₀_pos.le
  exact hB_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (hdiff_on u hu).restrictScalars ℝ) hnorm_on hu₂_B hu₁_B

/-- Weighted Lyapunov quadratic form `φ` and bilinear pairing `pairP` for `bbLinear y_star n_star`,
packaged with its norm equivalence, linear dissipativity, and chain-rule derivative. -/
lemma exists_bb_lyapunov {m : ℕ} (y_star n_star : Fin m → ℂ) :
    ∃ (φ : BBState m → ℝ) (pairP : BBState m → BBState m → ℝ) (C_φ : ℝ),
      0 < C_φ ∧
      (∀ v, 0 ≤ φ v) ∧
      (∀ v, ‖v‖ ^ 2 ≤ φ v) ∧
      (∀ v, φ v = pairP v v) ∧
      (∀ v w, |pairP v w| ≤ C_φ * ‖v‖ * ‖w‖) ∧
      (∀ v, -φ v + 2 * pairP v (bbLinear y_star n_star v) ≤ -(1 / 2 : ℝ) * φ v) ∧
      (∀ v w₁ w₂, pairP v (w₁ + w₂) = pairP v w₁ + pairP v w₂) ∧
      (∀ (r : ℝ) (v w : BBState m), r * pairP v w = pairP v ((r : ℂ) • w)) ∧
      (∀ (u u' : ℝ → BBState m) (r : ℝ),
        HasDerivAt u (u' r) r →
        HasDerivAt (fun t => φ (u t)) (2 * pairP (u r) (u' r)) r) := by
  let L_op : BBState m →L[ℂ] BBState m := bbLinear y_star n_star
  let b : ℝ := ((bbCardJ y_star : ℝ) + 3) / 2
  let a : ℝ := ((bbCardJ y_star : ℝ) + 4) / 2
  have hcard_nn : (0 : ℝ) ≤ (bbCardJ y_star : ℝ) := Nat.cast_nonneg _
  have hb_ge1 : 1 ≤ b := by dsimp [b]; linarith
  have ha_ge2 : 2 ≤ a := by dsimp [a]; linarith
  let k₀ : ℂ := bbKStar y_star n_star
  let S_nstar : ℝ := ∑ i : Fin m, ‖n_star i‖ ^ 2
  let C_y : ℝ := ((1 / 2 : ℝ) * ∑ i : Fin m, ‖(y_star i)⁻¹‖) ^ 2
  let A₂ : ℝ := 2 * S_nstar + 1
  let A₁ : ℝ := 2 * (‖k₀‖ ^ 2 + A₂ * C_y) + 1
  have hS_nstar_nn : 0 ≤ S_nstar := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC_y_nn : 0 ≤ C_y := sq_nonneg _
  have hA₂_ge1 : 1 ≤ A₂ := by dsimp [A₂]; linarith
  have hA₁_ge1 : 1 ≤ A₁ := by
    dsimp [A₁]
    have : 0 ≤ ‖k₀‖ ^ 2 + A₂ * C_y := add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hC_y_nn)
    linarith
  let φ : BBState m → ℝ := fun v =>
    A₁ * ((∑ i : Fin m, ‖v.1 i‖ ^ 2) + (∑ i : Fin m, ‖v.2.1 i‖ ^ 2)) +
      A₂ * (b * ‖v.2.2.2.1‖ ^ 2 + ‖v.2.2.2.2‖ ^ 2) +
      (∑ i : Fin m, ‖v.2.2.1 i‖ ^ 2)
  let pairP : BBState m → BBState m → ℝ := fun v w =>
    A₁ * ((∑ i : Fin m, cInnerRe (v.1 i) (w.1 i)) +
          (∑ i : Fin m, cInnerRe (v.2.1 i) (w.2.1 i))) +
      A₂ * (b * cInnerRe v.2.2.2.1 w.2.2.2.1 + cInnerRe v.2.2.2.2 w.2.2.2.2) +
      (∑ i : Fin m, cInnerRe (v.2.2.1 i) (w.2.2.1 i))
  have hφ_nonneg : ∀ v : BBState m, 0 ≤ φ v := by
    intro v
    dsimp [φ]
    have h1 : 0 ≤ ∑ i : Fin m, ‖v.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, ‖v.2.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ ∑ i : Fin m, ‖v.2.2.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : 0 ≤ b * ‖v.2.2.2.1‖ ^ 2 + ‖v.2.2.2.2‖ ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (add_nonneg h1 h2))
      (mul_nonneg (by linarith) h4)) h3
  have hnorm_sq_le_φ : ∀ v : BBState m, ‖v‖ ^ 2 ≤ φ v := by
    intro v
    have hrt : ‖v‖ ≤ Real.sqrt (φ v) := by
      rw [norm_bbState_le_iff m (Real.sqrt_nonneg _)]
      have hsq_le : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ φ v → x ≤ Real.sqrt (φ v) := by
        intro x hx hle
        rw [← Real.sqrt_sq hx]
        exact Real.sqrt_le_sqrt hle
      have hsumT_nn : 0 ≤ ∑ j : Fin m, ‖v.1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsumN_nn : 0 ≤ ∑ j : Fin m, ‖v.2.1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsumF_nn : 0 ≤ ∑ j : Fin m, ‖v.2.2.1 j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hKX_nn : 0 ≤ b * ‖v.2.2.2.1‖ ^ 2 + ‖v.2.2.2.2‖ ^ 2 :=
        add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      refine ⟨fun i => hsq_le _ (norm_nonneg _) ?_,
        fun i => hsq_le _ (norm_nonneg _) ?_,
        fun i => hsq_le _ (norm_nonneg _) ?_,
        hsq_le _ (norm_nonneg _) ?_,
        hsq_le _ (norm_nonneg _) ?_⟩
      · have hi : ‖v.1 i‖ ^ 2 ≤ ∑ j : Fin m, ‖v.1 j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖v.1 j‖) (Finset.mem_univ i)
        dsimp [φ]; nlinarith
      · have hi : ‖v.2.1 i‖ ^ 2 ≤ ∑ j : Fin m, ‖v.2.1 j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖v.2.1 j‖) (Finset.mem_univ i)
        dsimp [φ]; nlinarith
      · have hi : ‖v.2.2.1 i‖ ^ 2 ≤ ∑ j : Fin m, ‖v.2.2.1 j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖v.2.2.1 j‖) (Finset.mem_univ i)
        dsimp [φ]; nlinarith
      · dsimp [φ]; nlinarith [sq_nonneg ‖v.2.2.2.1‖, sq_nonneg ‖v.2.2.2.2‖]
      · dsimp [φ]; nlinarith [sq_nonneg ‖v.2.2.2.1‖, sq_nonneg ‖v.2.2.2.2‖]
    have hsq := sq_le_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg (φ v)]) hrt
    rwa [Real.sq_sqrt (hφ_nonneg v)] at hsq
  let C_φ : ℝ := A₁ * (2 * (m : ℝ)) + A₂ * (b + 1) + (m : ℝ)
  have hC_φ_pos : 0 < C_φ := by
    dsimp [C_φ]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 0 ≤ A₁ * (2 * (m : ℝ)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < A₂ * (b + 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hpairP_bound : ∀ v w : BBState m, |pairP v w| ≤ C_φ * ‖v‖ * ‖w‖ := by
    intro v w
    have hpt : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ ‖v‖ → ‖z₂‖ ≤ ‖w‖ →
        |cInnerRe z₁ z₂| ≤ ‖v‖ * ‖w‖ := fun z₁ z₂ hz₁ hz₂ =>
      (abs_cInnerRe_le_mul_norm z₁ z₂).trans
        (mul_le_mul hz₁ hz₂ (norm_nonneg z₂) (norm_nonneg v))
    have hT : |∑ i : Fin m, cInnerRe (v.1 i) (w.1 i)| ≤ (m : ℝ) * (‖v‖ * ‖w‖) := by
      calc |∑ i : Fin m, cInnerRe (v.1 i) (w.1 i)|
          ≤ ∑ i : Fin m, |cInnerRe (v.1 i) (w.1 i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (‖v‖ * ‖w‖) :=
            Finset.sum_le_sum fun i _ => hpt _ _ (norm_bbProjTi_le m i v) (norm_bbProjTi_le m i w)
        _ = (m : ℝ) * (‖v‖ * ‖w‖) := by simp
    have hN : |∑ i : Fin m, cInnerRe (v.2.1 i) (w.2.1 i)| ≤ (m : ℝ) * (‖v‖ * ‖w‖) := by
      calc |∑ i : Fin m, cInnerRe (v.2.1 i) (w.2.1 i)|
          ≤ ∑ i : Fin m, |cInnerRe (v.2.1 i) (w.2.1 i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (‖v‖ * ‖w‖) :=
            Finset.sum_le_sum fun i _ => hpt _ _ (norm_bbProjNi_le m i v) (norm_bbProjNi_le m i w)
        _ = (m : ℝ) * (‖v‖ * ‖w‖) := by simp
    have hF : |∑ i : Fin m, cInnerRe (v.2.2.1 i) (w.2.2.1 i)| ≤ (m : ℝ) * (‖v‖ * ‖w‖) := by
      calc |∑ i : Fin m, cInnerRe (v.2.2.1 i) (w.2.2.1 i)|
          ≤ ∑ i : Fin m, |cInnerRe (v.2.2.1 i) (w.2.2.1 i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (‖v‖ * ‖w‖) :=
            Finset.sum_le_sum fun i _ => hpt _ _ (norm_bbProjFi_le m i v) (norm_bbProjFi_le m i w)
        _ = (m : ℝ) * (‖v‖ * ‖w‖) := by simp
    have hK : |cInnerRe v.2.2.2.1 w.2.2.2.1| ≤ ‖v‖ * ‖w‖ :=
      hpt _ _ (norm_bbProjK_le m v) (norm_bbProjK_le m w)
    have hXi : |cInnerRe v.2.2.2.2 w.2.2.2.2| ≤ ‖v‖ * ‖w‖ :=
      hpt _ _ (norm_bbProjXi_le m v) (norm_bbProjXi_le m w)
    dsimp [pairP, C_φ]
    let P : ℝ := ‖v‖ * ‖w‖
    have habs1 := abs_add_le
      (A₁ * ((∑ i, cInnerRe (v.1 i) (w.1 i)) + (∑ i, cInnerRe (v.2.1 i) (w.2.1 i))) +
        A₂ * (b * cInnerRe v.2.2.2.1 w.2.2.2.1 + cInnerRe v.2.2.2.2 w.2.2.2.2))
      (∑ i, cInnerRe (v.2.2.1 i) (w.2.2.1 i))
    have habs2 := abs_add_le
      (A₁ * ((∑ i, cInnerRe (v.1 i) (w.1 i)) + (∑ i, cInnerRe (v.2.1 i) (w.2.1 i))))
      (A₂ * (b * cInnerRe v.2.2.2.1 w.2.2.2.1 + cInnerRe v.2.2.2.2 w.2.2.2.2))
    rw [abs_mul, abs_of_pos (by linarith : 0 < A₁),
      abs_mul, abs_of_pos (by linarith : 0 < A₂)] at habs2
    have habsTN : |∑ i, cInnerRe (v.1 i) (w.1 i) + ∑ i, cInnerRe (v.2.1 i) (w.2.1 i)| ≤
        2 * ((m : ℝ) * P) := by
      have h0 := abs_add_le (∑ i, cInnerRe (v.1 i) (w.1 i)) (∑ i, cInnerRe (v.2.1 i) (w.2.1 i))
      dsimp [P]; linarith
    have habsKX : |b * cInnerRe v.2.2.2.1 w.2.2.2.1 + cInnerRe v.2.2.2.2 w.2.2.2.2| ≤
        (b + 1) * P := by
      have h0 := abs_add_le (b * cInnerRe v.2.2.2.1 w.2.2.2.1) (cInnerRe v.2.2.2.2 w.2.2.2.2)
      rw [abs_mul, abs_of_pos (by linarith : 0 < b)] at h0
      have hK' : b * |cInnerRe v.2.2.2.1 w.2.2.2.1| ≤ b * P :=
        mul_le_mul_of_nonneg_left hK (by linarith)
      dsimp [P] at hK' ⊢
      linarith
    have hA₁_TN : A₁ * |∑ i, cInnerRe (v.1 i) (w.1 i) + ∑ i, cInnerRe (v.2.1 i) (w.2.1 i)| ≤
        A₁ * (2 * (m : ℝ)) * P := by
      have h1 := mul_le_mul_of_nonneg_left habsTN (by linarith : 0 ≤ A₁)
      linarith
    have hA₂_KX : A₂ * |b * cInnerRe v.2.2.2.1 w.2.2.2.1 + cInnerRe v.2.2.2.2 w.2.2.2.2| ≤
        A₂ * (b + 1) * P := by
      have h1 := mul_le_mul_of_nonneg_left habsKX (by linarith : 0 ≤ A₂)
      linarith
    have htotP : (A₁ * (2 * (m : ℝ)) + A₂ * (b + 1) + (m : ℝ)) * ‖v‖ * ‖w‖ =
        A₁ * (2 * (m : ℝ)) * P + A₂ * (b + 1) * P + (m : ℝ) * P := by
      dsimp [P]; ring
    rw [htotP]
    dsimp [P] at hA₁_TN hA₂_KX ⊢
    linarith
  have hφ_eq_pairP : ∀ v : BBState m, φ v = pairP v v := by
    intro v
    dsimp [φ, pairP]
    simp_rw [cInnerRe_self]
  have hlin_diss : ∀ v : BBState m, -φ v + 2 * pairP v (L_op v) ≤ -(1 / 2 : ℝ) * φ v := by
    intro v
    let ηN : ℂ := (1 / 2 : ℂ) * ∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i
    have hηN_sq : ‖ηN‖ ^ 2 ≤ C_y * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by
      let SN : ℝ := Real.sqrt (∑ i : Fin m, ‖v.2.1 i‖ ^ 2)
      have hSN_nn : 0 ≤ SN := Real.sqrt_nonneg _
      have hNi_le : ∀ j : Fin m, ‖v.2.1 j‖ ≤ SN := by
        intro j
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun i _ => sq_nonneg ‖v.2.1 i‖) (Finset.mem_univ j))
      have hη_le : ‖ηN‖ ≤ ((1 / 2 : ℝ) * ∑ i : Fin m, ‖(y_star i)⁻¹‖) * SN := by
        dsimp [ηN]
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        have hsum_le : ‖∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i‖ ≤
            (∑ i : Fin m, ‖(y_star i)⁻¹‖) * SN := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          split_ifs with hy0
          · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hSN_nn
          · rw [div_eq_inv_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hNi_le i) (norm_nonneg _)
        linarith
      have hrhs_nn : 0 ≤ ((1 / 2 : ℝ) * ∑ i : Fin m, ‖(y_star i)⁻¹‖) * SN :=
        mul_nonneg
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hSN_nn
      have hsq := sq_le_sq' (by linarith [norm_nonneg ηN]) hη_le
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
      exact hsq
    have hL_pair : pairP v (L_op v) =
        A₂ * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN) +
        (∑ i : Fin m, (-2 * ‖v.2.2.1 i‖ ^ 2 +
          cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
          cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i))) := by
      dsimp [pairP, L_op]
      rw [bbLinear_apply]
      have hT0 : (∑ i : Fin m, cInnerRe (v.1 i) ((0 : Fin m → ℂ) i)) = 0 := by
        simp [cInnerRe_zero_right]
      have hN0 : (∑ i : Fin m, cInnerRe (v.2.1 i) ((0 : Fin m → ℂ) i)) = 0 := by
        simp [cInnerRe_zero_right]
      have hXi_rw : (1 / 2 : ℂ) *
          ((∑ i : Fin m, if y_star i = 0 then (0 : ℂ) else v.2.1 i / y_star i) -
            ((bbCardJ y_star : ℂ) + 4) * v.2.2.2.2 -
            ((bbCardJ y_star : ℂ) + 3) * v.2.2.2.1) =
          ηN - (a : ℂ) * v.2.2.2.2 - (b : ℂ) * v.2.2.2.1 := by
        dsimp [ηN, a, b]
        push_cast
        ring
      have hKX : b * cInnerRe v.2.2.2.1 v.2.2.2.2 +
          cInnerRe v.2.2.2.2 (ηN - (a : ℂ) * v.2.2.2.2 - (b : ℂ) * v.2.2.2.1) =
          -a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN := by
        rw [cInnerRe_sub_right, cInnerRe_sub_right,
          cInnerRe_real_smul_self, cInnerRe_real_smul_right,
          cInnerRe_comm v.2.2.2.2 v.2.2.2.1]
        ring
      have hF_pt : ∀ i : Fin m,
          cInnerRe (v.2.2.1 i)
            (-2 * v.2.2.1 i + n_star i * v.2.2.2.1 + bbKStar y_star n_star * v.2.1 i) =
          -2 * ‖v.2.2.1 i‖ ^ 2 +
            cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
            cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i) := by
        intro i
        have hneg2 : (-2 : ℂ) * v.2.2.1 i = ((-2 : ℝ) : ℂ) * v.2.2.1 i := by push_cast; ring
        rw [cInnerRe_add_right, cInnerRe_add_right, hneg2, cInnerRe_real_smul_self]
      dsimp only
      rw [hT0, hN0, hXi_rw, hKX]
      simp_rw [hF_pt]
      ring
    have hF_est : 2 * (∑ i : Fin m, (-2 * ‖v.2.2.1 i‖ ^ 2 +
          cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
          cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i))) ≤
        -2 * (∑ i : Fin m, ‖v.2.2.1 i‖ ^ 2) +
          S_nstar * ‖v.2.2.2.1‖ ^ 2 +
          ‖k₀‖ ^ 2 * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by
      have hpt : ∀ i : Fin m,
          2 * (-2 * ‖v.2.2.1 i‖ ^ 2 +
            cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
            cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i)) ≤
          -2 * ‖v.2.2.1 i‖ ^ 2 +
            ‖n_star i‖ ^ 2 * ‖v.2.2.2.1‖ ^ 2 +
            ‖k₀‖ ^ 2 * ‖v.2.1 i‖ ^ 2 := by
        intro i
        have h1 := two_mul_cInnerRe_le_add_sq (v.2.2.1 i) (n_star i * v.2.2.2.1)
        have h2 := two_mul_cInnerRe_le_add_sq (v.2.2.1 i) (k₀ * v.2.1 i)
        rw [norm_mul, mul_pow] at h1 h2
        linarith
      rw [Finset.mul_sum]
      calc ∑ i : Fin m, 2 * (-2 * ‖v.2.2.1 i‖ ^ 2 +
              cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
              cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i))
          ≤ ∑ i : Fin m, (-2 * ‖v.2.2.1 i‖ ^ 2 +
              ‖n_star i‖ ^ 2 * ‖v.2.2.2.1‖ ^ 2 +
              ‖k₀‖ ^ 2 * ‖v.2.1 i‖ ^ 2) := Finset.sum_le_sum fun i _ => hpt i
        _ = -2 * (∑ i : Fin m, ‖v.2.2.1 i‖ ^ 2) +
              S_nstar * ‖v.2.2.2.1‖ ^ 2 +
              ‖k₀‖ ^ 2 * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by
            dsimp [S_nstar]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hXi_est : 2 * cInnerRe v.2.2.2.2 ηN ≤
        ‖v.2.2.2.2‖ ^ 2 + C_y * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) :=
      (two_mul_cInnerRe_le_add_sq v.2.2.2.2 ηN).trans (by linarith [hηN_sq])
    rw [hL_pair]
    dsimp [φ]
    have hT_nn : 0 ≤ ∑ i : Fin m, ‖v.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN_nn : 0 ≤ ∑ i : Fin m, ‖v.2.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF_nn : 0 ≤ ∑ i : Fin m, ‖v.2.2.1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hK_nn : 0 ≤ ‖v.2.2.2.1‖ ^ 2 := sq_nonneg _
    have hX_nn : 0 ≤ ‖v.2.2.2.2‖ ^ 2 := sq_nonneg _
    have hA₂_rel : S_nstar * ‖v.2.2.2.1‖ ^ 2 ≤ (1 / 2 : ℝ) * (A₂ * (b * ‖v.2.2.2.1‖ ^ 2)) := by
      have h1 : S_nstar ≤ (1 / 2 : ℝ) * A₂ := by dsimp [A₂]; linarith
      have h2 : S_nstar ≤ (1 / 2 : ℝ) * A₂ * b := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 hK_nn
      linarith
    have hA₁_rel : (‖k₀‖ ^ 2 + A₂ * C_y) * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) ≤
        (1 / 2 : ℝ) * (A₁ * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2)) := by
      have h1 : ‖k₀‖ ^ 2 + A₂ * C_y ≤ (1 / 2 : ℝ) * A₁ := by dsimp [A₁]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hN_nn
      linarith
    have hA₂_X : 2 * (A₂ * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN)) ≤
        -A₂ * ‖v.2.2.2.2‖ ^ 2 + A₂ * C_y * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by
      have h1 : 2 * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN) ≤
          -(2 * a - 1) * ‖v.2.2.2.2‖ ^ 2 + C_y * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by
        linarith [hXi_est]
      have h2 : -(2 * a - 1) * ‖v.2.2.2.2‖ ^ 2 ≤ -‖v.2.2.2.2‖ ^ 2 := by
        nlinarith [ha_ge2, hX_nn]
      have h3 : 2 * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN) ≤
          -‖v.2.2.2.2‖ ^ 2 + C_y * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ A₂)
      linarith
    have hA₁_T : 0 ≤ A₁ * (∑ i : Fin m, ‖v.1 i‖ ^ 2) :=
      mul_nonneg (by linarith) hT_nn
    have hA₂_X_nn : 0 ≤ A₂ * ‖v.2.2.2.2‖ ^ 2 :=
      mul_nonneg (by linarith) hX_nn
    have hexpand : A₁ * ((∑ i : Fin m, ‖v.1 i‖ ^ 2) + (∑ i : Fin m, ‖v.2.1 i‖ ^ 2)) +
        A₂ * (b * ‖v.2.2.2.1‖ ^ 2 + ‖v.2.2.2.2‖ ^ 2) =
        A₁ * (∑ i : Fin m, ‖v.1 i‖ ^ 2) + A₁ * (∑ i : Fin m, ‖v.2.1 i‖ ^ 2) +
        A₂ * (b * ‖v.2.2.2.1‖ ^ 2) + A₂ * ‖v.2.2.2.2‖ ^ 2 := by ring
    have hexpand2 : 2 * (A₂ * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN) +
        ∑ i : Fin m, (-2 * ‖v.2.2.1 i‖ ^ 2 + cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
          cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i))) =
        2 * (A₂ * (-a * ‖v.2.2.2.2‖ ^ 2 + cInnerRe v.2.2.2.2 ηN)) +
        2 * (∑ i : Fin m, (-2 * ‖v.2.2.1 i‖ ^ 2 + cInnerRe (v.2.2.1 i) (n_star i * v.2.2.2.1) +
          cInnerRe (v.2.2.1 i) (k₀ * v.2.1 i))) := by ring
    rw [hexpand, hexpand2]
    linarith
  have hpair_add : ∀ v w₁ w₂ : BBState m, pairP v (w₁ + w₂) = pairP v w₁ + pairP v w₂ := by
    intro v w₁ w₂
    dsimp only [pairP]
    have hT : (∑ i : Fin m, cInnerRe (v.1 i) ((w₁ + w₂).1 i)) =
        (∑ i : Fin m, cInnerRe (v.1 i) (w₁.1 i)) + ∑ i : Fin m, cInnerRe (v.1 i) (w₂.1 i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_add_right _ _ _
    have hN : (∑ i : Fin m, cInnerRe (v.2.1 i) ((w₁ + w₂).2.1 i)) =
        (∑ i : Fin m, cInnerRe (v.2.1 i) (w₁.2.1 i)) +
          ∑ i : Fin m, cInnerRe (v.2.1 i) (w₂.2.1 i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_add_right _ _ _
    have hF : (∑ i : Fin m, cInnerRe (v.2.2.1 i) ((w₁ + w₂).2.2.1 i)) =
        (∑ i : Fin m, cInnerRe (v.2.2.1 i) (w₁.2.2.1 i)) +
          ∑ i : Fin m, cInnerRe (v.2.2.1 i) (w₂.2.2.1 i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_add_right _ _ _
    have hK : cInnerRe v.2.2.2.1 (w₁ + w₂).2.2.2.1 =
        cInnerRe v.2.2.2.1 w₁.2.2.2.1 + cInnerRe v.2.2.2.1 w₂.2.2.2.1 :=
      cInnerRe_add_right _ _ _
    have hX : cInnerRe v.2.2.2.2 (w₁ + w₂).2.2.2.2 =
        cInnerRe v.2.2.2.2 w₁.2.2.2.2 + cInnerRe v.2.2.2.2 w₂.2.2.2.2 :=
      cInnerRe_add_right _ _ _
    rw [hT, hN, hF, hK, hX]
    ring
  have hpair_scale : ∀ (r : ℝ) (v w : BBState m), r * pairP v w = pairP v ((r : ℂ) • w) := by
    intro r v w
    dsimp only [pairP]
    have hT : (∑ i : Fin m, cInnerRe (v.1 i) (((r : ℂ) • w).1 i)) =
        r * ∑ i : Fin m, cInnerRe (v.1 i) (w.1 i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_real_smul_right _ r _
    have hN : (∑ i : Fin m, cInnerRe (v.2.1 i) (((r : ℂ) • w).2.1 i)) =
        r * ∑ i : Fin m, cInnerRe (v.2.1 i) (w.2.1 i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_real_smul_right _ r _
    have hF : (∑ i : Fin m, cInnerRe (v.2.2.1 i) (((r : ℂ) • w).2.2.1 i)) =
        r * ∑ i : Fin m, cInnerRe (v.2.2.1 i) (w.2.2.1 i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => cInnerRe_real_smul_right _ r _
    have hK : cInnerRe v.2.2.2.1 ((r : ℂ) • w).2.2.2.1 = r * cInnerRe v.2.2.2.1 w.2.2.2.1 :=
      cInnerRe_real_smul_right _ r _
    have hX : cInnerRe v.2.2.2.2 ((r : ℂ) • w).2.2.2.2 = r * cInnerRe v.2.2.2.2 w.2.2.2.2 :=
      cInnerRe_real_smul_right _ r _
    rw [hT, hN, hF, hK, hX]
    ring
  have hdφ : ∀ (u u' : ℝ → BBState m) (r : ℝ),
      HasDerivAt u (u' r) r →
      HasDerivAt (fun t => φ (u t)) (2 * pairP (u r) (u' r)) r := by
    intro u u' r hdu
    have hdTi : ∀ i : Fin m, HasDerivAt (fun t => (u t).1 i) ((u' r).1 i) r := fun i =>
      clm_comp_hasDerivAt ((bbProjTi m i).restrictScalars ℝ) hdu
    have hdNi : ∀ i : Fin m, HasDerivAt (fun t => (u t).2.1 i) ((u' r).2.1 i) r := fun i =>
      clm_comp_hasDerivAt ((bbProjNi m i).restrictScalars ℝ) hdu
    have hdFi : ∀ i : Fin m, HasDerivAt (fun t => (u t).2.2.1 i) ((u' r).2.2.1 i) r := fun i =>
      clm_comp_hasDerivAt ((bbProjFi m i).restrictScalars ℝ) hdu
    have hdK : HasDerivAt (fun t => (u t).2.2.2.1) ((u' r).2.2.2.1) r :=
      clm_comp_hasDerivAt ((bbProjK m).restrictScalars ℝ) hdu
    have hdXi : HasDerivAt (fun t => (u t).2.2.2.2) ((u' r).2.2.2.2) r :=
      clm_comp_hasDerivAt ((bbProjXi m).restrictScalars ℝ) hdu
    have hsumT : HasDerivAt (fun t => ∑ i : Fin m, ‖(u t).1 i‖ ^ 2)
        (∑ i : Fin m, 2 * cInnerRe ((u r).1 i) ((u' r).1 i)) r := by
      have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        hasDerivAt_norm_sq_for_bb (hdTi i)
      have hfn : (∑ i : Fin m, fun t => ‖(u t).1 i‖ ^ 2) =
          (fun t => ∑ i : Fin m, ‖(u t).1 i‖ ^ 2) := by ext t; simp
      rwa [hfn] at h0
    have hsumN : HasDerivAt (fun t => ∑ i : Fin m, ‖(u t).2.1 i‖ ^ 2)
        (∑ i : Fin m, 2 * cInnerRe ((u r).2.1 i) ((u' r).2.1 i)) r := by
      have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        hasDerivAt_norm_sq_for_bb (hdNi i)
      have hfn : (∑ i : Fin m, fun t => ‖(u t).2.1 i‖ ^ 2) =
          (fun t => ∑ i : Fin m, ‖(u t).2.1 i‖ ^ 2) := by ext t; simp
      rwa [hfn] at h0
    have hsumF : HasDerivAt (fun t => ∑ i : Fin m, ‖(u t).2.2.1 i‖ ^ 2)
        (∑ i : Fin m, 2 * cInnerRe ((u r).2.2.1 i) ((u' r).2.2.1 i)) r := by
      have h0 := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        hasDerivAt_norm_sq_for_bb (hdFi i)
      have hfn : (∑ i : Fin m, fun t => ‖(u t).2.2.1 i‖ ^ 2) =
          (fun t => ∑ i : Fin m, ‖(u t).2.2.1 i‖ ^ 2) := by ext t; simp
      rwa [hfn] at h0
    have hdK2 := (hasDerivAt_norm_sq_for_bb hdK).const_mul b
    have hdXi2 := hasDerivAt_norm_sq_for_bb hdXi
    have htot := (((hsumT.add hsumN).const_mul A₁).add
      ((hdK2.add hdXi2).const_mul A₂)).add hsumF
    convert htot using 1
    dsimp [pairP]
    simp only [← Finset.mul_sum]
    ring
  exact ⟨φ, pairP, C_φ, hC_φ_pos, hφ_nonneg, hnorm_sq_le_φ, hφ_eq_pairP, hpairP_bound,
    hlin_diss, hpair_add, hpair_scale, hdφ⟩

/-- Uniqueness for `O(r)` radial solutions of the Section 5.4 Briot–Bouquet system:
any two differentiable trajectories `u₁, u₂ : ℝ → BBState m` on `(0, r₁]` solving
`r • u_j'(r) = bbField c L y_star (r, u_j r)` with `‖u_j r - bbBase‖ ≤ M * r` coincide on
`(0, r₀]` for some `0 < r₀ ≤ r₁`. -/
theorem bb_radial_uniqueness
    {m : ℕ} (c L : ℂ) (y_star t_star n_star : Fin m → ℂ)
    (ht_ne : ∀ i : Fin m, y_star i = 0 → t_star i ≠ 0)
    {r₁ M : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    {u₁ u₂ u₁' u₂' : ℝ → BBState m}
    (hdu₁ : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt u₁ (u₁' r) r)
    (hdu₂ : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt u₂ (u₂' r) r)
    (hode₁ : ∀ r ∈ Ioc (0 : ℝ) r₁,
      (r : ℂ) • u₁' r = bbField c L y_star ((r : ℂ), u₁ r))
    (hode₂ : ∀ r ∈ Ioc (0 : ℝ) r₁,
      (r : ℂ) • u₂' r = bbField c L y_star ((r : ℂ), u₂ r))
    (hbdd₁ : ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖u₁ r - bbBase c y_star t_star n_star‖ ≤ M * r)
    (hbdd₂ : ∀ r ∈ Ioc (0 : ℝ) r₁,
      ‖u₂ r - bbBase c y_star t_star n_star‖ ≤ M * r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ r₁ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, u₁ r = u₂ r := by
  let u₀ : BBState m := bbBase c y_star t_star n_star
  let L_op : BBState m →L[ℂ] BBState m := bbLinear y_star n_star
  have hL_eq : fderiv ℂ (fun u => bbField c L y_star (0, u)) u₀ = L_op :=
    fderiv_bbField_zero c L y_star t_star n_star
  obtain ⟨δ, hδ, K_rem, hK_rem, hLip_rem⟩ :=
    exists_remainder_lipschitz_of_analyticAt
      (analyticAt_bbField c L y_star t_star n_star ht_ne)
  dsimp only at hLip_rem
  rw [hL_eq] at hLip_rem
  let Ψ : ℂ × BBState m → BBState m := fun p => bbField c L y_star p - L_op p.2
  obtain ⟨φ, pairP, C_φ, hC_φ_pos, hφ_nonneg, hnorm_sq_le_φ, hφ_eq_pairP, hpairP_bound,
    hlin_diss, hpair_add, hpair_scale, hdφ_gen⟩ := exists_bb_lyapunov y_star n_star
  let C_nl : ℝ := 2 * C_φ * K_rem * (1 + M)
  have h1M_nn : 0 ≤ 1 + M := by linarith
  have hC_nl_nn : 0 ≤ C_nl :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_φ_pos.le) hK_rem) h1M_nn
  let r₀ : ℝ := min r₁ (min (δ / (2 * (1 + M))) (1 / (2 * (C_nl + 1))))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min hr₁ (lt_min ?_ ?_)
    · exact div_pos hδ (by linarith)
    · exact div_pos one_pos (by linarith)
  have hr₀_le : r₀ ≤ r₁ := min_le_left _ _
  refine ⟨r₀, hr₀_pos, hr₀_le, ?_⟩
  let Δu : ℝ → BBState m := fun r => u₁ r - u₂ r
  let Δu' : ℝ → BBState m := fun r => u₁' r - u₂' r
  let φ_traj : ℝ → ℝ := fun r => φ (Δu r)
  let φ_traj' : ℝ → ℝ := fun r => 2 * pairP (Δu r) (Δu' r)
  have hdΔu : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt Δu (Δu' r) r :=
    fun r hr => (hdu₁ r hr).sub (hdu₂ r hr)
  have hdφ : ∀ r ∈ Ioc (0 : ℝ) r₁, HasDerivAt φ_traj (φ_traj' r) r :=
    fun r hr => hdφ_gen Δu Δu' r (hdΔu r hr)
  let ψ : ℝ → ℝ := fun r => r⁻¹ * φ_traj r
  let ψ' : ℝ → ℝ := fun r => -(r ^ 2)⁻¹ * φ_traj r + r⁻¹ * φ_traj' r
  have hdψ : ∀ r ∈ Ioc (0 : ℝ) r₀, HasDerivAt ψ (ψ' r) r := by
    intro r hr
    have hr' : r ∈ Ioc (0 : ℝ) r₁ := ⟨hr.1, hr.2.trans hr₀_le⟩
    have hm := (hasDerivAt_inv hr.1.ne').mul (hdφ r hr')
    exact hm
  have hψ_lim : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' (a := fun r : ℝ => (4 * C_φ * M ^ 2) * r) ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr₀_pos)] with r hr
      have hr₁_mem : r ∈ Ioc (0 : ℝ) r₁ := ⟨hr.1, hr.2.le.trans hr₀_le⟩
      have hψ_nn : 0 ≤ ψ r := mul_nonneg (inv_nonneg.mpr hr.1.le) (hφ_nonneg (Δu r))
      rw [Real.norm_of_nonneg hψ_nn]
      have hφ_le : φ (Δu r) ≤ C_φ * ‖Δu r‖ ^ 2 := by
        rw [hφ_eq_pairP]
        calc pairP (Δu r) (Δu r)
            ≤ |pairP (Δu r) (Δu r)| := le_abs_self _
          _ ≤ C_φ * ‖Δu r‖ * ‖Δu r‖ := hpairP_bound _ _
          _ = C_φ * ‖Δu r‖ ^ 2 := by ring
      have hΔu_le : ‖Δu r‖ ≤ 2 * M * r := by
        have htri : ‖(u₁ r - u₀) - (u₂ r - u₀)‖ ≤ ‖u₁ r - u₀‖ + ‖u₂ r - u₀‖ :=
          norm_sub_le _ _
        have heq : Δu r = (u₁ r - u₀) - (u₂ r - u₀) := by dsimp [Δu]; abel
        rw [heq]
        linarith [hbdd₁ r hr₁_mem, hbdd₂ r hr₁_mem]
      have hΔu_sq : ‖Δu r‖ ^ 2 ≤ (2 * M * r) ^ 2 := by
        have hmr_nn : 0 ≤ 2 * M * r := mul_nonneg (mul_nonneg zero_le_two hM) hr.1.le
        exact sq_le_sq' (by linarith [norm_nonneg (Δu r)]) hΔu_le
      calc r⁻¹ * φ (Δu r)
          ≤ r⁻¹ * (C_φ * (2 * M * r) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (hφ_le.trans (mul_le_mul_of_nonneg_left hΔu_sq hC_φ_pos.le))
              (inv_nonneg.mpr hr.1.le)
        _ = (4 * C_φ * M ^ 2) * r := by
            have hr_ne : r ≠ 0 := hr.1.ne'
            calc r⁻¹ * (C_φ * (2 * M * r) ^ 2)
                = C_φ * (4 * M ^ 2 * r) * (r * r⁻¹) := by ring
              _ = (4 * C_φ * M ^ 2) * r := by rw [mul_inv_cancel₀ hr_ne]; ring
    · have hid0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hmul0 := hid0.const_mul (4 * C_φ * M ^ 2)
      rw [mul_zero] at hmul0
      exact hmul0
  have hψ'_nonpos : ∀ r ∈ Ioc (0 : ℝ) r₀, ψ' r ≤ 0 := by
    intro r hr
    have hr₁_mem : r ∈ Ioc (0 : ℝ) r₁ := ⟨hr.1, hr.2.trans hr₀_le⟩
    have hr_ode : (r : ℂ) • Δu' r = L_op (Δu r) + (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)) := by
      have hsm : (r : ℂ) • Δu' r = (r : ℂ) • u₁' r - (r : ℂ) • u₂' r :=
        smul_sub (r : ℂ) (u₁' r) (u₂' r)
      have hLp : L_op (Δu r) = L_op (u₁ r) - L_op (u₂ r) := map_sub L_op (u₁ r) (u₂ r)
      rw [hsm, hode₁ r hr₁_mem, hode₂ r hr₁_mem, hLp]
      dsimp [Ψ]
      abel
    have hr_δ : r ≤ δ / (2 * (1 + M)) :=
      hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1M_pos : 0 < 1 + M := by linarith
    have hr_mul_lt : (1 + M) * r < δ := by
      have h1 : (1 + M) * r ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left hr_δ h1M_pos.le
        have hne : (2 * (1 + M) : ℝ) ≠ 0 := by linarith
        calc (1 + M) * r ≤ (1 + M) * (δ / (2 * (1 + M))) := this
          _ = δ / 2 := by field_simp [hne]
      linarith
    have hMr_nn : 0 ≤ M * r := mul_nonneg hM hr.1.le
    have hz_lt : ‖(r : ℂ)‖ < δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      linarith
    have hu₁_lt : ‖u₁ r - u₀‖ < δ :=
      (hbdd₁ r hr₁_mem).trans_lt (by linarith [hr.1])
    have hu₂_lt : ‖u₂ r - u₀‖ < δ :=
      (hbdd₂ r hr₁_mem).trans_lt (by linarith [hr.1])
    have hΨ_lip : ‖Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)‖ ≤
        K_rem * (1 + M) * r * ‖Δu r‖ := by
      have h0 := hLip_rem (r : ℂ) hz_lt (u₁ r) (u₂ r) hu₁_lt hu₂_lt
      have hmax : ‖(r : ℂ)‖ + max ‖u₁ r - u₀‖ ‖u₂ r - u₀‖ ≤ (1 + M) * r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        have hm : max ‖u₁ r - u₀‖ ‖u₂ r - u₀‖ ≤ M * r :=
          max_le (hbdd₁ r hr₁_mem) (hbdd₂ r hr₁_mem)
        linarith
      calc ‖Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)‖
          ≤ K_rem * (‖(r : ℂ)‖ + max ‖u₁ r - u₀‖ ‖u₂ r - u₀‖) * ‖Δu r‖ := h0
        _ ≤ K_rem * ((1 + M) * r) * ‖Δu r‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax hK_rem) (norm_nonneg _)
        _ = K_rem * (1 + M) * r * ‖Δu r‖ := by ring
    have hnl_est : 2 * pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)) ≤
        C_nl * r * φ (Δu r) := by
      have h1 : 2 * pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)) ≤
          2 * |pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r))| := by
        linarith [le_abs_self (pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)))]
      have h2 : 2 * |pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r))| ≤
          2 * (C_φ * ‖Δu r‖ * ‖Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)‖) :=
        mul_le_mul_of_nonneg_left (hpairP_bound _ _) zero_le_two
      have h3 : 2 * (C_φ * ‖Δu r‖ * ‖Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)‖) ≤
          2 * (C_φ * ‖Δu r‖ * (K_rem * (1 + M) * r * ‖Δu r‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΨ_lip (mul_nonneg hC_φ_pos.le (norm_nonneg _)))
          zero_le_two
      have h4 : 2 * (C_φ * ‖Δu r‖ * (K_rem * (1 + M) * r * ‖Δu r‖)) =
          C_nl * r * ‖Δu r‖ ^ 2 := by dsimp [C_nl]; ring
      have h5 : C_nl * r * ‖Δu r‖ ^ 2 ≤ C_nl * r * φ (Δu r) :=
        mul_le_mul_of_nonneg_left (hnorm_sq_le_φ (Δu r)) (mul_nonneg hC_nl_nn hr.1.le)
      exact (((h1.trans h2).trans h3).trans_eq h4).trans h5
    have hψ'_eq : ψ' r = (r ^ 2)⁻¹ *
        (-φ (Δu r) + 2 * pairP (Δu r) (L_op (Δu r)) +
          2 * pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r))) := by
      have hr_ne : r ≠ 0 := hr.1.ne'
      have hinv2 : (r ^ 2)⁻¹ * r = r⁻¹ := by
        rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]
      have halg : ∀ x y : ℝ, -(r ^ 2)⁻¹ * x + r⁻¹ * (2 * y) =
          (r ^ 2)⁻¹ * (-x + 2 * (r * y)) := fun x y => by
        calc -(r ^ 2)⁻¹ * x + r⁻¹ * (2 * y)
            = -(r ^ 2)⁻¹ * x + ((r ^ 2)⁻¹ * r) * (2 * y) := by rw [hinv2]
          _ = (r ^ 2)⁻¹ * (-x + 2 * (r * y)) := by ring
      dsimp only [ψ', φ_traj, φ_traj']
      rw [halg, hpair_scale r (Δu r) (Δu' r), hr_ode, hpair_add]
      ring
    rw [hψ'_eq]
    have hr_Cnl : C_nl * r ≤ 1 / 2 := by
      have hr_bound : r ≤ 1 / (2 * (C_nl + 1)) :=
        hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : C_nl * r ≤ C_nl * (1 / (2 * (C_nl + 1))) :=
        mul_le_mul_of_nonneg_left hr_bound hC_nl_nn
      have h2 : C_nl * (1 / (2 * (C_nl + 1))) ≤ 1 / 2 := by
        have hpos : 0 < 2 * (C_nl + 1) := by linarith
        rw [mul_one_div, div_le_div_iff₀ hpos two_pos]
        linarith
      exact h1.trans h2
    have hsum_neg : -φ (Δu r) + 2 * pairP (Δu r) (L_op (Δu r)) +
        2 * pairP (Δu r) (Ψ ((r : ℂ), u₁ r) - Ψ ((r : ℂ), u₂ r)) ≤
        (-(1 / 2 : ℝ) + C_nl * r) * φ (Δu r) := by
      have hl := hlin_diss (Δu r)
      linarith
    have hbracket_nonpos : (-(1 / 2 : ℝ) + C_nl * r) * φ (Δu r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hφ_nonneg (Δu r))
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg r))
      (hsum_neg.trans hbracket_nonpos)
  have hψ_le_zero := nonpos_of_tendsto_zero_right_of_deriv_nonpos hψ_lim hdψ hψ'_nonpos
  intro r hr
  have hle : r⁻¹ * φ (Δu r) ≤ 0 := hψ_le_zero r hr
  have hge : 0 ≤ r⁻¹ * φ (Δu r) := mul_nonneg (inv_nonneg.mpr hr.1.le) (hφ_nonneg (Δu r))
  have hzero_mul : r⁻¹ * φ (Δu r) = 0 := le_antisymm hle hge
  have hφ_zero : φ (Δu r) = 0 := (mul_eq_zero.mp hzero_mul).resolve_left (inv_ne_zero hr.1.ne')
  have hnorm_sq_zero : ‖Δu r‖ ^ 2 = 0 :=
    le_antisymm ((hnorm_sq_le_φ (Δu r)).trans_eq hφ_zero) (sq_nonneg _)
  have hnorm_zero : ‖Δu r‖ = 0 := sq_eq_zero_iff.mp hnorm_sq_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

end Uniqueness

end Biharmonic
