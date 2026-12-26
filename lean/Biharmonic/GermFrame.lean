-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.GermSystem
public import Biharmonic.Frame
public import Biharmonic.Transport

@[expose] public section
noncomputable section
open Set Filter Metric Matrix
open scoped Topology

namespace Biharmonic
open Mero Orbit
variable {U : Set ℂ} {z c : ℂ} {k : ℂ → ℂ}
  {G : ℂ → Matrix (Fin 3) (Fin 3) ℂ}

def germMatrix (G : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hg : ∀ i j, MeromorphicAt (fun w => G w i j) z) :
    Matrix (Fin 3) (Fin 3) (Local z) := Matrix.of fun i j => germ _ (hg i j)

theorem germMatrix_det (hg : ∀ i j, MeromorphicAt (fun w => G w i j) z)
    (hdet : ∀ᶠ w in 𝓝 z, (G w).det = 1) :
    (germMatrix G hg).det = 1 := by
  let f := (ringAt z).subtype
  let e : (ℂ → ℂ) →+* Germ (𝓝[≠] z) ℂ := Germ.coeRingHom _
  let A : Matrix (Fin 3) (Fin 3) (ℂ → ℂ) := Matrix.of fun i j w => G w i j
  have he : f.mapMatrix (germMatrix G hg) = e.mapMatrix A := rfl
  apply f.injective
  rw [RingHom.map_det, he, ← RingHom.map_det, map_one]
  change Germ.ofFun A.det = (Germ.ofFun (fun _ => (1 : ℂ)) : Germ (𝓝[≠] z) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [hdet.filter_mono nhdsWithin_le_nhds] with w hw
  change (Pi.evalRingHom (fun _ : ℂ => ℂ) w) A.det = 1
  rw [RingHom.map_det]
  exact hw

theorem germMatrix_group (hg : ∀ i j, MeromorphicAt (fun w => G w i j) z)
    (hG : ∀ᶠ w in 𝓝 z, InGroup c (G w)) :
    InGroup (algebraMap ℂ (Local z) c) (germMatrix G hg) := by
  let f := (ringAt z).subtype
  have hgram (i j : Fin 3) : f (gram (algebraMap ℂ (Local z) c) i j) =
      Germ.ofFun (fun _ => gram c i j) := by
    fin_cases i <;> fin_cases j <;> simp [Orbit.gram] <;> rfl
  refine ⟨?_, germMatrix_det hg (hG.mono fun _ hw => hw.det_eq), ?_⟩
  · apply Matrix.ext
    intro i j
    apply f.injective
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, hgram]
    let e : (ℂ → ℂ) →+* Germ (𝓝[≠] z) ℂ := Germ.coeRingHom _
    have he (i j) : f (germMatrix G hg i j) = e (fun w => G w i j) := rfl
    simp only [he]
    change (∑ a, (∑ b, e (fun w => G w b i) * e (fun _ => gram c b a)) *
        e (fun w => G w a j)) = e (fun _ => gram c i j)
    simp only [← map_mul, ← map_sum]
    apply Germ.coe_eq.mpr
    filter_upwards [hG.filter_mono nhdsWithin_le_nhds] with w hw
    simpa only [Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun M => M i j) hw.gram_eq
  · intro hc i
    have hc0 := (map_eq_zero_iff (algebraMap ℂ (Local z)) (algebraMap ℂ (Local z)).injective).mp hc
    have h1 : (1 : Matrix (Fin 3) (Fin 3) (Local z)) i 0 =
        germ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0) analyticAt_const.meromorphicAt := by
      fin_cases i <;> simp [Matrix.one_apply] <;> rfl
    rw [h1]
    apply (Mero.eq_iff (hf := hg i 0)).mpr
    filter_upwards [hG.filter_mono nhdsWithin_le_nhds] with w hw using hw.col_zero hc0 i

theorem germMatrix_action (hg : ∀ i j, MeromorphicAt (fun w => G w i j) z)
    (v : Fin 3 → ℂ) {i : Fin 3} {y : ℂ → ℂ} (hy : MeromorphicAt y z)
    (he : ∀ᶠ w in 𝓝 z, (G w *ᵥ v) i = y w) :
    (germMatrix G hg *ᵥ (fun j => algebraMap ℂ (Local z) (v j))) i = germ y hy := by
  let a : Fin 3 → ℂ → ℂ := fun j w => G w i j * v j
  have ha (j) : MeromorphicAt (a j) z := (hg i j).mul analyticAt_const.meromorphicAt
  change ∑ j, germ (a j) (ha j) = _
  rw [Mero.sum]
  apply Mero.eq_iff.mpr
  exact he.filter_mono nhdsWithin_le_nhds

end Biharmonic
