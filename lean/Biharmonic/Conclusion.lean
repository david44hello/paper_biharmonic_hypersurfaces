-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module
public import Biharmonic.Boundedness
public import Biharmonic.Removal
public import Biharmonic.MatrixReduction
public import Biharmonic.LinearExistence
public import Biharmonic.BriotExistence
public import Biharmonic.CurveBridge

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology
namespace Biharmonic

/-- Section 5. Radial decay implies extension across the boundary point. -/
theorem removal_from_decay (bb : BriotBouquetExistence) (m : ℕ) : RemovalFromDecay m := by
  intro c L k X p e R hR he s hd
  obtain ⟨M, hb⟩ := s.bounded_of_decay hR he hd
  have hb' : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖k (p + e * (r : ℂ))‖ ≤ M := by
    simpa only [radialK, norm_mul, he, one_mul] using hb
  apply extendsAt_of_exists_radial_limits bb he hR s ⟨M, hb'⟩
  intro i
  obtain ⟨hy, ht, hn, hne⟩ := tendsto_radialTriple_of_bounded s hR he hd hb i
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  refine ⟨radialYStar X p e i, e⁻¹ * radialTStar X p e i, e⁻¹ * radialNStar X p e i,
    hy, ?_, ?_, fun h => mul_ne_zero (inv_ne_zero he0) (hne h)⟩
  · exact (ht.const_mul e⁻¹).congr fun r => inv_mul_cancel_left₀ he0 _
  · exact (hn.const_mul e⁻¹).congr fun r => inv_mul_cancel_left₀ he0 _

theorem rigidity : ODERigidity :=
  ode_of_removal linearContinuation fundamentalBasis
    (fun m _ => removal_from_decay briotBouquetExistence m)

theorem no_matrix_path : NoMatrixPath :=
  noMatrixPath_of_odeRigidity rigidity

end Biharmonic
