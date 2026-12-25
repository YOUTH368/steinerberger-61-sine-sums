/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraBBase
import UniformFiniteUltraJ3
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox
theorem truncatedB_three_uniform_margin (M:ℕ) (hM:48≤M) : (309:ℝ)/10000000≤truncatedB M 3 := by
  have h := truncatedB_lower_by_uniform_cubes M 3 (by decide) ({0,1,3,4}:Finset ℕ)
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> exact Finset.mem_range.2 (by omega))
    (157/2700) (435/1000) (by norm_num) (by norm_num) qWeightMass_three_lower
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> decide)
    (by intro k hk; apply strongJ3_truncated_cube_lower M (k+1) hM; simp only [Finset.mem_insert,Finset.mem_singleton] at hk;
        rcases hk with rfl|rfl|rfl|rfl <;> decide)
  norm_num [Finset.sum_insert,Finset.sum_singleton] at h
  linarith


theorem truncatedB_three_ultra_lower (M:ℕ) (hM:48≤M) :
    (308:ℝ)/10000000≤truncatedB M 3 :=
  (by norm_num : (308:ℝ)/10000000≤309/10000000).trans (truncatedB_three_uniform_margin M hM)


#print axioms truncatedB_three_uniform_margin
#print axioms truncatedB_three_ultra_lower
end NormalizedQuarticGap
