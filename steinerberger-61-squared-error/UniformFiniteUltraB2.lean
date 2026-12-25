/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraBBase
import UniformFiniteUltraJ2
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox
theorem truncatedB_two_uniform_margin (M:ℕ) (hM:32≤M) : (562:ℝ)/1000000≤truncatedB M 2 := by
  have h := truncatedB_lower_by_uniform_cubes M 2 (by decide) ({0,2,4,6}:Finset ℕ)
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> exact Finset.mem_range.2 (by omega))
    (3/22) (462/1000) (by norm_num) (by norm_num) qWeightMass_two_lower
    (by intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk; rcases hk with rfl|rfl|rfl|rfl <;> decide)
    (by intro k hk; apply strongJ2_truncated_cube_lower M (k+1) hM; simp only [Finset.mem_insert,Finset.mem_singleton] at hk;
        rcases hk with rfl|rfl|rfl|rfl <;> decide)
  norm_num [Finset.sum_insert,Finset.sum_singleton] at h
  linarith

theorem truncatedB_two_ultra_lower (M:ℕ) (hM:32≤M) :
    (560:ℝ)/1000000≤truncatedB M 2 :=
  (by norm_num : (560:ℝ)/1000000≤562/1000000).trans (truncatedB_two_uniform_margin M hM)


#print axioms truncatedB_two_uniform_margin
#print axioms truncatedB_two_ultra_lower
end NormalizedQuarticGap
