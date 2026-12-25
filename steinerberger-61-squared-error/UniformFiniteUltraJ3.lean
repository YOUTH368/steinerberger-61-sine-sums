/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraPrefix
import UniformCubeAnchors
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox

attribute [local irreducible] integerGridSum uniformFloor strongL
theorem strongJ3_truncated_cube_lower (M m:ℕ) (hM:48≤M) (hm:m=1∨m=2∨m=4∨m=5) :
    (435:ℝ)/1000 ≤ ∫y,finiteResProfile (prefixModes (M/3)) (fullResWeight 3) y^3*Real.cos (2*Real.pi*((m:ℝ)/3)*y) := by
  have hh := uniform_prefix_cubic_grid_lower 3 312 (Or.inr rfl)
    (Finset.range 624) (uniformLeft 312) (uniformRight 312) ((2*m:ℕ):ℤ)
    (by omega) (by rcases hm with rfl|rfl|rfl|rfl <;> decide)
    (fun i _=>uniform_width 312 i)
    (fun i hi=>by have h:=uniform_bound 312 i (Finset.mem_range.1 hi); omega)
    (fun i _ j _ hij=>uniform_order 312 i j hij) (M/3) (by omega)
  have he : ((2*m:ℕ):ℝ)/6=(m:ℝ)/3 := by push_cast; ring
  norm_num only [Int.cast_natCast] at hh
  rw [he] at hh
  apply le_trans _ hh
  rcases hm with rfl|rfl|rfl|rfl
  · have hx := uniformBox3_1
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_2
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_4
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox3_5
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]



#print axioms strongJ3_truncated_cube_lower
end NormalizedQuarticGap
