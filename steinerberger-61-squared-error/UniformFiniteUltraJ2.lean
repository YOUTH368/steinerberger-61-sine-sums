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
theorem strongJ2_truncated_cube_lower (M m:ℕ) (hM:32≤M) (hm:m=1∨m=3∨m=5∨m=7) :
    (462:ℝ)/1000 ≤ ∫y,finiteResProfile (prefixModes (M/2)) (fullResWeight 2) y^3*Real.cos (2*Real.pi*((m:ℝ)/2)*y) := by
  have hh := uniform_prefix_cubic_grid_lower 2 336 (Or.inl rfl)
    (Finset.range 672) (uniformLeft 336) (uniformRight 336) ((3*m:ℕ):ℤ)
    (by omega) (by rcases hm with rfl|rfl|rfl|rfl <;> decide)
    (fun i _=>uniform_width 336 i)
    (fun i hi=>by have h:=uniform_bound 336 i (Finset.mem_range.1 hi); omega)
    (fun i _ j _ hij=>uniform_order 336 i j hij) (M/2) (by omega)
  have he : ((3*m:ℕ):ℝ)/6=(m:ℝ)/2 := by push_cast; ring
  norm_num only [Int.cast_natCast] at hh
  rw [he] at hh
  apply le_trans _ hh
  rcases hm with rfl|rfl|rfl|rfl
  · have hx := uniformBox2_1
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_3
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_5
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]
  · have hx := uniformBox2_7
    norm_num at hx ⊢
    rw [hx]
    norm_num [den]


#print axioms strongJ2_truncated_cube_lower
end NormalizedQuarticGap
