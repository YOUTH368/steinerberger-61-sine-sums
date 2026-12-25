/- SPDX-License-Identifier: MIT -/
import UniformCubeFinite
import UniformCubeWeight
import NormalizedQuarticFullCubicQ3
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap
open SineResonance NormalizedQuarticBox SineSquareTail Stein61Rate

theorem uniform_full_cubic_grid_lower (q N:Nat) (hq:q=2∨q=3)
    (s : Finset Nat) (a b : Nat→ℤ) (m:ℤ)
    (hmlo : -96≤m) (hmhi : m≤96)
    (hwidth : ∀i∈s,a i≤b i)
    (hbound : ∀i∈s,-1152≤a i ∧ b i≤1152)
    (horder : ∀i∈s,∀j∈s,i<j→b i≤a j) :
    (integerGridSum s a b (uniformFloor q N) m:ℝ)/((den:ℝ)^3*(6:ℝ)^2) ≤
      ∫ y,fullResProfile q y^3*Real.cos (2*Real.pi*((m:ℝ)/6)*y) := by
  have hq0 : 0<q := by rcases hq with rfl|rfl <;> decide
  apply ge_of_tendsto (fullResCube_tendsto q hq0 ((m:ℝ)/6))
  filter_upwards [eventually_ge_atTop (16:Nat)] with j hj
  apply uniform_finite_cubic_grid_lower q N hq s a b m hmlo hmhi hwidth hbound horder
    (prefixModes j) (fullResWeight q)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ hq0)
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hj⟩)
  intro k _ hk
  rcases hq with rfl|rfl
  · simpa only [if_pos rfl,if_true,Nat.cast_ofNat,show (4:ℝ)*2^2=16 by norm_num] using fullResWeight_q2_strong_floor k hk
  · simpa only [if_neg (by decide : 3≠2),Nat.cast_ofNat,show (4:ℝ)*3^2=36 by norm_num] using fullResWeight_q3_floor k hk

#print axioms uniform_full_cubic_grid_lower
end NormalizedQuarticGap
