/- SPDX-License-Identifier: MIT -/
import UniformCubeActual
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox

attribute [local irreducible] integerGridSum uniformFloor strongL
/-- The concrete radix grid bounds already apply to every normalized finite
prefix containing the first sixteen resonant modes. -/
theorem uniform_prefix_cubic_grid_lower (q N:Nat) (hq:q=2∨q=3)
    (s : Finset Nat) (a b : Nat→ℤ) (m:ℤ)
    (hmlo : -96≤m) (hmhi : m≤96)
    (hwidth : ∀i∈s,a i≤b i)
    (hbound : ∀i∈s,-1152≤a i ∧ b i≤1152)
    (horder : ∀i∈s,∀j∈s,i<j→b i≤a j)
    (j:ℕ) (hj : 16≤j) :
    (integerGridSum s a b (uniformFloor q N) m:ℝ)/((den:ℝ)^3*(6:ℝ)^2) ≤
      ∫ y,finiteResProfile (prefixModes j) (fullResWeight q) y^3*Real.cos (2*Real.pi*((m:ℝ)/6)*y) := by
  have hq0 : 0<q := by rcases hq with rfl|rfl <;> decide
  apply uniform_finite_cubic_grid_lower q N hq s a b m hmlo hmhi hwidth hbound horder
    (prefixModes j) (fullResWeight q)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ hq0)
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hj⟩)
  intro k _ hk
  rcases hq with rfl|rfl
  · simpa only [if_pos rfl,if_true,Nat.cast_ofNat,show (4:ℝ)*2^2=16 by norm_num] using fullResWeight_q2_strong_floor k hk
  · simpa only [if_neg (by decide : 3≠2),Nat.cast_ofNat,show (4:ℝ)*3^2=36 by norm_num] using fullResWeight_q3_floor k hk


#print axioms uniform_prefix_cubic_grid_lower
end NormalizedQuarticGap
