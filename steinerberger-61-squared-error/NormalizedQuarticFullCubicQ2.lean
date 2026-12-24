/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullCubicQ3
import NormalizedQuarticActualBoxQ2
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap
open SineResonance NormalizedQuarticBox SineSquareTail Stein61Rate
theorem fullResCube_q2_lower :
    (1/10:ℝ)≤∫ y,fullResProfile 2 y^3*Real.cos (2*Real.pi*(1/2)*y) := by
  apply ge_of_tendsto (fullResCube_tendsto 2 (by decide) (1/2))
  filter_upwards [eventually_ge_atTop (130:ℕ)] with N hN
  exact (actual_finite_q2_cubic_lower (prefixModes N) (fullResWeight 2)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ (by decide))
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hN⟩)
    (fun k _ hk=>fullResWeight_q2_floor k hk)).le


#print axioms fullResCube_q2_lower
end NormalizedQuarticGap
