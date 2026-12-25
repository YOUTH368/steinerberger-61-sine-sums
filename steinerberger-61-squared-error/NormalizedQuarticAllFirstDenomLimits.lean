/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullWeightedConvergence
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

/-- All actual denominator first moments converge through increasing prefixes. -/
theorem truncatedFirst_tendsto (q : ℕ) (hq : 0<q) :
    Tendsto (fun M=>truncatedFirst M q) atTop (𝓝 (actualFirst q)) := by
  have ht : Tendsto (fun M:ℕ=>M/q) atTop atTop := by
    refine tendsto_atTop.2 (fun b=>?_ )
    filter_upwards [eventually_ge_atTop (b*q)] with a ha
    exact (Nat.le_div_iff_mul_le hq).2 ha
  simp_rw [truncatedFirst_scaling _ q hq,actualFirst_scaling q hq]
  exact ((fullResWeightedFourth_tendsto q hq).comp ht).const_mul _

#print axioms truncatedFirst_tendsto
end NormalizedQuarticGap
