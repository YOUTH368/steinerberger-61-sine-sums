/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginNearViaGeneric
import NormalizedQuarticOriginMomentIntegrable
import NormalizedQuarticOriginMomentScaleActual
import NormalizedQuarticFullWeightedConvergence
import NormalizedQuarticOriginTailViaGeneric
import NormalizedQuarticWeightedSharperCombine
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace NormalizedQuarticGap

/-- Once the actual middle weighted integral is certified, the
true denominator-one first moment is strictly below the target. -/
theorem actualFirst_one_from_middle_16
    (hmid:(∫ x in (1/4096:ℝ)..16,x*|originProfile x|^4)<219/100) :
    actualFirst 1 < (59/50000:ℝ) := by
  have h := weightedQuartic_whole_from_sharper_caps originProfile
    originWeighted_positive_integrable originLogCutoff.1 originProfile_near_cutoff
    hmid (fun x hx=>originProfile_sharper_tail x hx.le)
  unfold actualFirst
  rw [actualFirst_one_eq_originIntegral]
  linarith

theorem truncatedFirst_one_eventually_from_middle_16
    (hmid:(∫ x in (1/4096:ℝ)..16,x*|originProfile x|^4)<219/100) :
    ∀ᶠ M in atTop, truncatedFirst M 1 < (59/50000:ℝ) := by
  exact truncatedFirst_tendsto_one (Iio_mem_nhds (actualFirst_one_from_middle_16 hmid))

#print axioms actualFirst_one_from_middle_16
#print axioms truncatedFirst_one_eventually_from_middle_16
end NormalizedQuarticGap
