/- SPDX-License-Identifier: MIT -/
import QuarticProfileSharperFar
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem actualScaledScalar_sharper_tail_16 (z:ℝ) (hz:16≤z) :
    |cosTailErrorProfile (z/(2*Real.pi))|≤(9/8:ℝ)/z := by
  have hz0 : 0<z := by linarith
  refine (actual_positive_profile_scaled_abs_sharper_far z hz0).trans ?_
  have hsmall : (2:ℝ)/z≤1/8 := (div_le_iff₀ hz0).2 (by linarith)
  have he : (2:ℝ)/z^2≤(1/8:ℝ)/z := by
    simpa only [div_div,←pow_two] using div_le_div_of_nonneg_right hsmall hz0.le
  rw [show (9/8:ℝ)/z=1/z+(1/8:ℝ)/z by ring]
  linarith

#print axioms actualScaledScalar_sharper_tail_16
end NormalizedQuarticGap
