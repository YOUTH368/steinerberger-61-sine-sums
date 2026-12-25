/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticMixtureUpper
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem fullResWeightedFourth_integrable (q:ℕ) (hq:0<q) :
    Integrable (fun y:ℝ=>|y| * |fullResProfile q y|^4) := by
  have hM : Measurable (fullResProfile q) := by
    unfold fullResProfile
    apply Measurable.tsum
    intro k
    unfold positiveProfile
    exact measurable_const.mul ((cosTailErrorProfile_measurable.comp (by fun_prop)).neg)
  apply ((localLpEnvelope_integrable 4 (by norm_num)).add (localLpEnvelope_integrable 3 (by norm_num))).mono'
  · exact (show Measurable (fun y:ℝ=>|y| * |fullResProfile q y|^4) by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hpow : |fullResProfile q y|^4 ≤ localLpEnvelope 4 y := by
      apply le_of_tendsto ((prefixResProfile_tendsto q hq y hy).abs.pow 4)
      exact Eventually.of_forall (fun N=>by simpa using prefixPower_dom q N 4 hq (by decide) y hy)
    have h := singleMode_weightedEnvelope_le 4 y (by norm_num)
    norm_num at h ⊢
    exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans h

#print axioms fullResWeightedFourth_integrable
end NormalizedQuarticGap
