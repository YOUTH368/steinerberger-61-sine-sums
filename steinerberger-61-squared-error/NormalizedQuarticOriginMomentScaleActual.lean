/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginGenericScaleLite
import NormalizedQuarticOriginProfile
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem originScalarProfile_even_local (y:ℝ) :
    cosTailErrorProfile (-y)=cosTailErrorProfile y := by
  unfold cosTailErrorProfile
  simp only [mul_neg,abs_neg]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht:t=0
  · simp [ht,rescaledCosDiff]
  · rw [rescaledCosDiff_eq_quotient _ _ ht,rescaledCosDiff_eq_quotient _ _ ht,neg_mul,Real.cos_neg]

theorem originResProfile_even (y:ℝ) : actualResProfile 1 (-y)=actualResProfile 1 y := by
  unfold actualResProfile
  apply tsum_congr
  intro k
  unfold positiveProfile
  rw [show ((1*(k+1):ℕ):ℝ)*(-y)=-(((1*(k+1):ℕ):ℝ)*y) by ring,
    originScalarProfile_even_local]

theorem actualFirst_one_eq_originIntegral :
    (∫ y:ℝ,|y| * actualResProfile 1 y^4)=(∫ x in Set.Ioi (0:ℝ),x * |originProfile x|^4)/(2*Real.pi^6) := by
  rw [weightedFourth_even_scale (actualResProfile 1) originResProfile_even
    (2*Real.pi) Real.pi (by positivity) Real.pi_pos]
  change (2/((2*Real.pi)^2*Real.pi^4))*(∫ x in Ioi (0:ℝ),x*|originProfile x|^4)=_
  field_simp [Real.pi_ne_zero]

#print axioms actualFirst_one_eq_originIntegral
end NormalizedQuarticGap
