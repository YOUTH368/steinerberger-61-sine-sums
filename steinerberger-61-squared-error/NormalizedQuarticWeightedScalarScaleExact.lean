/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedScalarPos
import WeightedEvenScaleCap
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem scalarProfile_weighted_L4 :
    (∫ y,|y| * |cosTailErrorProfile y|^4) ≤ 1/5 :=
  weightedEvenScale_cap (fun y=>|cosTailErrorProfile y|^4)
    (fun y=>congrArg (fun z : ℝ=>|z|^4) (scalarProfile_even y)) Real.pi
    ((by norm_num : (157/50:ℝ) ≤ 3.1415).trans Real.pi_gt_d4.le)
    scalarWeighted_positive_upper

#print axioms scalarProfile_weighted_L4
end NormalizedQuarticGap
