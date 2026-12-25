/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginLipschitzWeighted
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace NormalizedQuarticGap

/-- The logarithmic origin singularity is outside this interval; the true
    origin profile is quantitatively Lipschitz on every closed positive interval. -/
theorem originProfile_continuousOn_Icc (a b : ℝ) (ha : 0 < a) :
    ContinuousOn originProfile (Icc a b) := by
  let K : ℝ≥0 := ⟨2/a,by positivity⟩
  have H : LipschitzOnWith K originProfile (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    change |originProfile x-originProfile y| ≤ (2/a)*|x-y|
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (originProfile x),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hx0 : 0 < x := ha.trans_le hx.1
      refine (originProfile_relative_difference_le x y hx0 hxy).trans ?_
      calc
        2*(y-x)/x ≤ 2*(y-x)/a :=
          div_le_div_of_nonneg_left (by positivity) ha hx.1
        _ = 2/a*(y-x) := by ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hy0 : 0 < y := ha.trans_le hy.1
      refine (originProfile_relative_difference_le y x hy0 hyx).trans ?_
      calc
        2*(x-y)/y ≤ 2*(x-y)/a :=
          div_le_div_of_nonneg_left (by positivity) ha hy.1
        _ = 2/a*(x-y) := by ring
  exact H.continuousOn

theorem originWeightedFourth_intervalIntegrable (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => x*(originProfile x)^4) volume a b := by
  have hc := originProfile_continuousOn_Icc a b ha
  have hw : ContinuousOn (fun x=>x*(originProfile x)^4) (Icc a b) :=
    continuous_id.continuousOn.mul (hc.pow 4)
  exact ContinuousOn.intervalIntegrable_of_Icc hab hw

theorem originWeightedAbsFourth_intervalIntegrable (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => x*|originProfile x|^4) volume a b := by
  have hc := originProfile_continuousOn_Icc a b ha
  have hw : ContinuousOn (fun x=>x*|originProfile x|^4) (Icc a b) :=
    continuous_id.continuousOn.mul (hc.abs.pow 4)
  exact ContinuousOn.intervalIntegrable_of_Icc hab hw

#print axioms originWeightedAbsFourth_intervalIntegrable
#print axioms originProfile_continuousOn_Icc
#print axioms originWeightedFourth_intervalIntegrable
end NormalizedQuarticGap
