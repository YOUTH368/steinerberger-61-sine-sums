/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticScalarMoments
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap SineResonance SineSquareTail Stein61Rate

theorem exp_neg_quarter_upper : Real.exp (-(1/4:ℝ))≤39/50 := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1/4 by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  have h' : (50/39:ℝ)<Real.exp (1/4) := by linarith
  rw [Real.exp_neg,←one_div]
  have h2 := one_div_lt_one_div_of_lt (show (0:ℝ)<50/39 by norm_num) h'
  norm_num at h2
  simpa only [one_div] using h2.le

theorem scalar_integral_factorial_six (n:ℕ) (hn:n=5∨n=6) :
    (∫ y,|cosTailErrorProfile y|^n)≤(51/200:ℝ)*(n.factorial:ℝ) := by
  refine (scalarProfile_integral_upper n (by rcases hn with rfl|rfl <;> decide)).trans ?_
  apply (div_le_iff₀ Real.pi_pos).2
  rcases hn with rfl|rfl
  · norm_num
    linarith [exp_neg_quarter_upper,Real.pi_gt_d4]
  · norm_num
    linarith [exp_neg_quarter_upper,Real.pi_gt_d4]

#print axioms scalar_integral_factorial_six
end SineLargePower
