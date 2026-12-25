/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticScalarMoments
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap SineResonance SineSquareTail Stein61Rate

/-- Stronger than the old asymptotic 19 n! bound: the exact scalar
profile estimate already controls every integer power n≥3 by n!. -/
theorem scalar_integral_factorial (n:ℕ) (hn:3≤n) :
    (∫ y,|cosTailErrorProfile y|^n)≤(n.factorial:ℝ) := by
  have hN : (3:ℝ)≤n := by exact_mod_cast hn
  have hA : Real.exp (-(1/4:ℝ))≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpA : (3/5:ℝ)^n≤1 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/5) (by norm_num : (3/5:ℝ)≤1) n
  have hpB : (4/5:ℝ)^n≤1 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)≤1) n
  have hD : (2:ℝ)/((n:ℝ)-1)≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hM := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ)≤n.factorial)
  refine (scalarProfile_integral_upper n (by omega)).trans ?_
  apply (div_le_iff₀ Real.pi_pos).2
  have hSix : (6:ℝ)≤n.factorial := by
    have h := Nat.factorial_le hn
    norm_num at h
    exact_mod_cast h
  have hpi := Real.pi_gt_three
  have hP := mul_le_mul_of_nonneg_right hpi.le (by positivity : (0:ℝ)≤n.factorial)
  linarith

/-- For every n≥7 the already exact scalar moment estimate sharpens
the earlier n! envelope by more than a factor of three. -/
theorem scalar_integral_factorial_sharp (n:ℕ) (hn:7≤n) :
    (∫ y,|cosTailErrorProfile y|^n)≤(3/10:ℝ)*(n.factorial:ℝ) := by
  have hN : (7:ℝ)≤n := by exact_mod_cast hn
  have hA : Real.exp (-(1/4:ℝ))≤4/5 := by
    rw [Real.exp_neg,←one_div]
    have hh := Real.add_one_lt_exp (by norm_num : (1/4:ℝ)≠0)
    have hh' : (5/4:ℝ)<Real.exp (1/4) := by linarith
    have h2 := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5/4) hh'
    norm_num at h2
    simpa only [one_div] using h2.le
  have hpA : (3/5:ℝ)^n≤1 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/5) (by norm_num : (3/5:ℝ)≤1) n
  have hpB : (4/5:ℝ)^n≤1 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) (by norm_num : (4/5:ℝ)≤1) n
  have hD : (2:ℝ)/((n:ℝ)-1)≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hM := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ)≤n.factorial)
  refine (scalarProfile_integral_upper n (by omega)).trans ?_
  apply (div_le_iff₀ Real.pi_pos).2
  have hF : (5040:ℝ)≤n.factorial := by
    have h := Nat.factorial_le hn
    norm_num at h
    exact_mod_cast h
  have hP := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity : (0:ℝ)≤(3/10)*(n.factorial:ℝ))
  linarith


#print axioms scalar_integral_factorial
#print axioms scalar_integral_factorial_sharp
end SineLargePower
