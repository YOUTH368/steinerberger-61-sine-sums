/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset
open scoped BigOperators
namespace SineLargePower


theorem exp_neg_large_cut (a:ℝ) (ha:3≤a) :
    Real.exp (-a)≤1/6 := by
  have h1 : (2:ℝ)<Real.exp 1 := (by norm_num : (2:ℝ)<2.7182818283).trans Real.exp_one_gt_d9
  have h3 : (8:ℝ)<Real.exp 3 := by
    have h := pow_lt_pow_left₀ h1 (by norm_num : (0:ℝ)≤2) (by decide : (3:ℕ)≠0)
    norm_num at h
    exact h
  have hE : (6:ℝ)<Real.exp a := (by linarith : (6:ℝ)<Real.exp 3).trans_le (Real.exp_le_exp.mpr ha)
  rw [Real.exp_neg,←one_div]
  exact (one_div_lt_one_div_of_lt (by norm_num) hE).le

theorem exp_neg_seven_halves_lower : (1/40:ℝ)<Real.exp (-(7/2:ℝ)) := by
  have he : Real.exp (7/2:ℝ)^2=Real.exp 1^7 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp 1<11/4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hp := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by decide : (7:ℕ)≠0)
  have hp' : Real.exp (7/2:ℝ)^2<(40:ℝ)^2 := by
    rw [he]
    exact hp.trans (by norm_num)
  have hE := (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ)≠0)).mp hp'
  rw [Real.exp_neg,←one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos _) hE

theorem exp_neg_twentyfive_eighths_lower : (1/23:ℝ)<Real.exp (-(25/8:ℝ)) := by
  have he : Real.exp (25/8:ℝ)^8=Real.exp 1^25 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp 1<2719/1000 := Real.exp_one_lt_d9.trans (by norm_num)
  have hp := pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by decide : (25:ℕ)≠0)
  have hp' : Real.exp (25/8:ℝ)^8<(23:ℝ)^8 := by
    rw [he]
    exact hp.trans (by norm_num)
  have hE := (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (8:ℕ)≠0)).mp hp'
  rw [Real.exp_neg,←one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos _) hE

theorem signed_cosine_tail_factorial (n:ℕ) (hn:7≤n) :
    2*(3/2:ℝ)^n+2/((n:ℝ)-1)≤(n.factorial:ℝ)/120 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hN : (7:ℝ)≤n := by exact_mod_cast hn
    have hP : 0≤(3/2:ℝ)^n := by positivity
    have hD : (2:ℝ)/(n:ℝ)≤2/((n:ℝ)-1) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hD0 : 0≤(2:ℝ)/((n:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    have hM := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤(n:ℝ)+1)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    have hP' := mul_le_mul_of_nonneg_right (show (3:ℝ)≤2*((n:ℝ)+1) by linarith) hP
    have hD' := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(n:ℝ)+1 by linarith) hD0
    rw [show (n:ℝ)+1-1=n by ring]
    nlinarith only [hM,hP',hD',hD]


end SineLargePower
#print axioms SineLargePower.exp_neg_large_cut
#print axioms SineLargePower.exp_neg_seven_halves_lower
#print axioms SineLargePower.exp_neg_twentyfive_eighths_lower
#print axioms SineLargePower.signed_cosine_tail_factorial
