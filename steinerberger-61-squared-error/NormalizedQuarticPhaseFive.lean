/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

def phaseFive (x : ℝ) : ℝ := Real.sin (5*x)/Real.sin x

theorem sin_five_factor (x : ℝ) :
    Real.sin (5*x)=Real.sin x*(1+2*Real.cos (2*x)+2*Real.cos (4*x)) := by
  have h₂ := Real.two_mul_sin_mul_cos x (2*x)
  rw [show x-2*x= -x by ring,Real.sin_neg,show x+2*x=3*x by ring] at h₂
  have h₄ := Real.two_mul_sin_mul_cos x (4*x)
  rw [show x-4*x= -(3*x) by ring,Real.sin_neg,show x+4*x=5*x by ring] at h₄
  nlinarith

theorem phaseFive_abs_le (x : ℝ) : |phaseFive x|≤5 := by
  by_cases hx : Real.sin x=0
  · simp [phaseFive,hx]
  · unfold phaseFive
    rw [abs_div,(div_le_iff₀ (abs_pos.mpr hx)),sin_five_factor,abs_mul,mul_comm (5:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith [Real.neg_one_le_cos (2*x),Real.neg_one_le_cos (4*x)],
      by linarith [Real.cos_le_one (2*x),Real.cos_le_one (4*x)]⟩

theorem phaseFive_q2 (r : ℕ) (h : Real.sin ((r:ℝ)*Real.pi/2)≠0) :
    phaseFive ((r:ℝ)*Real.pi/2)=1 := by
  unfold phaseFive
  rw [show 5*((r:ℝ)*Real.pi/2)=((r:ℝ)*Real.pi/2)+(r:ℝ)*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi,div_self h]

theorem phaseFive_q3 (r : ℕ) (h : Real.sin ((r:ℝ)*Real.pi/3)≠0) :
    phaseFive ((r:ℝ)*Real.pi/3)= -1 := by
  unfold phaseFive
  rw [show 5*((r:ℝ)*Real.pi/3)=(r:ℝ)*(2*Real.pi)-((r:ℝ)*Real.pi/3) by ring,
    Real.sin_nat_mul_two_pi_sub,neg_div,div_self h]

theorem phaseFive_q4 (r : ℕ) : |phaseFive ((r:ℝ)*Real.pi/4)|≤1 := by
  unfold phaseFive
  by_cases h : Real.sin ((r:ℝ)*Real.pi/4)=0
  · simp [h]
  · rw [show 5*((r:ℝ)*Real.pi/4)=((r:ℝ)*Real.pi/4)+(r:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi, mul_div_assoc,div_self h,mul_one,abs_pow,abs_neg,abs_one,one_pow]

theorem phaseFive_q5 (r : ℕ) : phaseFive ((r:ℝ)*Real.pi/5)=0 := by
  unfold phaseFive
  rw [show 5*((r:ℝ)*Real.pi/5)=(r:ℝ)*Real.pi by ring,Real.sin_nat_mul_pi,zero_div]

theorem phaseFive_q6 (r : ℕ) : |phaseFive ((r:ℝ)*Real.pi/6)|≤1 := by
  unfold phaseFive
  by_cases h : Real.sin ((r:ℝ)*Real.pi/6)=0
  · simp [h]
  · rw [show 5*((r:ℝ)*Real.pi/6)=(r:ℝ)*Real.pi-((r:ℝ)*Real.pi/6) by ring,
      Real.sin_nat_mul_pi_sub, neg_div, mul_div_assoc,div_self h,mul_one,abs_neg,abs_pow,
      abs_neg,abs_one,one_pow]

#print axioms phaseFive_abs_le
#print axioms phaseFive_q2
#print axioms phaseFive_q3
#print axioms phaseFive_q4
#print axioms phaseFive_q5
#print axioms phaseFive_q6
end NormalizedQuarticGap
