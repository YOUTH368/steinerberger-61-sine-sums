/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Even microscopic correction ratio for the third residue shift. -/
def phaseSeven (x:ℝ) : ℝ := Real.sin (7*x)/Real.sin x

theorem sin_seven_factor (x:ℝ) :
    Real.sin (7*x)=Real.sin x*(1+2*Real.cos (2*x)+2*Real.cos (4*x)+2*Real.cos (6*x)) := by
  have h₂:=Real.two_mul_sin_mul_cos x (2*x)
  rw [show x-2*x= -x by ring,Real.sin_neg,show x+2*x=3*x by ring] at h₂
  have h₄:=Real.two_mul_sin_mul_cos x (4*x)
  rw [show x-4*x= -(3*x) by ring,Real.sin_neg,show x+4*x=5*x by ring] at h₄
  have h₆:=Real.two_mul_sin_mul_cos x (6*x)
  rw [show x-6*x= -(5*x) by ring,Real.sin_neg,show x+6*x=7*x by ring] at h₆
  nlinarith

theorem phaseSeven_abs_le (x:ℝ) : |phaseSeven x|≤7 := by
  by_cases hx:Real.sin x=0
  · simp [phaseSeven,hx]
  · unfold phaseSeven
    rw [abs_div,(div_le_iff₀ (abs_pos.mpr hx)),sin_seven_factor,abs_mul,mul_comm (7:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith [Real.neg_one_le_cos (2*x),Real.neg_one_le_cos (4*x),Real.neg_one_le_cos (6*x)],
      by linarith [Real.cos_le_one (2*x),Real.cos_le_one (4*x),Real.cos_le_one (6*x)]⟩

theorem phaseSeven_q2 (r:ℕ) (hr:Real.sin ((r:ℝ)*Real.pi/2)≠0) :
    phaseSeven ((r:ℝ)*Real.pi/2)= -1 := by
  unfold phaseSeven
  rw [show 7*((r:ℝ)*Real.pi/2)=((2*r:ℕ):ℝ)*(2*Real.pi)-((r:ℝ)*Real.pi/2) by push_cast; ring,
    Real.sin_nat_mul_two_pi_sub,neg_div,div_self hr]

theorem phaseSeven_q3 (r:ℕ) (hr:Real.sin ((r:ℝ)*Real.pi/3)≠0) :
    phaseSeven ((r:ℝ)*Real.pi/3)=1 := by
  unfold phaseSeven
  rw [show 7*((r:ℝ)*Real.pi/3)=((r:ℝ)*Real.pi/3)+(r:ℝ)*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi,div_self hr]

theorem phaseSeven_q4 (r:ℕ) : |phaseSeven ((r:ℝ)*Real.pi/4)|≤1 := by
  unfold phaseSeven
  by_cases hr:Real.sin ((r:ℝ)*Real.pi/4)=0
  · simp [hr]
  · rw [show 7*((r:ℝ)*Real.pi/4)=(r:ℝ)*(2*Real.pi)-((r:ℝ)*Real.pi/4) by ring,
      Real.sin_nat_mul_two_pi_sub,neg_div,div_self hr]
    norm_num

theorem phaseSeven_q5 (r:ℕ) : |phaseSeven ((r:ℝ)*Real.pi/5)|≤2 := by
  unfold phaseSeven
  by_cases hr:Real.sin ((r:ℝ)*Real.pi/5)=0
  · simp [hr]
  · rw [show 7*((r:ℝ)*Real.pi/5)=2*((r:ℝ)*Real.pi/5)+(r:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      Real.sin_two_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [div_le_iff₀ (abs_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (by ring)

theorem phaseSeven_q6 (r:ℕ) : |phaseSeven ((r:ℝ)*Real.pi/6)|≤1 := by
  unfold phaseSeven
  by_cases hr:Real.sin ((r:ℝ)*Real.pi/6)=0
  · simp [hr]
  · rw [show 7*((r:ℝ)*Real.pi/6)=((r:ℝ)*Real.pi/6)+(r:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      div_self (abs_ne_zero.mpr hr)]

theorem phaseSeven_q7 (r:ℕ) : phaseSeven ((r:ℝ)*Real.pi/7)=0 := by
  unfold phaseSeven
  rw [show 7*((r:ℝ)*Real.pi/7)=(r:ℝ)*Real.pi by ring,Real.sin_nat_mul_pi,zero_div]

theorem phaseSeven_q8 (r:ℕ) : |phaseSeven ((r:ℝ)*Real.pi/8)|≤1 := by
  unfold phaseSeven
  by_cases hr:Real.sin ((r:ℝ)*Real.pi/8)=0
  · simp [hr]
  · rw [show 7*((r:ℝ)*Real.pi/8)=(-((r:ℝ)*Real.pi/8))+(r:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi,Real.sin_neg,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_neg,
      div_self (abs_ne_zero.mpr hr)]

#print axioms phaseSeven_abs_le
#print axioms phaseSeven_q2
#print axioms phaseSeven_q3
#print axioms phaseSeven_q4
#print axioms phaseSeven_q5
#print axioms phaseSeven_q6
#print axioms phaseSeven_q7
#print axioms phaseSeven_q8
end NormalizedQuarticGap
