/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticScalarMoments
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap SineResonance SineSquareTail Stein61Rate

/-- Exact uniform scalar envelope used by the p≥8 paper comparison. -/
theorem log_two_pi_lower : (7/4:ℝ)<Real.log (2*Real.pi) := by
  have hh : Real.exp (7/4:ℝ)<6 := by
    have he : Real.exp (7/4:ℝ)^4=Real.exp 1^7 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      norm_num
    have h1 : Real.exp 1<11/4 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : (7:ℕ)≠0)
    have h3 : Real.exp (7/4:ℝ)^4<(6:ℝ)^4 := by rw [he]; exact h2.trans (by norm_num)
    exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (4:ℕ)≠0)).mp h3
  rw [←Real.log_exp (7/4:ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (hh.trans (by linarith [Real.pi_gt_three]))

theorem scalar_profile_log_envelope (y:ℝ) (hy:y≠0) :
    |cosTailErrorProfile y|≤max (-Real.log |y|-2) 1 := by
  have hY : 0 < |y| := abs_pos.mpr hy
  have hAbs : cosTailErrorProfile |y|=cosTailErrorProfile y := by
    by_cases h:0≤y
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),scalarProfile_even]
  rw [←hAbs]
  by_cases h:2*Real.pi*|y|≤1
  · have hh := profile_near_bounds |y| hY.le h (by positivity)
    rw [Real.log_mul (by positivity : (2*Real.pi:ℝ)≠0) hY.ne'] at hh
    rw [←abs_neg]
    apply abs_le.mpr
    constructor
    · linarith [le_max_right (-Real.log |y|-2) (1:ℝ),hh.1]
    · linarith [le_max_left (-Real.log |y|-2) (1:ℝ),hh.2,log_two_pi_lower]
  · by_cases h2:2*Real.pi*|y|≤2
    · exact (profile_middle_bound |y| hY.le (by linarith) h2).trans
        (by linarith [le_max_right (-Real.log |y|-2) (1:ℝ)])
    · have hf := actual_positive_profile_abs_far |y| (abs_ne_zero.mpr hy)
      rw [abs_of_nonneg hY.le] at hf
      have h' : (1:ℝ)/(Real.pi*|y|)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith)
      exact (hf.trans h').trans (le_max_right _ _)


#print axioms log_two_pi_lower
#print axioms scalar_profile_log_envelope
end SineLargePower
