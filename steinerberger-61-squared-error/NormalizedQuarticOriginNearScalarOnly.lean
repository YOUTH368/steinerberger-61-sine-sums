/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticProfileLocal
import QuarticProfileSharpBounds
import Mathlib.Analysis.Complex.ExponentialBounds
set_option warningAsError true
noncomputable section
open Set
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem actualScaledScalar_near_envelope (z y:ℝ) (hz:0<z) (hzy:z≤y)
    (hlog:1≤-Real.log z) :
    |cosTailErrorProfile (y/(2*Real.pi))|≤-Real.log z+1 := by
  have hy := hz.trans_le hzy
  by_cases h1:y≤1
  · have hys : 0<y/(2*Real.pi) := by positivity
    have he : 2*Real.pi*(y/(2*Real.pi))=y := by field_simp
    have hh := profile_near_bounds (y/(2*Real.pi)) hys.le (by rw [he]; exact h1) (by rw [he]; exact hy)
    rw [he] at hh
    have hl := Real.log_le_log hz hzy
    rw [←abs_neg]
    exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · have h := actual_positive_profile_abs_far (y/(2*Real.pi)) (by positivity : y/(2*Real.pi)≠0)
    rw [abs_of_pos (by positivity : 0<y/(2*Real.pi)),
      show Real.pi*(y/(2*Real.pi))=y/2 by field_simp] at h
    have hdiv : (1:ℝ)/(y/2) = 2/y := by field_simp
    rw [hdiv] at h
    refine h.trans ?_
    have hh := div_le_self (by norm_num : (0:ℝ)≤2) (le_of_not_ge h1)
    linarith

theorem originLogCutoff :
    -Real.log (1/4096:ℝ)+1≤10 ∧ 1≤-Real.log (1/4096:ℝ) := by
  have hL : (69/100:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hU : Real.log 2≤7/10 := by linarith [Real.log_two_lt_d9]
  have he : Real.log (1/4096:ℝ)=-12*Real.log 2 := by
    rw [show (1/4096:ℝ)=((2:ℝ)^12)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    norm_num
  rw [he]
  constructor <;> linarith

#print axioms actualScaledScalar_near_envelope
#print axioms originLogCutoff
end NormalizedQuarticGap
