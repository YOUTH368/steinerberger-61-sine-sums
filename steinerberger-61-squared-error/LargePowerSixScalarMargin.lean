/- SPDX-License-Identifier: MIT -/
import LargePowerWeightRatioBounds
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
namespace SineLargePower

theorem large_power_six_tiny_tail : (4*(82/1000)*(16/9):ℝ)*(4/49:ℝ)^5≤ 1/100000 := by norm_num

theorem large_power_six_error_budget :
    (292/1000:ℝ)*(9/49:ℝ)^5+((86/1000)*(66/100)*(216/1000:ℝ))*(508/1000:ℝ)^5+1/50000<1/2000 := by norm_num
/-- A quantitative transport gap for the exceptional sixth power. `s=5` is
`p-1`, `P` is the common positive scale (in the analytic application p!).
The hypotheses state analytic cubic/component and aggregate estimates;
this theorem does not claim that those estimates have yet been formally
proved for the actual general-power sine profiles. -/
theorem large_power_six_scalar_margin 
    (P w₁ w₂ w₃ w₇ b c B T e : ℝ)
    (hP : 0<P) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hw₇ : 0≤w₇)
    (hw₃₂ : w₃≤w₂) (hw₇₃ : w₇≤(9/49)*w₃) (hw₇₂ : w₇≤(4/49)*w₂)
    (hr₁ : w₂/w₁≤216/1000) (hr₂ : w₂^2/(w₁*w₃)≤508/1000)
    (hb : (3/4000)*P*w₂^5≤b) (hc : P*w₃^5/2000≤c)
    (hB0 : 0≤B) (hT0 : 0≤T) (he0 : 0≤e)
    (hB : B≤(82/1000)*(524/1000)*P*w₂^5) (hT : T≤(82/1000)*(16/9)*P*w₇^5)
    (he : e≤(66/100)*(w₂/w₁)^6) :
    P*w₃^5/50000 < min (4*c/3) (2*b/3)-2*T-(2*B+4*T)*e := by
  let X := P*w₃^5
  let Y := P*w₂^5
  have hX : 0<X := mul_pos hP (pow_pos hw₃ _)
  have hY : 0<Y := mul_pos hP (pow_pos hw₂ _)
  have hXY : X≤Y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₃.le hw₃₂ 5) hP.le
  have hmin : X/2000≤min (4*c/3) (2*b/3) := by
    apply le_min
    · change X/2000≤_ at hc
      linarith
    · rw [mul_assoc] at hb
      change (3/4000)*Y≤_ at hb
      linarith
  have hpow₇₃ := pow_le_pow_left₀ hw₇ hw₇₃ 5
  rw [mul_pow] at hpow₇₃
  have hpow₇₂ := pow_le_pow_left₀ hw₇ hw₇₂ 5
  rw [mul_pow] at hpow₇₂
  have hT₃ : 2*T≤X*((292/1000)*(9/49:ℝ)^5) := by
    calc
      2*T ≤ (292/1000)*P*w₇^5 := by linarith
      _ ≤ (292/1000)*P*((9/49:ℝ)^5*w₃^5) := mul_le_mul_of_nonneg_left hpow₇₃ (by positivity)
      _ = X*((292/1000)*(9/49:ℝ)^5) := by unfold X; ring
  have hT₂ : 4*T≤(1/100000)*Y := by
    calc
      4*T ≤ (4*(82/1000)*(16/9))*P*w₇^5 := by linarith
      _ ≤ (4*(82/1000)*(16/9))*P*((4/49:ℝ)^5*w₂^5) := mul_le_mul_of_nonneg_left hpow₇₂ (by positivity)
      _ = ((4*(82/1000)*(16/9))*(4/49:ℝ)^5)*Y := by unfold Y; ring
      _ ≤ (1/100000)*Y := mul_le_mul_of_nonneg_right (large_power_six_tiny_tail) hY.le
  have hcomb : 2*B+4*T≤(86/1000)*Y := by
    have hB' : B≤(82/1000)*(524/1000)*Y := hB.trans_eq (by unfold Y; ring)
    linarith only [hB',hT₂,hY.le]
  have hcomb0 : 0≤2*B+4*T := by linarith
  have hR₁ : 0≤w₂/w₁ := div_nonneg hw₂.le hw₁.le
  have hR₂ : 0≤w₂^2/(w₁*w₃) := by positivity
  have hfactor : Y*(w₂/w₁)^6=X*(w₂^2/(w₁*w₃))^5*(w₂/w₁) := by
    have heq : w₂*(w₂/w₁)=w₃*(w₂^2/(w₁*w₃)) := by
      field_simp [hw₁.ne',hw₃.ne']
    calc
      _ = P*(w₂*(w₂/w₁))^5*(w₂/w₁) := by unfold Y; rw [pow_succ,mul_pow]; ring
      _ = _ := by rw [heq,mul_pow]; unfold X; ring
  have hnorm : (2*B+4*T)*e≤X*(((86/1000)*(66/100)*(216/1000:ℝ))*(508/1000:ℝ)^5) := by
    calc
      (2*B+4*T)*e ≤ ((86/1000)*Y)*((66/100)*(w₂/w₁)^6) :=
        mul_le_mul hcomb he he0 (by positivity)
      _ = ((86/1000)*(66/100))*(Y*(w₂/w₁)^6) := by ring
      _ = ((86/1000)*(66/100))*(X*(w₂^2/(w₁*w₃))^5*(w₂/w₁)) := by rw [hfactor]
      _ ≤ ((86/1000)*(66/100))*(X*(508/1000:ℝ)^5*(216/1000:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂ hr₂ 5) hX.le)
          hr₁ hR₁ (by positivity)
      _ = X*(((86/1000)*(66/100)*(216/1000:ℝ))*(508/1000:ℝ)^5) := by ring
  have hbudget := mul_lt_mul_of_pos_left (large_power_six_error_budget) hX
  have hbudget' : X*((292/1000)*(9/49:ℝ)^5)+X*(((86/1000)*(66/100)*(216/1000:ℝ))*(508/1000:ℝ)^5)+X/50000<X/2000 := by
    calc
      _ = X*((292/1000)*(9/49:ℝ)^5+((86/1000)*(66/100)*(216/1000:ℝ))*(508/1000:ℝ)^5+1/50000) := by ring
      _ < X*(1/2000) := hbudget
      _ = _ := by ring
  change X/50000 < _
  linarith only [hbudget',hmin,hT₃,hnorm]

#print axioms large_power_six_scalar_margin
end SineLargePower
