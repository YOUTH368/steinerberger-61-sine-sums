/- SPDX-License-Identifier: MIT -/
import LargePowerWeightRatioBounds
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
namespace SineLargePower

theorem large_power_eight_tiny_tail (s : ℕ) (hs : 7≤s) :
    (24/25:ℝ)*(4/49:ℝ)^s≤1/100 := by
  calc
    _≤(24/25:ℝ)*(4/49:ℝ)^7 := mul_le_mul_of_nonneg_left
      (contraction_pow_le (by norm_num) (by norm_num) hs) (by norm_num)
    _≤_ := by norm_num

theorem large_power_eight_error_budget (s:ℕ) (hs:7≤s) :
    (12/25:ℝ)*(9/49:ℝ)^s+((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^s+1/2000<1/1080 := by
  have ht := mul_le_mul_of_nonneg_left (contraction_pow_le (show (0:ℝ)≤9/49 by norm_num)
    (by norm_num) hs) (show (0:ℝ)≤12/25 by norm_num)
  have hr := mul_le_mul_of_nonneg_left (contraction_pow_le (show (0:ℝ)≤508/1000 by norm_num)
    (by norm_num) hs) (show (0:ℝ)≤(1/5)*(11/10)*(216/1000) by norm_num)
  have hnum : (12/25:ℝ)*(9/49:ℝ)^7+((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^7+1/2000<1/1080 := by norm_num
  exact (add_le_add (add_le_add ht hr) le_rfl).trans_lt hnum

/-- A quantitative transport gap for general integral powers. `s` is
`p-1`, `P` is the common positive scale (in the analytic application p!).
The hypotheses state analytic cubic/component and aggregate estimates;
this theorem does not claim that those estimates have yet been formally
proved for the actual general-power sine profiles. -/
theorem large_power_eight_scalar_margin (s : ℕ) (hs : 7≤s)
    (P w₁ w₂ w₃ w₇ b c B T e : ℝ)
    (hP : 0<P) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hw₇ : 0≤w₇)
    (hw₃₂ : w₃≤w₂) (hw₇₃ : w₇≤(9/49)*w₃) (hw₇₂ : w₇≤(4/49)*w₂)
    (hr₁ : w₂/w₁≤216/1000) (hr₂ : w₂^2/(w₁*w₃)≤508/1000)
    (hb : P*w₂^s/720≤b) (hc : P*w₃^s/1080≤c)
    (hB0 : 0≤B) (hT0 : 0≤T) (he0 : 0≤e)
    (hB : B≤(153/2000)*P*w₂^s) (hT : T≤(6/25)*P*w₇^s)
    (he : e≤(11/10)*(w₂/w₁)^(s+1)) :
    P*w₃^s/2000 < min (4*c/3) (2*b/3)-2*T-(2*B+4*T)*e := by
  let X := P*w₃^s
  let Y := P*w₂^s
  have hX : 0<X := mul_pos hP (pow_pos hw₃ _)
  have hY : 0<Y := mul_pos hP (pow_pos hw₂ _)
  have hXY : X≤Y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₃.le hw₃₂ s) hP.le
  have hmin : X/1080≤min (4*c/3) (2*b/3) := by
    apply le_min
    · change X/1080≤_ at hc
      linarith
    · change Y/720≤_ at hb
      linarith
  have hpow₇₃ := pow_le_pow_left₀ hw₇ hw₇₃ s
  rw [mul_pow] at hpow₇₃
  have hpow₇₂ := pow_le_pow_left₀ hw₇ hw₇₂ s
  rw [mul_pow] at hpow₇₂
  have hT₃ : 2*T≤X*((12/25)*(9/49:ℝ)^s) := by
    calc
      2*T ≤ (12/25)*P*w₇^s := by linarith
      _ ≤ (12/25)*P*((9/49:ℝ)^s*w₃^s) := mul_le_mul_of_nonneg_left hpow₇₃ (by positivity)
      _ = X*((12/25)*(9/49:ℝ)^s) := by unfold X; ring
  have hT₂ : 4*T≤(1/100)*Y := by
    calc
      4*T ≤ (24/25)*P*w₇^s := by linarith
      _ ≤ (24/25)*P*((4/49:ℝ)^s*w₂^s) := mul_le_mul_of_nonneg_left hpow₇₂ (by positivity)
      _ = ((24/25)*(4/49:ℝ)^s)*Y := by unfold Y; ring
      _ ≤ (1/100)*Y := mul_le_mul_of_nonneg_right (large_power_eight_tiny_tail s hs) hY.le
  have hcomb : 2*B+4*T≤(1/5)*Y := by
    have hB' : B≤(153/2000)*Y := hB.trans_eq (by unfold Y; ring)
    linarith only [hB',hT₂,hY.le]
  have hcomb0 : 0≤2*B+4*T := by linarith
  have hR₁ : 0≤w₂/w₁ := div_nonneg hw₂.le hw₁.le
  have hR₂ : 0≤w₂^2/(w₁*w₃) := by positivity
  have hfactor : Y*(w₂/w₁)^(s+1)=X*(w₂^2/(w₁*w₃))^s*(w₂/w₁) := by
    have heq : w₂*(w₂/w₁)=w₃*(w₂^2/(w₁*w₃)) := by
      field_simp [hw₁.ne',hw₃.ne']
    calc
      _ = P*(w₂*(w₂/w₁))^s*(w₂/w₁) := by unfold Y; rw [pow_succ,mul_pow]; ring
      _ = _ := by rw [heq,mul_pow]; unfold X; ring
  have hnorm : (2*B+4*T)*e≤X*(((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^s) := by
    calc
      (2*B+4*T)*e ≤ ((1/5)*Y)*((11/10)*(w₂/w₁)^(s+1)) :=
        mul_le_mul hcomb he he0 (by positivity)
      _ = ((1/5)*(11/10))*(Y*(w₂/w₁)^(s+1)) := by ring
      _ = ((1/5)*(11/10))*(X*(w₂^2/(w₁*w₃))^s*(w₂/w₁)) := by rw [hfactor]
      _ ≤ ((1/5)*(11/10))*(X*(508/1000:ℝ)^s*(216/1000:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂ hr₂ s) hX.le)
          hr₁ hR₁ (by positivity)
      _ = X*(((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^s) := by ring
  have hbudget := mul_lt_mul_of_pos_left (large_power_eight_error_budget s hs) hX
  have hbudget' : X*((12/25)*(9/49:ℝ)^s)+X*(((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^s)+X/2000<X/1080 := by
    calc
      _ = X*((12/25)*(9/49:ℝ)^s+((1/5)*(11/10)*(216/1000:ℝ))*(508/1000:ℝ)^s+1/2000) := by ring
      _ < X*(1/1080) := hbudget
      _ = _ := by ring
  change X/2000 < _
  linarith only [hbudget',hmin,hT₃,hnorm]

#print axioms large_power_eight_scalar_margin
end SineLargePower
