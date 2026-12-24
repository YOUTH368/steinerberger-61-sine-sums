/- SPDX-License-Identifier: MIT -/
import GeneralLpKernel
import NormalizedQuarticElementary
set_option warningAsError true
noncomputable section
open MeasureTheory Set intervalIntegral
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

def profileCorrection (a : ℝ) : ℝ :=
  -(∫ t in (0:ℝ)..1,rescaledCosDiff a t)

theorem correction_nonneg (a : ℝ) : 0≤profileCorrection a := by
  unfold profileCorrection
  have h : (∫ t in (0:ℝ)..1,rescaledCosDiff a t)≤0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_nonpos measurableSet_Ioc
    intro t ht
    rw [rescaledCosDiff_eq_quotient _ _ (ne_of_gt ht.1)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) ht.1.le
  linarith

theorem correction_upper (a : ℝ) : profileCorrection a≤a^2/4 := by
  unfold profileCorrection
  rw [←intervalIntegral.integral_neg]
  have hi : IntervalIntegrable (fun t=>-rescaledCosDiff a t) volume 0 1 :=
    ((rescaledCosDiff_cont a).neg).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t:ℝ=>a^2/2*t) volume 0 1 :=
    (by fun_prop : Continuous (fun t:ℝ=>a^2/2*t)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one hi hj (fun t ht=>by
    have ht0 : 0≤t := ht.1
    by_cases hz : t=0
    · simp [hz,rescaledCosDiff]
    · have hp := lt_of_le_of_ne ht0 (Ne.symm hz)
      rw [rescaledCosDiff_eq_quotient a t hz,←neg_div]
      apply (div_le_iff₀ hp).2
      have hcos := one_sub_cos_quadratic (a*t)
      nlinarith)
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

theorem correction_lower (a : ℝ) (ha : 0≤a) (ha2 : a≤2) :
    a^2/4-a^4/96≤profileCorrection a := by
  unfold profileCorrection
  rw [←intervalIntegral.integral_neg]
  have hi : IntervalIntegrable (fun t:ℝ=>a^2/2*t-a^4/24*t^3) volume 0 1 :=
    (by fun_prop : Continuous (fun t:ℝ=>a^2/2*t-a^4/24*t^3)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t=>-rescaledCosDiff a t) volume 0 1 :=
    ((rescaledCosDiff_cont a).neg).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one hi hj (fun t ht=>by
    have ht0 : 0≤t := ht.1
    by_cases hz : t=0
    · simp [hz,rescaledCosDiff]
    · have hp := lt_of_le_of_ne ht0 (Ne.symm hz)
      rw [rescaledCosDiff_eq_quotient a t hz,←neg_div]
      apply (le_div_iff₀ hp).2
      have hat : a*t≤2 := (mul_le_mul_of_nonneg_left ht.2 ha).trans (by simpa using ha2)
      have hcos := one_sub_cos_quartic (a*t) (mul_nonneg ha ht0) hat
      nlinarith)
  refine le_trans ?_ h
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun t:ℝ=>a^2/2*t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t:ℝ=>a^4/24*t^3)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  ring_nf
  exact le_rfl

theorem log_le_quadratic (x : ℝ) (hx : 0<x) : Real.log x≤x^2/4 := by
  have h := Real.log_le_sub_one_of_pos (show 0<x^2/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
  linarith [Real.log_two_lt_d9]

theorem profile_eq_correction (y : ℝ) (hy : 0≤y) :
    -cosTailErrorProfile y = profileCorrection (2*Real.pi*y)-Real.eulerMascheroniConstant-
      Real.log (2*Real.pi*y) := by
  unfold cosTailErrorProfile profileCorrection
  rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy),←mul_assoc]
  ring

theorem profile_near_bounds (y : ℝ) (hy : 0≤y) (h : 2*Real.pi*y≤1) (hpos : 0<2*Real.pi*y) :
    -(3/5:ℝ)≤-cosTailErrorProfile y ∧
      -cosTailErrorProfile y≤-Real.log (2*Real.pi*y)-1/4 := by
  let a:=2*Real.pi*y
  have ha0 : 0≤a := hpos.le
  have ha1 : a≤1 := h
  have hA0 := correction_nonneg a
  have hA1 := correction_upper a
  have hlog : Real.log a≤0 := Real.log_nonpos hpos.le ha1
  have haSq : a^2≤1 := by nlinarith
  rw [profile_eq_correction y hy]
  change -(3/5:ℝ)≤profileCorrection a-Real.eulerMascheroniConstant-Real.log a ∧
    profileCorrection a-Real.eulerMascheroniConstant-Real.log a≤-Real.log a-1/4
  constructor <;> linarith [gamma_lt_three_fifths,Real.one_half_lt_eulerMascheroniConstant]

theorem profile_middle_bound (y : ℝ) (hy : 0≤y)
    (h1 : 1≤2*Real.pi*y) (h2 : 2*Real.pi*y≤2) :
    |cosTailErrorProfile y|≤4/5 := by
  let a:=2*Real.pi*y
  have ha0 : 0<a := lt_of_lt_of_le zero_lt_one h1
  have ha2 : a≤2 := h2
  have hA0 := correction_lower a ha0.le ha2
  have hA1 := correction_upper a
  have hlog := log_le_quadratic a ha0
  have hlog0 := Real.log_nonneg h1
  have hsq : a^2≤4 := by nlinarith
  have hfour : a^4≤16 := (pow_le_pow_left₀ ha0.le ha2 4).trans_eq (by norm_num)
  rw [←abs_neg,profile_eq_correction y hy]
  change |profileCorrection a-Real.eulerMascheroniConstant-Real.log a|≤4/5
  exact abs_le.2 ⟨by linarith [gamma_lt_three_fifths],by linarith [Real.one_half_lt_eulerMascheroniConstant]⟩

#print axioms correction_upper
#print axioms correction_lower
#print axioms profile_near_bounds
#print axioms profile_middle_bound
end NormalizedQuarticGap
