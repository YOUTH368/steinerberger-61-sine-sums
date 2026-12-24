/- SPDX-License-Identifier: MIT -/
import CriticalProfileAsymptotic
import GeneralLpEnvelope
import SingleModeActualProfileDerivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval
namespace SineSquareTail

private theorem profile_far_abs_simple (y : ℝ) (hy : 1 < y) :
    |cosTailErrorProfile y| ≤ y⁻¹ := by
  have h := cosTailErrorProfile_power_bound 1 (by norm_num) y (by linarith)
  unfold localLpEnvelope at h
  rw [abs_of_pos (by linarith : 0<y),if_neg (not_le.mpr hy),Real.rpow_one,Real.rpow_neg_one] at h
  exact h

private theorem sin_le_inv (y : ℝ) (hy : 0 < y) :
    |Real.sin (2*Real.pi*y)/(2*Real.pi*y)| ≤ y⁻¹ := by
  have h : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hp : 0 < 2*Real.pi*y := by positivity
  rw [abs_div,abs_of_pos hp]
  calc
    _ ≤ 1/(2*Real.pi*y) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
    _ ≤ _ := by rw [← one_div]; exact one_div_le_one_div_of_le hy (by nlinarith)

theorem profile_log_moment_pointwise (y : ℝ) (hy : 2 ≤ y) :
    |y*(cosTailErrorProfile y)^2 -
      (Real.sin (2*Real.pi*y))^2/((2*Real.pi)^2*y)| ≤ 4/y^2 := by
  have hy0 : 0 < y := by linarith
  let b := Real.sin (2*Real.pi*y)/(2*Real.pi*y)
  have hp := profile_far_abs_simple y (by linarith)
  have hb : |b| ≤ y⁻¹ := sin_le_inv y hy0
  have hdiff : |cosTailErrorProfile y-b| ≤ 2/y^2 := by
    have h := actualProfile_far_second_order y hy0.ne'
    have ha : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hd : y^2 ≤ (2*Real.pi*y)^2 := by
      apply pow_le_pow_left₀ hy0.le
      nlinarith
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero hy0.ne') hd)
  have hsum : |cosTailErrorProfile y+b| ≤ 2*y⁻¹ :=
    (abs_add_le _ _).trans (by linarith)
  have he : y*(cosTailErrorProfile y)^2 -
      (Real.sin (2*Real.pi*y))^2/((2*Real.pi)^2*y) =
      y*((cosTailErrorProfile y-b)*(cosTailErrorProfile y+b)) := by
    unfold b
    field_simp [hy0.ne',Real.pi_ne_zero]
    ring
  rw [he,abs_mul,abs_mul,abs_of_pos hy0]
  calc
    _ ≤ y*((2/y^2)*(2*y⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)) hy0.le
    _ = _ := by field_simp; ring

/-- On a positive finite interval, the oscillatory logarithmic primitive is
the actual microscopic profile evaluated at twice the endpoints. -/
theorem critical_double_cos_integral (R : ℝ) (hR : 2 ≤ R) :
    (∫ y in (2:ℝ)..R, Real.cos (4*Real.pi*y)/y) =
     cosTailErrorProfile (2*R)-cosTailErrorProfile 4 := by
  let f : ℝ → ℝ := fun y=>cosTailErrorProfile (2*y)
  have hpos (y : ℝ) (hy : y∈uIcc 2 R) : 0<y := by
    rw [uIcc_of_le hR] at hy
    linarith [hy.1]
  have hder (y : ℝ) (hy : y∈uIcc 2 R) : HasDerivAt f (Real.cos (4*Real.pi*y)/y) y := by
    have hy0 := hpos y hy
    have h := (actualProfile_hasDerivAt (2*y) (by positivity)).comp y ((hasDerivAt_id y).const_mul 2)
    have h' : HasDerivAt f ((Real.cos (2*Real.pi*(2*y))/(2*y))*2) y := by
      simpa [f,Function.comp_def] using h
    apply h'.congr_deriv
    rw [show 2*Real.pi*(2*y)=4*Real.pi*y by ring]
    field_simp
  have hi : IntervalIntegrable (fun y : ℝ => Real.cos (4*Real.pi*y)/y) volume 2 R := by
    apply ContinuousOn.intervalIntegrable
    exact (by fun_prop : Continuous (fun y : ℝ => Real.cos (4*Real.pi*y))).continuousOn.div continuousOn_id
      (fun y hy => (hpos y hy).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  norm_num [f] at h
  exact h

theorem critical_profile_log_moment (R : ℝ) (hR : 2 ≤ R) :
    |(∫ y in (2:ℝ)..R, y*(cosTailErrorProfile y)^2) -
      Real.log (R/2)/(2*(2*Real.pi)^2)| ≤ 3 := by
  have hpos (y : ℝ) (hy : y∈uIcc 2 R) : 0<y := by
    rw [uIcc_of_le hR] at hy
    linarith [hy.1]
  let f : ℝ→ℝ := fun y=>y*(cosTailErrorProfile y)^2
  let g : ℝ→ℝ := fun y=>(Real.sin (2*Real.pi*y))^2/((2*Real.pi)^2*y)
  have hf : IntervalIntegrable f volume 2 R := by
    apply ContinuousOn.intervalIntegrable
    unfold f
    apply continuousOn_id.mul
    apply ContinuousOn.pow
    intro y hy
    exact (actualProfile_hasDerivAt y (hpos y hy).ne').continuousAt.continuousWithinAt
  have hg : IntervalIntegrable g volume 2 R := by
    apply ContinuousOn.intervalIntegrable
    unfold g
    exact (by fun_prop : Continuous (fun y : ℝ => (Real.sin (2*Real.pi*y))^2)).continuousOn.div
      (by fun_prop) (fun y hy => by have := hpos y hy; positivity)
  have hI : |(∫ y in (2:ℝ)..R, f y) - ∫ y in (2:ℝ)..R, g y| ≤ 2 := by
    rw [← intervalIntegral.integral_sub hf hg]
    have hB : IntervalIntegrable (fun y : ℝ => 4/y^2) volume 2 R := by
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.div (continuousOn_id.pow 2) (fun y hy => pow_ne_zero _ (hpos y hy).ne')
    have hbound : ∀ᵐ y : ℝ ∂volume, y ∈ Ioc 2 R → ‖f y-g y‖ ≤ 4/y^2 := by
      filter_upwards with y hy
      have h := profile_log_moment_pointwise y hy.1.le
      simpa [Real.norm_eq_abs,f,g] using h
    have hh := intervalIntegral.norm_integral_le_of_norm_le hR hbound hB
    rw [Real.norm_eq_abs] at hh
    have hInt : (∫ y in (2:ℝ)..R, 4/y^2) ≤ 2 := by
      have he : (fun y : ℝ=>4/y^2)=fun y=>4*y^(-2:ℝ) := by
        funext y
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg_natCast y 2]
        change 4/y^2 = 4*y^(-(2:ℤ))
        rw [zpow_neg]
        change 4 / y^(2:ℕ) = 4*(y^(2:ℕ))⁻¹
        ring
      rw [he,intervalIntegral.integral_const_mul,integral_rpow]
      · norm_num
        have hR0 : 0<R := by linarith
        have hh : 0 ≤ R⁻¹ := by positivity
        rw [Real.rpow_neg_one]
        linarith
      · right
        constructor
        · norm_num
        · exact notMem_uIcc_of_lt (by norm_num : (0:ℝ)<2) (by linarith : 0<R)
    exact hh.trans hInt
  have hG : (∫ y in (2:ℝ)..R, g y) =
      (Real.log (R/2)-(cosTailErrorProfile (2*R)-cosTailErrorProfile 4))/(2*(2*Real.pi)^2) := by
    have he (y : ℝ) : g y = (1/(2*(2*Real.pi)^2))*(1/y-Real.cos (4*Real.pi*y)/y) := by
      unfold g
      have hcos := Real.cos_two_mul (2*Real.pi*y)
      rw [show 2*(2*Real.pi*y)=4*Real.pi*y by ring] at hcos
      have ht := Real.sin_sq_add_cos_sq (2*Real.pi*y)
      rw [hcos]
      have ht2 : 1-(2*Real.cos (2*Real.pi*y)^2-1) = 2*Real.sin (2*Real.pi*y)^2 := by nlinarith
      rw [← sub_div,ht2]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
      integral_one_div_of_pos (by norm_num) (by linarith),critical_double_cos_integral R hR]
    · ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2
        (ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id (fun y hy=>by linarith [hy.1])))
    · apply ContinuousOn.intervalIntegrable
      exact (by fun_prop : Continuous (fun y : ℝ => Real.cos (4*Real.pi*y))).continuousOn.div continuousOn_id
        (fun y hy => (hpos y hy).ne')
  have hG' : |(∫ y in (2:ℝ)..R, g y) - Real.log (R/2)/(2*(2*Real.pi)^2)| ≤ 1 := by
    rw [hG,show (Real.log (R/2)-(cosTailErrorProfile (2*R)-cosTailErrorProfile 4))/(2*(2*Real.pi)^2) -
      Real.log (R/2)/(2*(2*Real.pi)^2)=-(cosTailErrorProfile (2*R)-cosTailErrorProfile 4)/(2*(2*Real.pi)^2) by ring,
      abs_div,abs_neg,abs_of_nonneg (by positivity : 0≤2*(2*Real.pi)^2)]
    have h1 := profile_far_abs_simple (2*R) (by linarith)
    have h2 := profile_far_abs_simple 4 (by norm_num)
    have h3 : (2*R)⁻¹ ≤ 1/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb : |cosTailErrorProfile (2*R)-cosTailErrorProfile 4| ≤ 1/2 := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    apply (div_le_iff₀ (by positivity : 0<2*(2*Real.pi)^2)).2
    nlinarith [Real.pi_gt_three]
  change |(∫ y in (2:ℝ)..R, f y) - _| ≤ _
  calc
    _ ≤ |(∫ y in (2:ℝ)..R, f y)-∫ y in (2:ℝ)..R,g y| +
      |(∫ y in (2:ℝ)..R,g y)-Real.log (R/2)/(2*(2*Real.pi)^2)| := abs_sub_le _ _ _
    _ ≤ 3 := by linarith

#print axioms profile_log_moment_pointwise
#print axioms critical_double_cos_integral
#print axioms critical_profile_log_moment
end SineSquareTail
