/- SPDX-License-Identifier: MIT -/
import ActualBandFourierInverse
import SharpSuperMidpointNarrow
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
namespace SineResonance
open SineSquareTail Stein61Rate SuperquadraticMidpointActual

/-- Actual signed profile lower logarithmic bound, including oscillatory
correction's sign, not merely an asymptotic. -/
theorem actual_positive_profile_log_lower (y : ℝ) (_hy : y≠0) :
    -Real.eulerMascheroniConstant-Real.log (2*Real.pi*|y|)≤ -cosTailErrorProfile y := by
  unfold cosTailErrorProfile
  rw [abs_mul,abs_of_nonneg Real.pi_pos.le,←mul_assoc]
  have hneg : (∫ t in (0:ℝ)..1,rescaledCosDiff (2*Real.pi*y) t)≤0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_nonpos measurableSet_Ioc
    intro t ht
    rw [rescaledCosDiff_eq_quotient _ _ (ne_of_gt ht.1)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) ht.1.le
  linarith

/-- Sharp simple 1/(π|y|) absolute bound, from the exact improper cosine
tail and integrable integration-by-parts remainder. -/
theorem actual_positive_profile_abs_far (y : ℝ) (hy : y≠0) :
    |cosTailErrorProfile y|≤1/(Real.pi*|y|) := by
  let A := 2*Real.pi*y
  have hA : A≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hy
  have hI : (∫ x in Ioi (1:ℝ),|cosineTailRemainder A x|)≤|A⁻¹| := by
    have hI : IntegrableOn (fun x : ℝ=> x^(-2:ℝ)) (Ioi (1:ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have he : (∫ x in Ioi (1:ℝ),x^(-2:ℝ))=1 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    have h : (∫ x in Ioi (1:ℝ),|cosineTailRemainder A x|)≤
        ∫ x in Ioi (1:ℝ),|A⁻¹| *x^(-2:ℝ) := by
      apply setIntegral_mono_on (cosineTailRemainder_integrableOn A).abs (hI.const_mul _) measurableSet_Ioi
      intro x hx
      have hx0 : 0<x := zero_lt_one.trans hx
      unfold cosineTailRemainder
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),div_eq_mul_inv,abs_mul,
        Real.rpow_neg hx0.le,Real.rpow_two]
      calc
        _≤(x^2)⁻¹*(1*|A⁻¹|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (A*x)) (abs_nonneg _)) (by positivity)
        _=_ := by ring
    rw [MeasureTheory.integral_const_mul,he,mul_one] at h
    exact h
  have hT : |Real.sin A/A|≤|A⁻¹| := by
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one A) (abs_nonneg _)).trans_eq (one_mul _)
  rw [←abs_neg,←cosineImproperFromOne_eq_neg_profile y hy]
  change |cosineImproperFromOne A|≤_
  unfold cosineImproperFromOne
  calc
    _≤|- (Real.sin A/A)|+|∫ x in Ioi (1:ℝ),cosineTailRemainder A x| := abs_add_le _ _
    _≤|A⁻¹|+|A⁻¹| := add_le_add (by simpa only [abs_neg] using hT) (abs_integral_le_integral_abs.trans hI)
    _=_ := by
      rw [abs_inv]
      unfold A
      rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
      field_simp [Real.pi_ne_zero,abs_ne_zero.mpr hy]
      norm_num

#print axioms actual_positive_profile_log_lower
#print axioms actual_positive_profile_abs_far
end SineResonance
