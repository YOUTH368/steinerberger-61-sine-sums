/- SPDX-License-Identifier: MIT -/
import QuarticTupleTransport
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset intervalIntegral
open scoped Interval
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem quartetLift_measurable (n a : ℕ) : Measurable (quartetLift n a) := by
  unfold quartetLift
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
  · unfold cosTailError Stein61.cosHarmonic;fun_prop
  · exact measurable_const

theorem quartetProfile_measurable (a : ℕ) : Measurable (quartetProfile a) :=
  cosTailErrorProfile_measurable.comp (by fun_prop)

theorem quartet_product_integrable (n : ℕ) (a : Fin 4→ℕ) (hn : 2≤n) (ha : ∀i,0<a i)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) (r : ℝ) :
    Integrable (fun y=>ψ (r+y/(n:ℝ))*(∏ i,quartetLift n (a i) y)) ∧
    Integrable (fun y=>ψ r*(∏ i,quartetProfile (a i) y)) := by
  have hL (i : Fin 4) := quartetLift_measurable n (a i)
  have hP (i : Fin 4) := quartetProfile_measurable (a i)
  constructor
  · apply (localLpEnvelope_integrable 4 (by norm_num)).mono' (by
      exact (show Measurable _ by fun_prop).aestronglyMeasurable)
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    have h := four_product_abs_le (fun i=>quartetLift n (a i) y) (sharpGroupEnvelope 4 y)
      (fun i=>(quartet_scalar_bounds n (a i) hn (ha i) hmid y hy).2.1)
    have hE := sharpGroupEnvelope_power 4 y (by norm_num)
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hE
    exact (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)).trans (by rw [one_mul]; exact h.trans_eq hE)
  · apply (localLpEnvelope_integrable 4 (by norm_num)).mono' (by
      exact (show Measurable _ by fun_prop).aestronglyMeasurable)
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    have h := four_product_abs_le (fun i=>quartetProfile (a i) y) (sharpGroupEnvelope 4 y)
      (fun i=>(quartet_scalar_bounds n (a i) hn (ha i) hmid y hy).2.2)
    have hE := sharpGroupEnvelope_power 4 y (by norm_num)
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hE
    exact (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)).trans (by rw [one_mul]; exact h.trans_eq hE)

theorem quartetCommon_test_error_bound (n : ℕ) (a : Fin 4→ℕ) (hn : 2≤n) (ha : ∀i,0<a i)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x z,|ψ x-ψ z|≤|x-z|) (r : ℝ) (hr : r∈quartetCommonRoots a) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,quartetSelected n (a i) r x))-
        ψ r*(∫ y,∏ i,quartetProfile (a i) y)|≤quartetLocalConst/(n:ℝ) := by
  rw [quartetCommon_integral_transport n (by omega) a ha r hr ψ hper,←MeasureTheory.integral_const_mul]
  obtain ⟨hi,hj⟩ := quartet_product_integrable n a hn ha hmid ψ hψ hb r
  rw [←MeasureTheory.integral_sub hi hj]
  exact abs_integral_le_integral_abs.trans (quartetLocalTestError_integral_bound n a hn ha hmid ψ hψ hb hl r)

#print axioms quartetCommon_test_error_bound
end SineSquareTail
