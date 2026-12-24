/- SPDX-License-Identifier: MIT -/
import ActualBandCubicLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
set_option warningAsError true
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Interval
namespace SineResonance
open SineSquareTail

/-- Exact real cosine transform of the reciprocal frequency band. -/
theorem bandKernel_cos_transform (a b y : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ t, bandKernel a b t * Real.cos (2*Real.pi*y*t)) =
        ∫ t in a..b, Real.cos (2*Real.pi*y*t)/t := by
  let f (t : ℝ) := (2*t)⁻¹ * Real.cos (2*Real.pi*y*t)
  have hf : ContinuousOn f (Icc a b) := by
    unfold f
    apply ContinuousOn.mul _ (by fun_prop)
    exact (continuous_const.mul continuous_id).continuousOn.inv₀ fun t ht=>mul_ne_zero (by norm_num) (ne_of_gt (ha.trans_le ht.1))
  have hi : IntegrableOn f (Icc a b) := hf.integrableOn_compact isCompact_Icc
  have hfn : ContinuousOn (fun t=>f (-t)) (Icc (-b) (-a)) := by
    apply hf.comp (by fun_prop)
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hin : IntegrableOn (fun t=>f (-t)) (Icc (-b) (-a)) :=
    hfn.integrableOn_compact isCompact_Icc
  have he : (fun t=>bandKernel a b t*Real.cos (2*Real.pi*y*t)) =
      (Icc a b).indicator f+(Icc (-b) (-a)).indicator (fun t=>f (-t)) := by
    funext t
    by_cases ht : 0≤t
    · have hn : t∉Icc (-b) (-a) := fun h=>by linarith [h.2]
      simp only [Pi.add_apply,indicator_of_notMem hn,add_zero,bandKernel,abs_of_nonneg ht]
      by_cases hh : t∈Icc a b
      · rw [indicator_of_mem hh,if_pos (show a≤t ∧ t≤b from hh)]
      · rw [indicator_of_notMem hh,if_neg (show ¬(a≤t ∧ t≤b) from hh),zero_mul]
    · have hp : t∉Icc a b := fun h=>by linarith [h.1]
      simp only [Pi.add_apply,indicator_of_notMem hp,zero_add,bandKernel,abs_of_neg (lt_of_not_ge ht)]
      by_cases hh : t∈Icc (-b) (-a)
      · rw [indicator_of_mem hh,if_pos (show a≤-t ∧ -t≤b from ⟨by linarith [hh.2],by linarith [hh.1]⟩)]
        unfold f
        rw [show 2*Real.pi*y*(-t)=-(2*Real.pi*y*t) by ring,Real.cos_neg]
      · rw [indicator_of_notMem hh,if_neg (fun h=>hh ⟨by linarith [h.2],by linarith [h.1]⟩),zero_mul]
  rw [he]
  change (∫ t,(Icc a b).indicator f t+(Icc (-b) (-a)).indicator (fun t=>f (-t)) t) = _
  rw [integral_add ((integrable_indicator_iff measurableSet_Icc).2 hi)
    ((integrable_indicator_iff measurableSet_Icc).2 hin),MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le (by linarith : -b≤-a),
    intervalIntegral.integral_comp_neg]
  simp only [neg_neg]
  rw [←two_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : t≠0 := by rw [uIcc_of_le hab] at ht; exact ne_of_gt (ha.trans_le ht.1)
  unfold f
  field_simp

theorem actual_band_cos_transform_profile (a b : ℕ) (ha : 0<a) (hab : a≤b)
    (y : ℝ) (hy : y≠0) :
    (∫ t,bandKernel a b t*Real.cos (2*Real.pi*y*t)) = bandProfile a b y := by
  rw [bandKernel_cos_transform _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hab)]
  exact actual_profile_band_integral _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hab) hy

#print axioms bandKernel_cos_transform
#print axioms actual_band_cos_transform_profile
end SineResonance
