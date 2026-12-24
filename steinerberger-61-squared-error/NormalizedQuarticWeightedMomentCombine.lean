/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedNearTail
import Mathlib.Analysis.Real.Pi.Bounds
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace NormalizedQuarticGap

/-- Numerical combination of real near, middle and far integrals.
The numerical middle bound and actual profile envelope must still
be supplied by separate analytic certificates. -/
theorem weightedQuartic_whole_from_caps (H : ℝ→ℝ)
    (hI : IntegrableOn (fun x=>x*|H x|^4) (Ioi (0:ℝ)))
    (hlog : -Real.log (1/4096)+1≤10)
    (hnear : ∀x∈Ioo (0:ℝ) (1/4096), |H x|≤2*(-Real.log x+1))
    (hmid : (∫ x in (1/4096:ℝ)..32,x*|H x|^4)<207/100)
    (hfar : ∀x∈Ioi (32:ℝ),|H x|≤4/x) :
    (∫ x in Ioi (0:ℝ), x*|H x|^4) / (2*Real.pi^6) + 183/10000000 < (12:ℝ)/10000 := by
  let f : ℝ→ℝ := fun x=>x*|H x|^4
  have hn : IntegrableOn f (Ioo (0:ℝ) (1/4096)) := hI.mono_set (fun _ hx=>hx.1)
  have hf : IntegrableOn f (Ioi (32:ℝ)) := hI.mono_set (Ioi_subset_Ioi (by norm_num))
  have hm : IntegrableOn f (Ioi (1/4096:ℝ)) := hI.mono_set (Ioi_subset_Ioi (by norm_num))
  have hn' := weightedQuartic_near_cap H (1/4096) (by norm_num) hlog hn hnear
  have hf' := weightedQuartic_far_cap H 32 (by norm_num) hf hfar
  have hsplit := intervalIntegral.integral_interval_add_Ioi hI hm
  have hsplit' := intervalIntegral.integral_interval_add_Ioi hm hf
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/4096),integral_Ioc_eq_integral_Ioo] at hsplit
  change (∫ x in Ioo (0:ℝ) (1/4096),f x)≤_ at hn'
  change (∫ x in Ioi (32:ℝ),f x)≤_ at hf'
  change (∫ x in (1/4096:ℝ)..32,f x)<207/100 at hmid
  have htot : (∫ x in Ioi (0:ℝ),f x)< 64*(1/4096:ℝ)^2*(10000+8*24)+207/100+1/8 := by
    norm_num at hf' ⊢
    linarith
  have hp : (157:ℝ)/50 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi : 2*((157:ℝ)/50)^6 ≤ 2*Real.pi^6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp.le 6) (by norm_num)
  have hpos : 0 < 2*Real.pi^6 := by positivity
  have hc : (64*(1/4096:ℝ)^2*(10000+8*24)+207/100+1/8)/(2*((157:ℝ)/50)^6) + 183/10000000 < (12:ℝ)/10000 := by norm_num
  have h1 : (∫ x in Ioi (0:ℝ),f x)/(2*Real.pi^6) <
      (64*(1/4096:ℝ)^2*(10000+8*24)+207/100+1/8)/(2*Real.pi^6) :=
    div_lt_div_of_pos_right htot hpos
  have h2 : (64*(1/4096:ℝ)^2*(10000+8*24)+207/100+1/8)/(2*Real.pi^6) ≤
      (64*(1/4096:ℝ)^2*(10000+8*24)+207/100+1/8)/(2*((157:ℝ)/50)^6) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi
  change (∫ x in Ioi (0:ℝ),f x)/(2*Real.pi^6)+183/10000000<_
  linarith

#print axioms weightedQuartic_whole_from_caps
end NormalizedQuarticGap
