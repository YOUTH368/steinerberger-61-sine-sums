/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginProfile
import NormalizedQuarticOriginFullWeightedInt
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem originProfile_eq_full (z:ℝ) :
    originProfile z=2*fullResProfile 1 (z/(2*Real.pi)) := by
  unfold originProfile
  rw [actualResProfile_eq_scaled 1 (by decide),Nat.cast_one,one_mul,qWeightMass_one_exact]
  have he : Real.pi*(2/Real.pi)=2 := by field_simp
  rw [←mul_assoc,he]

theorem originWeightedFourth_integrable :
    Integrable (fun x:ℝ=>|x| * |originProfile x|^4) := by
  let f := fun y:ℝ=>|y| * |fullResProfile 1 y|^4
  have hf : Integrable f := fullResWeightedFourth_integrable 1 (by decide)
  have h := (integrable_comp_mul_left_iff f (R:=(2*Real.pi)⁻¹) (inv_ne_zero (by positivity : (2*Real.pi:ℝ)≠0))).2 hf
  have h' := h.const_mul (32*Real.pi)
  apply h'.congr
  filter_upwards with x
  unfold f
  rw [originProfile_eq_full]
  rw [show (2*Real.pi)⁻¹*x=x/(2*Real.pi) by ring,abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
  rw [abs_mul,abs_of_nonneg (by norm_num: (0:ℝ)≤2),mul_pow]
  field_simp [Real.pi_ne_zero]
  try ring

theorem originWeighted_positive_integrable :
    IntegrableOn (fun x:ℝ=>x*|originProfile x|^4) (Set.Ioi 0) := by
  refine originWeightedFourth_integrable.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  change |x| * |originProfile x|^4=x*|originProfile x|^4
  rw [abs_of_pos hx]

theorem originWeighted_intervalIntegrable (a b : ℝ) (ha:0<a) (hab:a≤b) :
    IntervalIntegrable (fun x : ℝ=>x*|originProfile x|^4) volume a b := by
  apply IntegrableOn.intervalIntegrable
  refine originWeighted_positive_integrable.mono_set ?_
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact ha.trans_le hx.1

#print axioms originWeighted_positive_integrable
#print axioms originWeighted_intervalIntegrable
end NormalizedQuarticGap
