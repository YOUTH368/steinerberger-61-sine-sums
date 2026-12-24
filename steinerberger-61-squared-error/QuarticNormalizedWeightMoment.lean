/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedWeightLog
import QuarticMomentGapAbstract
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

theorem normalizedResProfile_eq_finite (q : ℕ) (K : Finset ℕ) :
    normalizedResProfile q K=finiteResProfile K (normalizedResWeight q K) := by
  funext y
  unfold normalizedResProfile finiteResProfile
  apply sum_congr rfl
  intro m hm
  ring

theorem normalizedResProfile_measurable (q : ℕ) (K : Finset ℕ) :
    Measurable (normalizedResProfile q K) := by
  unfold normalizedResProfile
  have h := cosTailErrorProfile_measurable
  fun_prop

private theorem quartic_abs_power (x : ℝ) : |x|^(4:ℝ)=x^4 := by
  rw [Real.rpow_ofNat]
  calc
    |x|^4 = (|x|^2)^2 := by ring
    _ = (x^2)^2 := by rw [sq_abs]
    _ = x^4 := by ring

theorem normalizedResProfile_four_integrable (q : ℕ) (K : Finset ℕ)
    (hK : ∀ k∈K,0 < k) :
    Integrable (fun y=>normalizedResProfile q K y^4) := by
  rw [normalizedResProfile_eq_finite]
  have h := finiteResProfile_power_integrable K (normalizedResWeight q K) hK 4 (by norm_num)
  apply h.congr
  filter_upwards with y
  rw [quartic_abs_power]

theorem normalizedResProfile_firstMoment_integrable (q : ℕ) (K : Finset ℕ)
    (hK : ∀ k∈K,0 < k) :
    Integrable (fun y=>|y| * normalizedResProfile q K y^4) := by
  let C := finiteProfileBound K (normalizedResWeight q K) 4
  have hC : 0≤C := finiteProfileBound_nonneg _ _ _
  have hB := ((localLpEnvelope_integrable 4 (by norm_num)).add
      (localLpEnvelope_integrable 3 (by norm_num))).const_mul C
  apply hB.mono'
  · have hm := normalizedResProfile_measurable q K
    exact (show Measurable (fun y=>|y| * normalizedResProfile q K y^4) by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),normalizedResProfile_eq_finite]
    have h := finiteResProfile_envelope K (normalizedResWeight q K) hK 4 y (by norm_num) hy
    rw [quartic_abs_power] at h
    have hw := singleMode_weightedEnvelope_le 4 y (by norm_num)
    calc
      _ ≤ |y| * (C*localLpEnvelope 4 y) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = C*(|y| * localLpEnvelope 4 y) := by ring
      _ ≤ C*(localLpEnvelope 4 y+localLpEnvelope 3 y) := by
        apply mul_le_mul_of_nonneg_left _ hC
        norm_num at hw ⊢
        exact hw

theorem normalizedResProfile_moment_gap (q : ℕ) (K : Finset ℕ)
    (hq : 0<q) (hK : ∀ k∈K,0 < k) (h1 : 1∈K) :
    1/1000 ≤ (∫ y,normalizedResProfile q K y^4)/2-
      (∫ y,|y| * normalizedResProfile q K y^4) :=
  quartic_moment_gap_of_log_and_far (normalizedResProfile q K)
    (normalizedResProfile_measurable q K) (normalizedResProfile_four_integrable q K hK)
    (normalizedResProfile_firstMoment_integrable q K hK)
    (normalizedResProfile_log_lower q K hq hK h1)
    (normalizedResProfile_far q K hq hK h1)

#print axioms normalizedResProfile_four_integrable
#print axioms normalizedResProfile_firstMoment_integrable
#print axioms normalizedResProfile_moment_gap
end SineResonance
