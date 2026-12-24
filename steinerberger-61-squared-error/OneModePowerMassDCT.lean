/- SPDX-License-Identifier: MIT -/
import OneModePowerCorrection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

def microWindow (n : ℕ) : Set ℝ := Icc (-((n:ℝ)/2)) ((n:ℝ)/2)

def truncatedPowerCorrection (p : ℝ) (n : ℕ) : ℝ→ℝ :=
  (microWindow n).indicator (scaledPowerCorrection p n)

def powerCorrectionBound (p : ℝ) : ℝ→ℝ := fun y =>
  p*(1+Real.pi^2/24)*(2:ℝ)^(p-1)*(1+(1+Real.pi^2/24)^(p-1))*localLpEnvelope (p-1) y

theorem truncatedPowerCorrection_measurable (p : ℝ) (n : ℕ) :
    Measurable (truncatedPowerCorrection p n) := by
  unfold truncatedPowerCorrection
  apply Measurable.indicator _ measurableSet_Icc
  unfold scaledPowerCorrection
  have hP := cosTailErrorProfile_measurable
  unfold cosTailError Stein61.cosHarmonic
  fun_prop

theorem powerCorrectionBound_integrable (p : ℝ) (hp : 2<p) :
    Integrable (powerCorrectionBound p) :=
  (localLpEnvelope_integrable (p-1) (by linarith)).const_mul _

theorem truncatedPowerCorrection_dominated (p : ℝ) (hp : 2<p) (n : ℕ) (hn : 2≤n) :
    ∀ᵐ y : ℝ ∂volume, ‖truncatedPowerCorrection p n y‖≤powerCorrectionBound p y := by
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  unfold truncatedPowerCorrection
  by_cases h : y∈microWindow n
  · rw [indicator_of_mem h,Real.norm_eq_abs]
    exact actual_power_correction_envelope p hp n hn y hy (abs_le.mpr h)
  · rw [indicator_of_notMem h,norm_zero]
    unfold powerCorrectionBound
    have hE := localLpEnvelope_nonneg (p-1) y (by linarith)
    positivity

theorem truncatedPowerCorrection_integrable (p : ℝ) (hp : 2<p) (n : ℕ) (hn : 2≤n) :
    Integrable (truncatedPowerCorrection p n) :=
  (powerCorrectionBound_integrable p hp).mono' (truncatedPowerCorrection_measurable p n).aestronglyMeasurable
    (truncatedPowerCorrection_dominated p hp n hn)

/-- Exact DCT for the microscopic scaled power error, including the moving
window. The majorant is integrable precisely in the superquadratic regime. -/
theorem truncatedPowerCorrection_integral_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n=>∫ y, truncatedPowerCorrection p n y) atTop
      (𝓝 (∫ y,powerCorrectionLimit p y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (powerCorrectionBound p)
  · exact Eventually.of_forall (fun n=>(truncatedPowerCorrection_measurable p n).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact truncatedPowerCorrection_dominated p hp n hn
  · exact powerCorrectionBound_integrable p hp
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    apply (actual_power_correction_pointwise p (by linarith) y hy).congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (2* |y|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnR : (N:ℝ)≤n := by exact_mod_cast hn
    have h : y∈microWindow n := abs_le.mp (by linarith : |y|≤(n:ℝ)/2)
    exact (indicator_of_mem h _).symm

def truncatedProfileTail (p : ℝ) (n : ℕ) : ℝ→ℝ :=
  (microWindow n)ᶜ.indicator (fun y=>(n:ℝ)* |cosTailErrorProfile y|^p)

theorem truncatedProfileTail_measurable (p : ℝ) (n : ℕ) :
    Measurable (truncatedProfileTail p n) := by
  unfold truncatedProfileTail
  apply Measurable.indicator _ measurableSet_Icc.compl
  have h := cosTailErrorProfile_measurable
  fun_prop

theorem profile_power_integrable (p : ℝ) (hp : 1<p) :
    Integrable (fun y=>|cosTailErrorProfile y|^p) := by
  apply (localLpEnvelope_integrable p hp).mono'
  · have h := cosTailErrorProfile_measurable
    exact (show Measurable (fun y=>|cosTailErrorProfile y|^p) by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact cosTailErrorProfile_power_bound p (by linarith) y hy

theorem truncatedProfileTail_integral_tendsto_zero (p : ℝ) (hp : 2<p) :
    Tendsto (fun n=>∫ y, truncatedProfileTail p n y) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop)
    (F:=fun n=>truncatedProfileTail p n) (f:=fun _ : ℝ=>0)
    (fun y=>2*localLpEnvelope (p-1) y)
  rw [integral_zero] at h
  apply h
  · exact Eventually.of_forall (fun n=>(truncatedProfileTail_measurable p n).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    unfold truncatedProfileTail
    by_cases hyW : y∈microWindow n
    · rw [indicator_of_notMem (show y ∉ (microWindow n)ᶜ from fun h=>h hyW),norm_zero]
      have h := localLpEnvelope_nonneg (p-1) y (by linarith)
      positivity
    · rw [indicator_of_mem hyW,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hN : (n:ℝ)/2< |y| := by
        by_contra! hh
        exact hyW (abs_le.mp hh)
      have hnR : 2≤(n:ℝ) := by exact_mod_cast hn
      have hy1 : 1< |y| := by linarith
      have hy0 : 0< |y| := abs_pos.mpr hy
      have hP := cosTailErrorProfile_power_bound p (by linarith) y hy
      unfold localLpEnvelope
      rw [if_neg (not_le_of_gt hy1)]
      unfold localLpEnvelope at hP
      rw [if_neg (not_le_of_gt hy1)] at hP
      calc
        _ ≤ (n:ℝ)* |y|^(-p) := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)
        _ ≤ (2* |y|)* |y|^(-p) := mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hy0.le _)
        _ = _ := by
          rw [mul_assoc]
          nth_rw 1 [←Real.rpow_one |y|]
          rw [←Real.rpow_add hy0]
          congr 2
          ring
  · exact (localLpEnvelope_integrable (p-1) (by linarith)).const_mul 2
  · apply Eventually.of_forall
    intro y
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (2* |y|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnR : (N:ℝ)≤n := by exact_mod_cast hn
    have hyW : y∈microWindow n := abs_le.mp (by linarith : |y|≤(n:ℝ)/2)
    exact (indicator_of_notMem (show y ∉ (microWindow n)ᶜ from fun h=>h hyW) _).symm

#print axioms truncatedPowerCorrection_integral_tendsto
#print axioms truncatedProfileTail_integral_tendsto_zero
end SingleModeSuperquadratic
