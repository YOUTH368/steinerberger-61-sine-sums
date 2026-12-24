/- SPDX-License-Identifier: MIT -/
import CriticalCircleLogMoment
import CosineTailMixed
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace ENNReal
namespace SineSquareTail
open Stein61Rate SingleModeSuperquadratic

/-- Exact finite-n mass for the actual one-mode square error, by the true
L² Fourier tail and the actual a.e. identification. -/
theorem criticalHalfMass_eq (n : ℕ) :
    halfMass n 2 = (n:ℝ)*tail (n+1)/2 := by
  rw [halfMass_eq_circle]
  have h := norm_cosineTail_sq (a:=1) (by decide) n
  rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h
  have he : (∫ x : ℝ, |cosTailError n x|^(2:ℝ) ∂unitMeasure) =
    ∫ x : ℝ, ⟪(cosineTail 1 n : ℝ→ℝ) x,(cosineTail 1 n : ℝ→ℝ) x⟫_ℝ ∂unitMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_cosineTail_eq_neg_cosTailError 0 n] with x hx
    simp only [Nat.cast_zero,zero_add,one_mul] at hx
    rw [hx,Real.rpow_two, sq_abs]
    simp [sq_abs]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change (n:ℝ)*(∫ x : ℝ, |cosTailError n x|^(2:ℝ) ∂unitMeasure)=_
  rw [he,h]
  ring

theorem criticalHalfMass_error (n : ℕ) (hn : 0<n) :
    |halfMass n 2-1/2|≤1/(2*(n:ℝ)) := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have h := real_cutoff_error hnR
  rw [Nat.floor_natCast] at h
  rw [criticalHalfMass_eq,show (n:ℝ)*tail (n+1)/2-1/2 =
    ((n:ℝ)/2)*(tail (n+1)-1/(n:ℝ)) by field_simp,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)/2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(n:ℝ)/2)).trans_eq (by field_simp)

theorem criticalHalfMass_tendsto : Tendsto (fun n => halfMass n 2) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ=>1/(2*(n:ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (1/2:ℝ)
    rw [mul_zero] at h
    apply h.congr
    intro n
    simp [div_eq_mul_inv, mul_comm]
  have hzero : Tendsto (fun n=>halfMass n 2-1/2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact criticalHalfMass_error n (by omega)
  have h := hzero.add_const (1/2:ℝ)
  simp only [zero_add] at h
  exact h.congr (fun _=>sub_add_cancel _ _)

/-- Critical microscopic mass C₂=1/2, matching the actual finite law.
This DCT uses the envelope for p>1, not the p>2 first-moment assumption. -/
theorem criticalProfileMass_eq : oneModeProfileMass 2 = 1/2 := by
  have hmeas : ∀ n : ℕ, Measurable (cosTailError n) := by
    intro n
    unfold cosTailError
    apply Measurable.add
    · unfold Stein61.cosHarmonic
      fun_prop
    · exact Real.measurable_log.comp (by fun_prop)
  have hlim : Tendsto (fun n : ℕ => ∫ y,cutActualPower 2 n y) atTop
      (𝓝 (∫ y, |cosTailErrorProfile y|^(2:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=localLpEnvelope 2)
    · refine Eventually.of_forall fun n=>?_ 
      have h : Measurable (fun y=> |cosTailError n (y/(n:ℝ))|^(2:ℝ)) := by
        have hh:=hmeas n
        fun_prop
      exact (h.indicator measurableSet_Icc).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff];simp
      filter_upwards [hz] with y hy
      unfold cutActualPower microWindow
      by_cases hc : y∈Icc (-((n:ℝ)/2)) ((n:ℝ)/2)
      · rw [indicator_of_mem hc,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        have hc' : |y|/(n:ℝ)≤1/2 := (div_le_iff₀ hn0).2 (by have := abs_le.mpr hc;linarith)
        exact cosTailError_scaled_power_bound n (by omega) 2 (by norm_num) y hy hc'
      · rw [indicator_of_notMem hc,norm_zero]
        exact localLpEnvelope_nonneg 2 y (by norm_num)
    · exact localLpEnvelope_integrable 2 (by norm_num)
    · have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff];simp
      filter_upwards [hz] with y hy
      have ht := (cosTailError_scaled_tendsto y hy).abs.pow 2
      simp only [←Real.rpow_natCast] at ht
      apply ht.congr'
      have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
        (show (0:ℝ)<1/2 by norm_num)
      filter_upwards [tendsto_atTop.1 hN |y|] with n hn
      have hc : y ∈ microWindow n := by
        unfold microWindow
        exact abs_le.mp (by linarith)
      simp [cutActualPower,hc]
  have hHalf : Tendsto (fun n : ℕ => ∫ y,cutActualPower 2 n y) atTop (𝓝 (1/2)) := by
    apply criticalHalfMass_tendsto.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [halfMass_eq_circle,←oneModeMicroMass_eq_actualCircle 2 n hn,oneModeMicroMass]
  exact tendsto_nhds_unique hlim hHalf

#print axioms criticalHalfMass_eq
#print axioms criticalHalfMass_error
#print axioms criticalProfileMass_eq
end SineSquareTail
