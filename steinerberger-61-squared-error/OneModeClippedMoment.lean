/- SPDX-License-Identifier: MIT -/
import OneModeActualCircleMoment
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61

def singleModeClippedRescaled (n : ℕ) (p ε y : ℝ) : ℝ :=
  if |y|≤(n:ℝ)/2 then min |y| ((n:ℝ)*ε) * |cosTailError n (y/(n:ℝ))|^p else 0

theorem clippedRescaled_tendsto (p ε : ℝ) (hp : 2<p) (hε : 0<ε) :
    Tendsto (fun n : ℕ => ∫ y : ℝ, singleModeClippedRescaled n p ε y) atTop
      (𝓝 (∫ y : ℝ, |y| * |cosTailErrorProfile y|^p)) := by
  have hp1 : 1<p := by linarith
  have hB := (localLpEnvelope_integrable p hp1).add
    (localLpEnvelope_integrable (p-1) (by linarith : 1<p-1))
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun y => localLpEnvelope p y + localLpEnvelope (p-1) y)
  · refine Eventually.of_forall fun n => ?_
    have hmeas : Measurable (cosTailError n) := by
      unfold cosTailError
      apply Measurable.add
      · unfold Stein61.cosHarmonic
        fun_prop
      · exact Real.measurable_log.comp (by fun_prop)
    unfold singleModeClippedRescaled
    exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    unfold singleModeClippedRescaled
    by_cases hc : |y|≤(n:ℝ)/2
    · rw [if_pos hc,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hc' : |y|/(n:ℝ)≤1/2 := (div_le_iff₀ hnR).2 (by linarith)
      calc
        _ ≤ |y| * |cosTailError n (y/(n:ℝ))|^p := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ |y| * localLpEnvelope p y := mul_le_mul_of_nonneg_left
          (cosTailError_scaled_power_bound n (by omega) p (by linarith) y hy hc') (abs_nonneg _)
        _ ≤ _ := singleMode_weightedEnvelope_le p y hp
    · rw [if_neg hc,norm_zero]
      exact add_nonneg (localLpEnvelope_nonneg p y (by linarith))
        (localLpEnvelope_nonneg (p-1) y (by linarith))
  · exact hB
  · have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    have ht := (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p
      (Or.inr (by linarith : 0≤p))).tendsto.comp (cosTailError_scaled_tendsto y hy).abs
    have hlim := ht.const_mul |y|
    apply hlim.congr'
    have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (show (0:ℝ)<1/2 by norm_num)
    have hNε := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hε
    filter_upwards [tendsto_atTop.1 hN |y|,tendsto_atTop.1 hNε |y|] with n hn hnε
    have hw : |y|≤(n:ℝ)/2 := by linarith
    have hWε : |y|≤(n:ℝ)*ε := by linarith
    simp [singleModeClippedRescaled,hw,min_eq_left hWε]

theorem clippedRescaled_eq_circle (p ε : ℝ) (n : ℕ) (hn : 2≤n) :
    (∫ y,singleModeClippedRescaled n p ε y) =
      (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have he : singleModeClippedRescaled n p ε =
    (microWindow n).indicator (fun y=>min |y| ((n:ℝ)*ε) * |cosTailError n (y/n)|^p) := by
    funext y
    unfold singleModeClippedRescaled microWindow
    simp [indicator,abs_le]
  rw [he,integral_indicator (show MeasurableSet (microWindow n) from measurableSet_Icc)]
  unfold microWindow
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -((n:ℝ)/2)≤(n:ℝ)/2)]
  let f : ℝ→ℝ := fun x=>min |x| ε * |cosTailError n x|^p
  have hf (y : ℝ) : min |y| ((n:ℝ)*ε) * |cosTailError n (y/(n:ℝ))|^p = (n:ℝ)*f ((n:ℝ)⁻¹*y) := by
    unfold f
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hN.le),div_eq_inv_mul,←mul_assoc, mul_min_of_nonneg _ _ hN.le]
    rw [←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f (inv_ne_zero hN.ne')]
  simp only [inv_inv,smul_eq_mul]
  have h1 : (n:ℝ)⁻¹*(-((n:ℝ)/2)) = -(1/2:ℝ) := by field_simp
  have h2 : (n:ℝ)⁻¹*((n:ℝ)/2) = (1/2:ℝ) := by field_simp
  rw [h1,h2]
  unfold f
  ring

theorem oneModeClippedCircleMoment_tendsto (p ε : ℝ) (hp : 2<p) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>(n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p)) atTop
      (𝓝 (∫ y,|y| * |cosTailErrorProfile y|^p)) := by
  apply (clippedRescaled_tendsto p ε hp hε).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact clippedRescaled_eq_circle p ε n hn

#print axioms oneModeClippedCircleMoment_tendsto
end SingleModeSuperquadratic
