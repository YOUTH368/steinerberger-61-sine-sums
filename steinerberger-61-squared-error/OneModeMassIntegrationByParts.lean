/- SPDX-License-Identifier: MIT -/
import OneModeActualMassCorrection
import SingleModeActualProfileDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate

def massPrimitive (p y : ℝ) : ℝ := y/2* |cosTailErrorProfile y|^p
def massDerivative (p y : ℝ) : ℝ := |cosTailErrorProfile y|^p/2+powerCorrectionLimit p y

theorem massPrimitive_hasDerivAt (p : ℝ) (hp : 2<p) (y : ℝ) (hy : y≠0) :
    HasDerivAt (massPrimitive p) (massDerivative p y) y := by
  have hd := (hasDerivAt_abs_rpow (cosTailErrorProfile y) (by linarith : 1<p)).comp y
    (actualProfile_hasDerivAt y hy)
  have h := ((hasDerivAt_id y).div_const 2).mul hd
  unfold massPrimitive massDerivative powerCorrectionLimit
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply,id_eq]
  field_simp

theorem powerCorrectionLimit_integrable (p : ℝ) (hp : 2<p) :
    Integrable (powerCorrectionLimit p) := by
  apply ((localLpEnvelope_integrable (p-1) (by linarith)).const_mul (p/2)).mono'
  · have hm := cosTailErrorProfile_measurable
    exact (show Measurable (powerCorrectionLimit p) by unfold powerCorrectionLimit; fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    unfold powerCorrectionLimit
    simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (show 0<p by linarith),abs_of_nonneg (show 0≤(2:ℝ) by norm_num),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have he : |cosTailErrorProfile y|^(p-2)* |cosTailErrorProfile y| = |cosTailErrorProfile y|^(p-1) := by
      by_cases h : cosTailErrorProfile y = 0
      · rw [h,abs_zero,mul_zero,Real.zero_rpow (by linarith)]
      · nth_rw 2 [← Real.rpow_one |cosTailErrorProfile y|]
        rw [←Real.rpow_add (abs_pos.mpr h)]
        congr 1
        ring
    calc
      _ = (p/2)*(|cosTailErrorProfile y|^(p-2)* |cosTailErrorProfile y|)* |Real.cos (2*Real.pi*y)| := by ring
      _ ≤ (p/2)*(|cosTailErrorProfile y|^(p-2)* |cosTailErrorProfile y|)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ ≤ _ := by rw [mul_one,he]; exact mul_le_mul_of_nonneg_left (cosTailErrorProfile_power_bound (p-1) (by linarith) y hy) (by positivity)

theorem massDerivative_integrable (p : ℝ) (hp : 2<p) : Integrable (massDerivative p) :=
  ((profile_power_integrable p (by linarith)).div_const 2).add (powerCorrectionLimit_integrable p hp)

theorem massPrimitive_near_bound (p y : ℝ) (hp : 2<p) (hy : |y|≤1) :
    ‖massPrimitive p y‖ ≤ ((logSinRateConst+2*p)^p/2)* |y|^((1/2):ℝ) := by
  by_cases h0 : y=0
  · subst y
    simp [massPrimitive]
  · have h := cosTailErrorProfile_power_bound p (by linarith) y h0
    unfold localLpEnvelope at h
    rw [if_pos hy] at h
    unfold massPrimitive
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _ ≤ |y|/2*((logSinRateConst+2*p)^p* |y|^(-(1/2):ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        have he : |y| * |y|^(-(1/2):ℝ) = |y|^((1/2):ℝ) := by
          nth_rw 1 [← Real.rpow_one |y|]
          rw [←Real.rpow_add (abs_pos.mpr h0)]
          congr 1
          norm_num
        rw [←he]
        ring

theorem massPrimitive_far_bound (p y : ℝ) (hp : 2<p) (hy : 1< |y|) :
    ‖massPrimitive p y‖ ≤ (1/2)* |y|^(-(p-1)) := by
  have hy0 : y≠0 := by intro h; simp [h] at hy; linarith
  have h := cosTailErrorProfile_power_bound p (by linarith) y hy0
  unfold localLpEnvelope at h
  rw [if_neg (not_le_of_gt hy)] at h
  unfold massPrimitive
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ |y|/2* |y|^(-p) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have he : |y| * |y|^(-p) = |y|^(-(p-1)) := by
        nth_rw 1 [← Real.rpow_one |y|]
        rw [←Real.rpow_add (abs_pos.mpr hy0)]
        congr 1
        ring
      rw [←he]
      ring

theorem massPrimitive_continuousAt_zero (p : ℝ) (hp : 2<p) :
    ContinuousAt (massPrimitive p) 0 := by
  unfold ContinuousAt
  have hz : massPrimitive p 0=0 := by simp [massPrimitive]
  rw [hz,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [(continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.eventually
      (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))] with y hy
    exact massPrimitive_near_bound p y hp hy.le
  · have hA : Tendsto (fun y : ℝ=>|y|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
    have h := (Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto.comp hA
    simp only [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] at h
    simpa using h.const_mul ((logSinRateConst+2*p)^p/2)

theorem massPrimitive_tendsto_top (p : ℝ) (hp : 2<p) :
    Tendsto (massPrimitive p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y : ℝ=> |y|) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simp [abs_of_nonneg hy]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [h.eventually (eventually_gt_atTop (1:ℝ))] with y hy
    exact massPrimitive_far_bound p y hp hy
  · simpa using ((tendsto_rpow_neg_atTop (show 0<p-1 by linarith)).comp h).const_mul (1/2:ℝ)

theorem massPrimitive_tendsto_bot (p : ℝ) (hp : 2<p) :
    Tendsto (massPrimitive p) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y : ℝ=> |y|) atBot atTop := by
    apply tendsto_neg_atBot_atTop.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    simp [abs_of_nonpos hy]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
  · filter_upwards [h.eventually (eventually_gt_atTop (1:ℝ))] with y hy
    exact massPrimitive_far_bound p y hp hy
  · simpa using ((tendsto_rpow_neg_atTop (show 0<p-1 by linarith)).comp h).const_mul (1/2:ℝ)

theorem powerCorrectionLimit_integral_eq (p : ℝ) (hp : 2<p) :
    (∫ y,powerCorrectionLimit p y) = -oneModeProfileMass p/2 := by
  have hi := massDerivative_integrable p hp
  have hc := massPrimitive_continuousAt_zero p hp
  have htop := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun x hx=>massPrimitive_hasDerivAt p hp x (ne_of_gt hx)) hi.integrableOn (massPrimitive_tendsto_top p hp)
  have hbot := integral_Iic_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun x hx=>massPrimitive_hasDerivAt p hp x (ne_of_lt hx)) hi.integrableOn (massPrimitive_tendsto_bot p hp)
  have hz : massPrimitive p 0=0 := by simp [massPrimitive]
  rw [hz,sub_zero] at htop hbot
  have hA := integral_add_compl (μ:=volume) (s:=Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic,hbot,htop,add_zero] at hA
  unfold massDerivative at hA
  rw [integral_add ((profile_power_integrable p (by linarith)).div_const 2)
    (powerCorrectionLimit_integrable p hp),integral_div] at hA
  unfold oneModeProfileMass
  linarith

theorem oneModeMicroMass_first_correction_exact (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*(oneModeMicroMass p n-oneModeProfileMass p)) atTop
      (𝓝 (-oneModeProfileMass p/2)) := by
  rw [← powerCorrectionLimit_integral_eq p hp]
  exact oneModeMicroMass_first_correction p hp

#print axioms oneModeMicroMass_first_correction_exact
end SingleModeSuperquadratic
