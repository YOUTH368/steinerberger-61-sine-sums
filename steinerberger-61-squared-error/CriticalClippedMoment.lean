/- SPDX-License-Identifier: MIT -/
import CriticalNormalizedMaxBL
import OneModeActualNormalizedSumBL
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate SingleModeSuperquadratic SuperquadraticMidpointActual

theorem criticalClippedMoment_pointwise (n : ℕ) (hn : 2≤n) (ε x : ℝ) (hε : 0<ε)
    (hx : |x|≤1/2) :
    0≤(n:ℝ)^2*((|x|-min |x| ε)* |cosTailError n x|^(2:ℝ)) ∧
    (n:ℝ)^2*((|x|-min |x| ε)* |cosTailError n x|^(2:ℝ))≤1/(8*ε^2) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h0 := sub_nonneg.mpr (min_le_left |x| ε)
  constructor
  · positivity
  · by_cases hc : |x|≤ε
    · rw [min_eq_left hc,sub_self,zero_mul,mul_zero]
      positivity
    · have hxe : ε < |x| := lt_of_not_ge hc
      have hx0 : x≠0 := abs_pos.mp (hε.trans hxe)
      have h := cosine_discrete_tail_bound n (by omega) x hx0 hx
      rw [abs_neg] at h
      have hB : |cosTailError n x|≤1/(2*ε*(n:ℝ)) :=
        h.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
      have hdiff : |x|-min |x| ε≤1/2 := by
        rw [min_eq_right hxe.le]
        linarith
      rw [Real.rpow_two]
      calc
        _ ≤ (n:ℝ)^2*((1/2)*(1/(2*ε*(n:ℝ)))^2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdiff (pow_le_pow_left₀ (abs_nonneg _) hB 2) (sq_nonneg _) (by norm_num)) (by positivity)
        _ = _ := by field_simp; norm_num

/-- Clipping the physical distance at a fixed positive threshold changes
the critical log-scaled absolute moment only by a bounded remainder. -/
theorem criticalClippedMoment_error (n : ℕ) (hn : 2≤n) (ε : ℝ) (hε : 0<ε) :
    0≤(n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ))-
      ∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^(2:ℝ)) ∧
    (n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ))-
      ∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^(2:ℝ))≤1/(8*ε^2) := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^(2:ℝ)
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n 2).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn 2 (by norm_num)).1 _ _
  have hU : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul continuous_abs.continuousOn
  have hV : IntervalIntegrable (fun x=>min |x| ε * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul (continuous_abs.min continuous_const).continuousOn
  change 0≤(n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2),|x| * f x)-∫ x in (-(1/2):ℝ)..(1/2),min |x| ε*f x) ∧ _
  have he : (n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2),|x| * f x)-∫ x in (-(1/2):ℝ)..(1/2),min |x| ε*f x)=
      ∫ x in (-(1/2):ℝ)..(1/2),(n:ℝ)^2*((|x|-min |x| ε)*f x) := by
    simp_rw [sub_mul]
    rw [← intervalIntegral.integral_sub hU hV,intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun x=>(n:ℝ)^2*((|x|-min |x| ε)*f x)) volume (-(1/2)) (1/2) := by
    simp_rw [sub_mul]
    exact (hU.sub hV).const_mul _
  constructor
  · rw [he]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact (criticalClippedMoment_pointwise n hn ε x hε (abs_le.mpr hx)).1
  · change (n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2),|x| * f x)-∫ x in (-(1/2):ℝ)..(1/2),min |x| ε*f x)≤_
    rw [he]
    have h := intervalIntegral.integral_mono_on (by norm_num : (-(1/2):ℝ)≤1/2) hi
      (intervalIntegrable_const (c:=1/(8*ε^2))) (fun x hx=>
        (criticalClippedMoment_pointwise n hn ε x hε (abs_le.mpr hx)).2)
    norm_num at h ⊢
    linarith

theorem criticalClippedMoment_tendsto (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^(2:ℝ)) /
      Real.log (n:ℝ)) atTop (𝓝 (1/(2*Real.pi)^2)) := by
  let F (n : ℕ) := (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ))
  let G (n : ℕ) := (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^(2:ℝ))
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ=>(F n-G n)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hl : Tendsto (fun n : ℕ => (1/(8*ε^2))/Real.log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    obtain ⟨h0,h1⟩ := criticalClippedMoment_error n hn ε hε
    have he : F n-G n=(n:ℝ)^2*((∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ))-
      ∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^(2:ℝ)) := by unfold F G;ring
    rw [Real.norm_eq_abs,abs_div,he,abs_of_nonneg h0,abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact div_le_div_of_nonneg_right h1 (Real.log_nonneg (by linarith))
  have h := criticalCircleMoment_tendsto.sub ht
  simp only [sub_zero] at h
  apply h.congr
  intro n
  change F n/Real.log (n:ℝ)-(F n-G n)/Real.log (n:ℝ)=G n/Real.log (n:ℝ)
  ring

#print axioms criticalClippedMoment_error
#print axioms criticalClippedMoment_tendsto
end SineSquareTail
