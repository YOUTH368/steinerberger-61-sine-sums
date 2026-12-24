/- SPDX-License-Identifier: MIT -/
import CriticalMassExact
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate SingleModeSuperquadratic

theorem criticalOneModeTest_upper (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hb : ∀ x, |ψ x|≤1) (hL : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |oneModeTest n 2 ψ|≤|halfMass n 2-oneModeProfileMass 2|+halfMoment n 2 := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^(2:ℝ)
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n 2).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn 2 (by norm_num)).1 _ _
  have hψ : IntervalIntegrable (fun x=>ψ x*f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul hc.continuousOn
  have hψ0 : IntervalIntegrable (fun x=>ψ 0*f x) volume (-(1/2)) (1/2) := hI.const_mul _
  have hD := hψ.sub hψ0
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul continuous_abs.continuousOn
  have he : oneModeTest n 2 ψ = (halfMass n 2-oneModeProfileMass 2)*ψ 0+
      (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(ψ x-ψ 0)*f x) := by
    unfold oneModeTest halfMass
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hψ hψ0,intervalIntegral.integral_const_mul]
    unfold f
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
  apply add_le_add
  · exact mul_le_of_le_one_right (abs_nonneg _) (hb 0)
  · unfold halfMoment
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
    refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
    apply intervalIntegral.integral_mono_on h0
    · exact (show IntervalIntegrable (fun x=>(ψ x-ψ 0)*f x) volume (-(1/2)) (1/2) by simp_rw [sub_mul]; exact hD).abs
    · exact hM
    · intro x _
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)

theorem critical_gap_test_exact (n : ℕ) : oneModeTest n 2 circleGap = halfMoment n 2 := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^(2:ℝ)
  unfold oneModeTest halfMoment
  have hg : circleGap 0=0 := by rw [circleGap_eq_on_half (by norm_num) (by norm_num)]
  rw [hg,mul_zero,sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
  change circleGap x * |cosTailError n x|^(2:ℝ) = |x| * |cosTailError n x|^(2:ℝ)
  rw [gap_abs_half x (abs_le.mpr hx)]

theorem criticalMaxBL_bounds (n : ℕ) (hn : 2≤n) :
    halfMoment n 2 ≤ oneModeMaxBL n 2 ∧
    oneModeMaxBL n 2 ≤ halfMoment n 2+1/(2*(n:ℝ)) := by
  have hM : 0≤halfMoment n 2 := by
    unfold halfMoment
    exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg (by norm_num)
      (fun x _=>mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hu : ∀ z∈oneModeMaxBLValues n 2,z≤halfMoment n 2+1/(2*(n:ℝ)) := by
    intro z hz
    obtain ⟨ψ,hc,_,hb,hL,rfl⟩ := hz
    have h := criticalOneModeTest_upper n hn ψ hc hb hL
    rw [criticalProfileMass_eq] at h
    exact h.trans (by linarith [criticalHalfMass_error n (by omega)])
  have hv : halfMoment n 2 ∈ oneModeMaxBLValues n 2 := by
    refine ⟨circleGap,?_,?_,?_,?_,?_⟩
    · have h : LipschitzWith 1 circleGap := LipschitzWith.of_dist_le_mul fun x y=>by
        simpa [Real.dist_eq] using gap_test_lipschitz x y
      exact h.continuous
    · intro x
      have h := gap_test_periodic x
      change circleGap (x+1)-1=circleGap x-1 at h
      linarith
    · intro x
      have h := circleGap_bounds x
      rw [abs_of_nonneg h.1]
      linarith
    · intro x y
      simpa only [sub_sub_sub_cancel_right] using gap_test_lipschitz x y
    · rw [critical_gap_test_exact,abs_of_nonneg hM]
  unfold oneModeMaxBL
  exact ⟨le_csSup ⟨_,hu⟩ hv,csSup_le ⟨_,hv⟩ hu⟩

/-- For the true one-mode raw periodic maximum-budget BL distance at
p=2, the exact logarithmic leading coefficient is 1/(4π²). -/
theorem criticalMaxBL_tendsto :
    Tendsto (fun n : ℕ=>(n:ℝ)*oneModeMaxBL n 2/Real.log (n:ℝ)) atTop
      (𝓝 (1/(2*Real.pi)^2)) := by
  have hMom : Tendsto (fun n : ℕ => (n:ℝ)*halfMoment n 2/Real.log (n:ℝ)) atTop
      (𝓝 (1/(2*Real.pi)^2)) := by
    apply criticalCircleMoment_tendsto.congr
    intro n
    unfold halfMoment
    ring
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ=>(1/2:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have ht := hMom.add hsmall
  simp only [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hMom ht
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (criticalMaxBL_bounds n hn).1 (Nat.cast_nonneg _))
      (Real.log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hn0 : 0<(n:ℝ) := by linarith
    calc
      _ ≤ (n:ℝ)*(halfMoment n 2+1/(2*(n:ℝ)))/Real.log (n:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (criticalMaxBL_bounds n hn).2 hn0.le)
          (Real.log_nonneg (by linarith))
      _ = _ := by field_simp

#print axioms criticalMaxBL_bounds
#print axioms criticalMaxBL_tendsto
end SineSquareTail
