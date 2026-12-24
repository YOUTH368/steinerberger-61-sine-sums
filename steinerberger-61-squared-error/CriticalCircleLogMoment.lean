/- SPDX-License-Identifier: MIT -/
import CriticalActualLogMoment
import OneModeActualMaxBL
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate SuperquadraticMidpointActual SingleModeSuperquadratic

/-- The actual critical full microscopic absolute moment is twice its
positive-half integral, with exact physical circle rescaling. -/
theorem criticalCircleMoment_eq (n : ℕ) (hn : 4≤n) :
    (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ)) =
      2*(∫ y in (0:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) := by
  let R : ℝ := (n:ℝ)/2
  have hR : 0≤R := by unfold R;positivity
  rw [← oneModeCircleMoment_eq 2 n (by omega)]
  have he : singleModeRescaledMoment n 2 =
    (Icc (-R) R).indicator (fun y=>|y| * (cosTailError n (y/(n:ℝ)))^2) := by
    funext y
    unfold singleModeRescaledMoment
    by_cases hy : |y|≤R
    · have hy' := abs_le.mp hy
      simp [R,hy,hy',indicator,sq_abs]
    · have hy' : y ∉ Icc (-R) R := by
        simpa only [mem_Icc,←abs_le] using hy
      simp [R,hy,hy',indicator]
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith : -R≤R)]
  let f : ℝ→ℝ := fun y=>|y| * (cosTailError n (y/(n:ℝ)))^2
  have hfR : IntervalIntegrable f volume 0 R := by
    apply (criticalActualMoment_intervalIntegrable n (by omega) R hR le_rfl).congr
    intro y hy
    have hy0 : 0≤y := by rw [uIoc_of_le hR] at hy; exact hy.1.le
    simp [f,criticalActualMomentFun,abs_of_nonneg hy0]
  have hEven : Function.Even f := by
    intro y
    simp [f,neg_div,cosTailError_neg]
  have hfL : IntervalIntegrable f volume (-R) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f:=f) (a:=0) (b:=R)).mp hfR
    simp only [neg_zero] at h
    rw [show (fun x=>f (-x))=f from funext hEven] at h
    exact h.symm
  change (∫ y in -R..R,f y)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals hfL hfR]
  have hleft : (∫ y in -R..(0:ℝ), f y) = ∫ y in (0:ℝ)..R, f y := by
    have h := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=R)
    simp only [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun y _=>hEven y)
  rw [hleft]
  have hr : (∫ y in (0:ℝ)..R,f y) = ∫ y in (0:ℝ)..R,criticalActualMomentFun n y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hR] at hy
    simp [f,criticalActualMomentFun,abs_of_nonneg hy.1]
  rw [hr]
  ring

theorem criticalCircleMoment_log_bound (n : ℕ) (hn : 4≤n) :
    |(n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ)) -
      Real.log ((n:ℝ)/4)/(2*Real.pi)^2| ≤
      2*(2*(∫ y : ℝ,localLpEnvelope 2 y)+criticalMidpointConst+3) := by
  rw [criticalCircleMoment_eq n hn,show 2*(∫ y in (0:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) -
      Real.log ((n:ℝ)/4)/(2*Real.pi)^2 =
    2*((∫ y in (0:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) -
      Real.log ((n:ℝ)/4)/(2*(2*Real.pi)^2)) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul_of_nonneg_left (criticalActualMoment_log_bound n hn) (by norm_num)

/-- Exact critical log-normalized first absolute moment of the actual
periodic single-mode error law. -/
theorem criticalCircleMoment_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ)) /
      Real.log (n:ℝ)) atTop (𝓝 (1/(2*Real.pi)^2)) := by
  let c : ℝ := 1/(2*Real.pi)^2
  let K : ℝ := 2*(2*(∫ y : ℝ,localLpEnvelope 2 y)+criticalMidpointConst+3)
  let J : ℕ → ℝ := fun n=>(n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^(2:ℝ))
  have hl : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall : Tendsto (fun n : ℕ => (K+|c*Real.log 4|)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hz : Tendsto (fun n : ℕ => J n/Real.log (n:ℝ)-c) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
    have hn0 : 0<(n:ℝ) := by linarith
    have hl0 : 0<Real.log (n:ℝ) := Real.log_pos (by linarith)
    have h := criticalCircleMoment_log_bound n hn
    rw [Real.log_div hn0.ne' (by norm_num : (4:ℝ)≠0)] at h
    have hb : |J n-c*Real.log (n:ℝ)|≤K+|c*Real.log 4| := by
      have he : J n-c*Real.log (n:ℝ) =
        J n-(Real.log (n:ℝ)-Real.log 4)/(2*Real.pi)^2 + -(c*Real.log 4) := by unfold c;ring
      rw [he]
      exact (abs_add_le _ _).trans (by rw [abs_neg];exact add_le_add_left h _)
    rw [Real.norm_eq_abs,show J n/Real.log (n:ℝ)-c =
      (J n-c*Real.log (n:ℝ))/Real.log (n:ℝ) by field_simp,abs_div,abs_of_pos hl0]
    exact div_le_div_of_nonneg_right hb hl0.le
  have ht := hz.add_const c
  simp only [zero_add] at ht
  apply ht.congr
  intro n
  ring

#print axioms criticalCircleMoment_eq
#print axioms criticalCircleMoment_log_bound
#print axioms criticalCircleMoment_tendsto
end SineSquareTail
