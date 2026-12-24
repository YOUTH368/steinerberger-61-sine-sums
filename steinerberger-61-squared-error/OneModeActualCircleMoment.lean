/- SPDX-License-Identifier: MIT -/
import OneModeActualCircleMass
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate

theorem oneModeCircleMoment_eq (p : ℝ) (n : ℕ) (hn : 2≤n) :
    (∫ y,singleModeRescaledMoment n p y) =
      (n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^p) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have he : singleModeRescaledMoment n p =
    (microWindow n).indicator (fun y=>|y| * |cosTailError n (y/n)|^p) := by
    funext y
    unfold singleModeRescaledMoment microWindow
    simp [indicator,abs_le]
  rw [he,integral_indicator (show MeasurableSet (microWindow n) from measurableSet_Icc)]
  unfold microWindow
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -((n:ℝ)/2)≤(n:ℝ)/2)]
  let f : ℝ→ℝ := fun x=>|x| * |cosTailError n x|^p
  have hf (y : ℝ) : |y| * |cosTailError n (y/(n:ℝ))|^p = (n:ℝ)*f ((n:ℝ)⁻¹*y) := by
    unfold f
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hN.le),div_eq_inv_mul]
    field_simp
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f (inv_ne_zero hN.ne')]
  simp only [inv_inv,smul_eq_mul]
  have h1 : (n:ℝ)⁻¹*(-((n:ℝ)/2)) = -(1/2:ℝ) := by field_simp
  have h2 : (n:ℝ)⁻¹*((n:ℝ)/2) = (1/2:ℝ) := by field_simp
  rw [h1,h2]
  unfold f
  ring

theorem oneModeActualCircleMoment_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)^2*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^p)) atTop
      (𝓝 (∫ y,|y| * |cosTailErrorProfile y|^p)) := by
  apply (singleMode_actual_firstMoment_tendsto p hp).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact oneModeCircleMoment_eq p n hn

#print axioms oneModeActualCircleMoment_tendsto
end SingleModeSuperquadratic
