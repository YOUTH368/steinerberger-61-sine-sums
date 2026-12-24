/- SPDX-License-Identifier: MIT -/
import OneModeMassIntegrationByParts
import SharpSuperquadraticCellMass
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate

theorem oneModeMicroMass_eq_actualCircle (p : ℝ) (n : ℕ) (hn : 2≤n) :
    oneModeMicroMass p n = (n:ℝ)*(∫ x in (0:ℝ)..1, |cosTailError n x|^p) := by
  unfold oneModeMicroMass cutActualPower
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [integral_indicator (show MeasurableSet (microWindow n) from measurableSet_Icc)]
  unfold microWindow
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -((n:ℝ)/2)≤(n:ℝ)/2)]
  simp_rw [div_eq_mul_inv, mul_comm (_:ℝ) ((n:ℝ)⁻¹)]
  rw [intervalIntegral.integral_comp_mul_left (fun x=>|cosTailError n x|^p) (inv_ne_zero hN.ne')]
  simp only [inv_inv,smul_eq_mul]
  have h1 : (n:ℝ)⁻¹*(-((n:ℝ)*2⁻¹)) = -(1/2:ℝ) := by field_simp
  have h2 : (n:ℝ)⁻¹*((n:ℝ)*2⁻¹) = -(1/2:ℝ)+1 := by field_simp; ring
  rw [h1,h2]
  have hperiod : Function.Periodic (fun y=>|cosTailError n y|^p) 1 := by
    intro y
    change |cosTailError n (y+1)|^p=|cosTailError n y|^p
    rw [cosTailError_periodic_exact]
  rw [hperiod.intervalIntegral_add_eq _ 0,zero_add]

/-- Exact mass coefficient for the actual periodic one-frequency error. -/
theorem oneModeActualCircleMass_first_correction (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*((n:ℝ)*(∫ x in (0:ℝ)..1, |cosTailError n x|^p)-oneModeProfileMass p)) atTop
      (𝓝 (-oneModeProfileMass p/2)) := by
  apply (oneModeMicroMass_first_correction_exact p hp).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [oneModeMicroMass_eq_actualCircle p n hn]

#print axioms oneModeActualCircleMass_first_correction
end SingleModeSuperquadratic
