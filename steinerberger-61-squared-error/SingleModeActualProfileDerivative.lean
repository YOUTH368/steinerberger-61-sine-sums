/- SPDX-License-Identifier: MIT -/
import GeneralLpKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option warningAsError true
noncomputable section
open MeasureTheory Filter intervalIntegral
open scoped Topology Interval
namespace SineSquareTail

/-- Finite-interval identity at arbitrary scale, including the removable
zero of the original finite continuous integrand. -/
theorem rescaledCosDiff_scale (a y t : ℝ) :
    rescaledCosDiff (a*y) t = y*rescaledCosDiff a (y*t) := by
  unfold rescaledCosDiff
  have he (s : ℝ) : Real.sin (a*y*t*s)=Real.sin (a*(y*t)*s) := by
    congr 1
    ring
  simp_rw [he]
  ring

theorem actualProfile_primitive_representation (y : ℝ) (hy : y ≠ 0) :
    cosTailErrorProfile y =
      (∫ t : ℝ in (0:ℝ)..y, rescaledCosDiff (2*Real.pi) t) +
      (Real.eulerMascheroniConstant + Real.log (2*Real.pi)) + Real.log y := by
  unfold cosTailErrorProfile
  simp_rw [rescaledCosDiff_scale (2*Real.pi) y]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left]
  simp only [mul_zero,mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_mul,abs_of_pos hpi,← mul_assoc,Real.log_mul
    (by positivity : 2*Real.pi≠0) (abs_ne_zero.mpr hy),Real.log_abs]
  ring

/-- Derivative of the actual formal microscopic profile (the negative of
the positive cosine tail convention). -/
theorem actualProfile_hasDerivAt (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt cosTailErrorProfile (Real.cos (2*Real.pi*y)/y) y := by
  let f := rescaledCosDiff (2*Real.pi)
  have hc : Continuous f := rescaledCosDiff_cont _
  have hI : HasDerivAt (fun u => ∫ t : ℝ in (0:ℝ)..u, f t) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := (hI.add_const (Real.eulerMascheroniConstant + Real.log (2*Real.pi))).add
      (Real.hasDerivAt_log hy)
  have hder : f y + y⁻¹ = Real.cos (2*Real.pi*y)/y := by
    unfold f
    rw [rescaledCosDiff_eq_quotient _ _ hy]
    field_simp
    ring
  rw [hder] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.eventually_mem hy] with z hz
  exact actualProfile_primitive_representation z hz

#print axioms rescaledCosDiff_scale
#print axioms actualProfile_primitive_representation
#print axioms actualProfile_hasDerivAt
end SineSquareTail
