/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open MeasureTheory intervalIntegral Set
namespace SharpGrouping

theorem abs_negative_power_intervalIntegrable (r : ℝ) (hr1 : r<1) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x|^(-r)) volume a b := by
  apply intervalIntegrable_of_even (fun x => by simp)
  intro x hx
  apply (intervalIntegrable_rpow' (a:=0) (b:=x) (r:=-r) (by linarith)).congr_uIoo
  intro t ht
  rw [uIoo_of_le hx.le] at ht
  change t^(-r)=|t|^(-r)
  rw [abs_of_pos ht.1]

theorem abs_negative_power_symmetric_integral (r R : ℝ) (hr1 : r<1) (hR : 0<R) :
    (∫ x in -R..R, |x|^(-r))=2*R^(1-r)/(1-r) := by
  have hpos : (∫ x in (0:ℝ)..R, |x|^(-r))=R^(1-r)/(1-r) := by
    rw [show (∫ x in (0:ℝ)..R, |x|^(-r))=∫ x in (0:ℝ)..R,x^(-r) by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hR.le] at hx
      change |x|^(-r)=x^(-r)
      rw [abs_of_nonneg hx.1],
      integral_rpow (Or.inl (by linarith : -1< -r)),
      show -r+1=1-r by ring,Real.zero_rpow (by linarith : 1-r≠0),sub_zero]
  have hneg : (∫ x in -R..(0:ℝ), |x|^(-r))=∫ x in (0:ℝ)..R, |x|^(-r) := by
    have h := intervalIntegral.integral_comp_neg (f:=fun x : ℝ=>|x|^(-r)) (a:=0) (b:=R)
    simpa only [abs_neg,neg_zero] using h.symm
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (abs_negative_power_intervalIntegrable r hr1 (-R) 0)
    (abs_negative_power_intervalIntegrable r hr1 0 R),hneg,hpos]
  ring

/-- Exact integrability of the reciprocal-power singularity on a full
scaled cell, centered at an arbitrary real lattice numerator. -/
theorem reciprocal_scaled_cell_integrable (r a j R : ℝ) (hr1 : r<1) (ha : 0<a) :
    IntegrableOn (fun x : ℝ => |a*x-j|^(-r))
      (Icc ((j-R)/a) ((j+R)/a)) volume := by
  by_cases hR : 0≤R
  · have h := ((abs_negative_power_intervalIntegrable r hr1 (-R) R).comp_sub_right j).comp_mul_left (c:=a)
    have he₁ : (-R+j)/a=(j-R)/a := by congr 1;ring
    have he₂ : (R+j)/a=(j+R)/a := by congr 1;ring
    rw [he₁,he₂] at h
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (div_le_div_of_nonneg_right (by linarith) ha.le)).1 h
  · rw [Icc_eq_empty_of_lt (div_lt_div_of_pos_right (by linarith) ha)]
    simp

/-- The full-cell integral of reciprocal distance power is exactly
2R^(1-r)/(a(1-r)), uniformly in its center j. -/
theorem reciprocal_scaled_cell_integral (r a j R : ℝ) (hr1 : r<1) (ha : 0<a) (hR : 0<R) :
    (∫ x in Icc ((j-R)/a) ((j+R)/a), |a*x-j|^(-r))=
      2*R^(1-r)/(a*(1-r)) := by
  have hlr : (j-R)/a≤(j+R)/a := div_le_div_of_nonneg_right (by linarith) ha.le
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlr]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => |x-j|^(-r)) ha.ne']
  rw [show a*((j-R)/a)=j-R by field_simp [ha.ne'],
      show a*((j+R)/a)=j+R by field_simp [ha.ne']]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |x|^(-r)) j,
      show j-R-j=-R by ring,show j+R-j=R by ring,
      abs_negative_power_symmetric_integral r R hr1 hR,smul_eq_mul]
  field_simp [ha.ne',show 1-r≠0 by linarith]

#print axioms abs_negative_power_intervalIntegrable
#print axioms reciprocal_scaled_cell_integrable
#print axioms reciprocal_scaled_cell_integral
end SharpGrouping
