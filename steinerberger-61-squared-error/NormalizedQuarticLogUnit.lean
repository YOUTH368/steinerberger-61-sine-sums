/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticElementary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

def logUnitPolynomial (z : ℝ) : ℝ :=
    2*∑ i∈Finset.range 16,((z-1)/(z+1))^(2*i+1)/(2*(i:ℝ)+1)

theorem logUnitPolynomial_bounds (z:ℝ) (hz:1≤z) (hz2:z≤2) :
    logUnitPolynomial z≤Real.log z ∧ Real.log z≤logUnitPolynomial z+1/10^12 := by
  let r := (z-1)/(z+1)
  have hr : 0≤r := div_nonneg (by linarith) (by linarith)
  have hR : r≤1/3 := by
    unfold r
    apply (div_le_iff₀ (by linarith : 0<z+1)).2
    linarith
  have hr1 : r<1 := hR.trans_lt (by norm_num)
  have he : (1+r)/(1-r)=z := by
    unfold r
    field_simp [show z+1≠0 by linarith]
    ring
  have hL := Real.sum_range_le_log_div hr hr1 16
  have hU := Real.log_div_le_sum_range_add hr hr1 16
  rw [he] at hL hU
  have hP : logUnitPolynomial z=2*∑ i∈range 16,r^(2*i+1)/(2*i+1) := by
    unfold logUnitPolynomial r
    norm_cast
  have hp : r^(2*16+1)≤(1/3:ℝ)^33 := pow_le_pow_left₀ hr hR _
  have hs : r^2≤(1/3:ℝ)^2 := pow_le_pow_left₀ hr hR 2
  have hd : 0<1-r^2 := by nlinarith
  have hb : r^(2*16+1)/(1-r^2)≤(1/3:ℝ)^33/(1-(1/3)^2) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [hs]) |>.trans' (div_le_div_of_nonneg_right hp hd.le)
  have hsmall : 2*((1/3:ℝ)^33/(1-(1/3)^2))<1/10^12 := by norm_num
  rw [hP]
  constructor <;> linarith

#print axioms logUnitPolynomial_bounds
end NormalizedQuarticGap
