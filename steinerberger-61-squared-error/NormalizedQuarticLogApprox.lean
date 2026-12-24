/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticLogUnit
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

theorem logDyadicPolynomial_bounds (z u:ℝ) (j:ℤ) (hu:1≤u) (hu2:u≤2)
    (he:z=2^j*u) :
    |Real.log z-(logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2)|≤(1+|(j:ℝ)|)/10^12 := by
  have hp : 0<u := by linarith
  have h2 := logUnitPolynomial_bounds 2 (by norm_num) (by norm_num)
  have hU := logUnitPolynomial_bounds u hu hu2
  have hlog : Real.log z=Real.log u+(j:ℝ)*Real.log 2 := by
    rw [he,Real.log_mul (zpow_ne_zero _ (by norm_num)) hp.ne',Real.log_zpow,add_comm]
  rw [hlog]
  have H : Real.log u+(j:ℝ)*Real.log 2-(logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2)=
      (Real.log u-logUnitPolynomial u)+(j:ℝ)*(Real.log 2-logUnitPolynomial 2) := by ring
  rw [H]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hU.1),abs_of_nonneg (sub_nonneg.mpr h2.1)]
  calc
    _ ≤ 1/10^12+|(j:ℝ)| *(1/10^12) := add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    _=_ := by ring

#print axioms logDyadicPolynomial_bounds
end NormalizedQuarticGap
