/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightedNearTail
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
/-- General weighted quartic tail bound with an explicit reciprocal envelope. -/
theorem weightedQuartic_far_cap_constant (H : ℝ→ℝ) (z A : ℝ) (hz : 0 < z) (_hA : 0 ≤ A)
    (hi : IntegrableOn (fun x=>x*|H x|^4) (Ioi z))
    (hH : ∀ x ∈ Ioi z, |H x| ≤ A/x) :
    (∫ x in Ioi z,x*|H x|^4) ≤ A^4/(2*z^2) := by
  have hg : IntegrableOn (fun x:ℝ=>A^4*x^(-3:ℝ)) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hz).const_mul _
  have hh : ∀x∈Ioi z,x*|H x|^4≤A^4*x^(-3:ℝ) := by
    intro x hx
    have hx' : 0<x:=hz.trans hx
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hH x hx) 4) hx'.le
    refine hpow.trans_eq ?_
    rw [Real.rpow_neg hx'.le,Real.rpow_ofNat]
    field_simp [hx'.ne']
  have hm:=setIntegral_mono_on hi hg measurableSet_Ioi hh
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hz] at hm
  have he : A^4*(-z^((-3:ℝ)+1)/((-3:ℝ)+1))=A^4/(2*z^2) := by
    norm_num [show (-3:ℝ)+1= -2 by norm_num,Real.rpow_neg hz.le]
    ring
  exact hm.trans_eq he
#print axioms weightedQuartic_far_cap_constant
end NormalizedQuarticGap
