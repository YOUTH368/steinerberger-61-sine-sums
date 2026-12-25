/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullWeight
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap

/-- Strengthened normalized weights for all denominator q≥2. -/
theorem fullResWeight_reciprocal_six (q k:ℕ) (hq:2≤q) (hk:0<k) :
    fullResWeight q k≤(13/20:ℝ)/((k:ℝ)^2) := by
  have hq0 : 0<q := by omega
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hqD : (0:ℝ)<(q:ℝ)^2-1/4 := by nlinarith
  have hq2 : (0:ℝ)<(q:ℝ)^2 := by positivity
  have hW := (qWeightMass_bounds q hq0).1
  have hqM := qWeightMass_pos q hq0
  have hQ := qWeight_pointwise q (k-1) hq0
  have hcast : (((k-1)+1:ℕ):ℝ)=k := by rw [Nat.sub_add_cancel hk]
  rw [hcast] at hQ
  rw [fullResWeight,if_neg hk.ne']
  have hcoef : (1/(Real.pi*((q:ℝ)^2-1/4)))/(Real.pi/(6*(q:ℝ)^2))≤13/20 := by
    have hπ : (314/100:ℝ)<Real.pi := by linarith [Real.pi_gt_d4]
    have hp2 : (314/100:ℝ)^2≤Real.pi^2 := pow_le_pow_left₀ (by norm_num) hπ.le 2
    have hsq : (4:ℝ)≤(q:ℝ)^2 := by nlinarith
    have hRatio : (q:ℝ)^2≤(16/15)*((q:ℝ)^2-1/4) := by linarith
    have hnum : (6:ℝ)*(16/15)≤(13/20)*(314/100)^2 := by norm_num
    have hnum' : (6:ℝ)*(16/15)≤(13/20)*Real.pi^2 :=
      hnum.trans (mul_le_mul_of_nonneg_left hp2 (by norm_num))
    have he : (1/(Real.pi*((q:ℝ)^2-1/4)))/(Real.pi/(6*(q:ℝ)^2))=
        6*(q:ℝ)^2/(Real.pi^2*((q:ℝ)^2-1/4)) := by
      field_simp [Real.pi_ne_zero,show (q:ℝ)≠0 by positivity,hqD.ne']
    rw [he,div_le_iff₀ (by positivity)]
    calc
      _≤6*(16/15)*((q:ℝ)^2-1/4) := by nlinarith only [hRatio]
      _≤((13/20)*Real.pi^2)*((q:ℝ)^2-1/4) := mul_le_mul_of_nonneg_right hnum' hqD.le
      _=_ := by ring
  calc
    _≤(1/(Real.pi*((q:ℝ)^2-1/4))*(1/(k:ℝ)^2))/qWeightMass q :=
      div_le_div_of_nonneg_right hQ.2 hqM.le
    _≤(1/(Real.pi*((q:ℝ)^2-1/4))*(1/(k:ℝ)^2))/(Real.pi/(6*(q:ℝ)^2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hW
    _=(1/(Real.pi*((q:ℝ)^2-1/4))/(Real.pi/(6*(q:ℝ)^2)))*(1/(k:ℝ)^2) := by ring
    _≤(13/20:ℝ)*(1/(k:ℝ)^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _=_ := by ring


#print axioms fullResWeight_reciprocal_six
end SineLargePower
