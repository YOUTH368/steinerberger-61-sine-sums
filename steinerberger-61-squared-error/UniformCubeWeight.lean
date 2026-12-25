/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullWeight
import NormalizedQuarticWeightMassExact
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap

theorem fullResWeight_q2_strong_floor (k : ℕ) (hk : 0<k) :
    (582/1000:ℝ)*16/(16*(k:ℝ)^2-1) ≤ fullResWeight 2 k := by
  unfold fullResWeight
  rw [if_neg hk.ne',qWeight_positive_label 2 k (by decide) hk]
  norm_num only [Nat.cast_ofNat]
  have hW : 0<qWeightMass 2 := qWeightMass_pos 2 (by decide)
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hD : 0<16*(k:ℝ)^2-1 := by nlinarith
  have hden : 0<Real.pi*qWeightMass 2 := by positivity
  have hmass : Real.pi*qWeightMass 2=2-Real.pi/2 := by
    rw [qWeightMass_two_exact]
    field_simp [Real.pi_ne_zero]
  have hcoef : (582/1000:ℝ)*16≤4/(Real.pi*qWeightMass 2) := by
    apply (le_div_iff₀ hden).2
    rw [hmass]
    linarith [Real.pi_gt_d6]
  have hcoef' : (1164/125:ℝ)≤4/(Real.pi*qWeightMass 2) := by
    norm_num at hcoef ⊢
    exact hcoef
  calc
    _ ≤ (4/(Real.pi*qWeightMass 2))/(16*(k:ℝ)^2-1) :=
      div_le_div_of_nonneg_right hcoef' hD.le
    _ = _ := by field_simp [Real.pi_ne_zero,hW.ne',hD.ne']

#print axioms fullResWeight_q2_strong_floor
end NormalizedQuarticGap
