/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightSeries
import NormalizedQuarticWeightRational
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology
namespace NormalizedQuarticGap

theorem qWeight_nonneg (q k : ℕ) (hq : 0 < q) : 0≤qWeight q k :=
  (mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise q k hq).1

theorem qWeightMass_pos (q : ℕ) (hq : 0 < q) : 0<qWeightMass q :=
  (by positivity : (0:ℝ)<Real.pi/(6*(q:ℝ)^2)).trans_le (qWeightMass_bounds q hq).1

/-- Full normalized reciprocal weights on positive integer mode labels.
The label zero is deliberately assigned zero. -/
def fullResWeight (q k : ℕ) : ℝ :=
  if k=0 then 0 else qWeight q (k-1)/qWeightMass q

theorem fullResWeight_succ (q k : ℕ) :
    fullResWeight q (k+1)=qWeight q k/qWeightMass q := by
  simp [fullResWeight]

theorem fullResWeight_nonneg (q k : ℕ) (hq : 0 < q) : 0≤fullResWeight q k := by
  unfold fullResWeight
  split
  · rfl
  · exact div_nonneg (qWeight_nonneg q (k-1) hq) (qWeightMass_pos q hq).le

theorem fullResWeight_summable (q : ℕ) (hq : 0 < q) :
    Summable (fun k : ℕ=>fullResWeight q (k+1)) := by
  simp_rw [fullResWeight_succ]
  exact (qWeight_summable q hq).div_const _

theorem fullResWeight_tsum (q : ℕ) (hq : 0 < q) :
    (∑' k : ℕ,fullResWeight q (k+1))=1 := by
  simp_rw [fullResWeight_succ,div_eq_mul_inv,tsum_mul_right]
  exact mul_inv_cancel₀ (qWeightMass_pos q hq).ne'

theorem fullResWeight_prefix_le_one (q N : ℕ) (hq : 0 < q) :
    (∑ k∈Finset.range N,fullResWeight q (k+1))≤1 := by
  rw [←fullResWeight_tsum q hq]
  exact (fullResWeight_summable q hq).sum_le_tsum _ (fun k _=>fullResWeight_nonneg q (k+1) hq)

theorem qWeight_positive_label (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    qWeight q (k-1)=4/(Real.pi*(4*(q:ℝ)^2*(k:ℝ)^2-1)) := by
  unfold qWeight
  rw [Nat.sub_add_cancel hk]
  have hqR : (1:ℝ)≤q := by exact_mod_cast hq
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hprod : 1≤(q:ℝ)^2*(k:ℝ)^2 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  have hd : 0<(q:ℝ)^2*(k:ℝ)^2-1/4 := by linarith
  have hd' : 0<4*(q:ℝ)^2*(k:ℝ)^2-1 := by linarith
  field_simp

theorem fullResWeight_q2_floor (k : ℕ) (hk : 0 < k) :
    (56/100:ℝ)/(k:ℝ)^2≤fullResWeight 2 k := by
  unfold fullResWeight
  rw [if_neg hk.ne',qWeight_positive_label 2 k (by decide) hk]
  norm_num only [Nat.cast_ofNat] at *
  have h := q2_weight_floor (k:ℝ) (qWeightMass 2) (by exact_mod_cast hk)
    (qWeightMass_pos 2 (by decide)) qWeightMass_q2_upper
  convert h using 1; ring

theorem fullResWeight_q3_floor (k : ℕ) (hk : 0 < k) :
    (59/100:ℝ)*36/(36*(k:ℝ)^2-1)≤fullResWeight 3 k := by
  unfold fullResWeight
  rw [if_neg hk.ne',qWeight_positive_label 3 k (by decide) hk]
  norm_num only [Nat.cast_ofNat] at *
  have h := q3_weight_floor (k:ℝ) (qWeightMass 3) (by exact_mod_cast hk)
    (qWeightMass_pos 3 (by decide)) qWeightMass_q3_upper
  convert h using 1; ring

#print axioms fullResWeight_tsum
#print axioms fullResWeight_prefix_le_one
#print axioms fullResWeight_q2_floor
#print axioms fullResWeight_q3_floor
end NormalizedQuarticGap
