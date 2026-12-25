/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticM1LogWeight
import LargePowerSixWeightBound
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap SineResonance SineSquareTail Stein61Rate

theorem fullResWeight_log_bound_six (q:ℕ) (hq:2≤q) :
    (∑' k:ℕ,fullResWeight q (k+1)*Real.log ((k+1:ℕ):ℝ))≤(663/1000:ℝ) := by
  have hL : Summable (fun k:ℕ=>(13/20:ℝ)*logSqTerm (k+1)) :=
    ((summable_nat_add_iff 1).2 logSqTerm_summable).mul_left _
  have hBound (k:ℕ) : fullResWeight q (k+1)*Real.log ((k+1:ℕ):ℝ)≤(13/20:ℝ)*logSqTerm (k+1) := by
    unfold logSqTerm
    exact (mul_le_mul_of_nonneg_right (fullResWeight_reciprocal_six q (k+1) hq (by omega))
      (Real.log_nonneg (by exact_mod_cast show 1 ≤ k + 1 by omega))).trans_eq (by ring)
  have hs := hL.of_nonneg_of_le (fun k=>mul_nonneg (fullResWeight_nonneg q (k+1) (by omega))
    (Real.log_nonneg (by exact_mod_cast show 1 ≤ k+1 by omega))) hBound
  have hsum := hs.tsum_le_tsum hBound hL
  rw [tsum_mul_left] at hsum
  have h := logSqTerm_summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one,show logSqTerm 0=0 by simp [logSqTerm],zero_add] at h
  rw [h] at hsum
  have hb := logSqTerm_tsum_sharp
  have hb' : (∑' k : ℕ,logSqTerm k)≤102/100 := hb.trans (by linarith [Real.log_two_lt_d9])
  exact hsum.trans ((mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ)≤13/20)).trans (by norm_num))


#print axioms fullResWeight_log_bound_six
end SineLargePower
