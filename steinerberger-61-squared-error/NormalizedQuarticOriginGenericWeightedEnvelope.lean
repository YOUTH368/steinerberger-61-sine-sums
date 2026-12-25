/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
set_option warningAsError true
noncomputable section
open Filter Finset
namespace NormalizedQuarticGap

/-- Elementary weighted-series absolute bound. -/
theorem weighted_real_series_abs_bound (w f:ℕ→ℝ) (C:ℝ)
    (hw:Summable w) (hwn:∀k,0≤w k) (hf:∀k,|f k|≤C) :
    |∑' k:ℕ,w k*f k|≤(∑' k:ℕ,w k)*C := by
  have hM := hw.mul_right C
  have hle : ∀k, |w k*f k|≤w k*C := by
    intro k
    rw [abs_mul,abs_of_nonneg (hwn k)]
    exact mul_le_mul_of_nonneg_left (hf k) (hwn k)
  have hs := hM.of_nonneg_of_le (fun _=>abs_nonneg _) hle
  have h := norm_tsum_le_tsum_norm (f:=fun k:ℕ=>w k*f k)
    (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at h
  refine h.trans ((hs.tsum_le_tsum hle hM).trans_eq ?_)
  rw [tsum_mul_right]

/-- Same bound with separate first term and a uniform bound on the tail. -/
theorem weighted_real_series_abs_bound_first (w f:ℕ→ℝ) (C0 C:ℝ)
    (hw:Summable w) (hwn:∀k,0≤w k)
    (hs:Summable (fun k=>w k*f k)) (hf0:|f 0|≤C0)
    (hf:∀ k,|f (k+1)|≤C) :
    |∑' k:ℕ,w k*f k|≤w 0*C0+(∑' k:ℕ,w (k+1))*C := by
  have hTail := weighted_real_series_abs_bound (fun k=>w (k+1)) (fun k=>f (k+1)) C
    ((summable_nat_add_iff 1).2 hw) (fun k=>hwn (k+1)) hf
  have hFirst : |w 0*f 0|≤w 0*C0 := by
    rw [abs_mul,abs_of_nonneg (hwn 0)]
    exact mul_le_mul_of_nonneg_left hf0 (hwn 0)
  rw [←hs.sum_add_tsum_nat_add 1,Finset.sum_range_one]
  exact (abs_add_le _ _).trans (add_le_add hFirst hTail)

#print axioms weighted_real_series_abs_bound
#print axioms weighted_real_series_abs_bound_first
end NormalizedQuarticGap
