/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginNearScalarOnly
import NormalizedQuarticOriginGenericWeightedEnvelope
import NormalizedQuarticOriginProfile
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem originProfile_near (z:ℝ) (hz:0<z) (hlog:1≤-Real.log z) :
    |originProfile z|≤2*(-Real.log z+1) := by
  rw [originProfile_eq_tsum]
  have h := weighted_real_series_abs_bound originWeight
    (fun k=>originScalar (((k+1:ℕ):ℝ)*z)) (-Real.log z+1)
    originWeight_summable originWeight_nonneg (by
      intro k
      let y := ((k+1:ℕ):ℝ)*z
      have hk : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
      have hzy : z≤y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hz.le
      unfold originScalar
      rw [abs_neg]
      exact actualScaledScalar_near_envelope z y hz hzy hlog)
  rw [originWeight_sum] at h
  exact h

theorem originProfile_near_cutoff (z:ℝ) (hz:z∈Set.Ioo (0:ℝ) (1/4096)) :
    |originProfile z|≤2*(-Real.log z+1) := by
  have h := Real.log_le_log hz.1 hz.2.le
  exact originProfile_near z hz.1 (by linarith [originLogCutoff.2])

#print axioms originProfile_near_cutoff
end NormalizedQuarticGap
