/- SPDX-License-Identifier: MIT -/
import QuarticOriginalSumConditionalComplete
import QuarticCanonicalGridMomentGap
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic

/-- Two distinct honest factorial-subsequence limits for the genuine full
original p=4 raw sum-budget BL distance, on its sharp n-scaled level. -/
theorem actualOriginalQuartic_raw_sumBL_factorial_limits :
    ∃ A B : ℝ, canonicalQuarticSumGap≤A-B ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 A) ∧
      Tendsto (fun k:ℕ=>((2*Nat.factorial k-1:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (2*Nat.factorial k-1) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 B) := by
  apply actualOriginalQuartic_sum_factorial_limits_of_gap
  filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
  exact actual_canonical_quartic_grid_sum_gap M (Nat.factorial M) hM (Nat.factorial_pos M)

/-- Genuine full original p=4 raw sum-budget BL coefficient has no finite real
limit, not merely a finite-prefix phenomenon. -/
theorem actualOriginalQuartic_raw_sumBL_no_limit :
    ¬∃ L : ℝ, Tendsto (fun n:ℕ=>(n:ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure n 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L) := by
  obtain ⟨A,B,hgap,hA,hB⟩ := actualOriginalQuartic_raw_sumBL_factorial_limits
  exact actualQuartic_no_limit_of_distinct_factorials canonicalQuarticSumGap A B
    canonicalQuarticSumGap_pos hgap hA hB

#print axioms actualOriginalQuartic_raw_sumBL_factorial_limits
#print axioms actualOriginalQuartic_raw_sumBL_no_limit
end SineResonance
