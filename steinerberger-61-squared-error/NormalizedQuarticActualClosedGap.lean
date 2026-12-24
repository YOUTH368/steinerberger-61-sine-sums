/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCanonicalActualGap
import QuarticFiniteDenominatorAggregates
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

/-- Uniform positive separation of the genuine canonical finite
probability-normalized maximum BL coefficient LPs, eventually in
the actual Fourier prefix. No supplied comparison hypothesis. -/
theorem actualQuartic_normalized_max_eventual_grid_gap :
    ∀ᶠ N in atTop,normalizedWeakGap ≤
      quarticNormalizedResidueLP false N 0 - quarticNormalizedResidueLP false N 2 := by
  filter_upwards [eventually_ge_atTop (390:ℕ),truncatedM_one_eventually_lower] with N hN hM₁
  apply canonicalQuarticGrid_gap_from_aggregates N hN hM₁
  · exact (canonicalGridOtail_bounds N).2
  · exact (canonicalGridBtotal_bounds N).2
  · exact (canonicalGridTtail_bounds N).2

/-- Distinct actual normalized p=4 maximum-budget BL subsequence
coefficients along 2k! and 2k!+2. Exact uniform separation from
the weak 1/3 cubic certificate exceeds 1/4,000,000. No claim for
the sum budget and no stronger 2/5 certificate is used. -/
theorem actualQuartic_normalized_max_distinct_factorial_limits :
    ∃ A B : ℝ, (1:ℝ)/4000000 < A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure false (2*Nat.factorial k+2)) atTop (𝓝 B) := by
  obtain ⟨A,B,hAB,hA,hB⟩ :=
    (actualQuartic_normalized_max_distinct_of_eventual_grid_gap
      actualQuartic_normalized_max_eventual_grid_gap).1
  exact ⟨A,B,normalizedWeakGap_gt.trans_le hAB,hA,hB⟩

/-- The full genuine probability-normalized p=4 max-BL discrepancy,
scaled by n, does not converge as a real sequence. -/
theorem actualQuartic_normalized_max_no_limit :
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure false) atTop (𝓝 L) :=
  (actualQuartic_normalized_max_distinct_of_eventual_grid_gap
    actualQuartic_normalized_max_eventual_grid_gap).2

#print axioms actualQuartic_normalized_max_eventual_grid_gap
#print axioms actualQuartic_normalized_max_distinct_factorial_limits
#print axioms actualQuartic_normalized_max_no_limit
end SineResonance
