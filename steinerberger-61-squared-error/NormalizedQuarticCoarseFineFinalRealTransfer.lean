/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticOriginActualMiddleCap
import NormalizedQuarticFirstOffCombined
import UniformUltraBTransferDirect
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer EmpiricalWeakCompact

/-- The only remaining obligation is the exact integer point comparisons
at the 16×17 coarse mesh nodes. All measure-theoretic and analytic steps
have separate proof certificates. -/
theorem actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check
    (hc : ∀ j<16, ∀ i<17, coarsePointRealOK j i) :
    ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper := by
  have hm := coarseFine_actual_middle_real hc
  have ha := actualFirst_one_from_middle_16 hm
  exact actualRawMoment_eventually_small_of_origin ha

theorem actualQuartic_normalized_sum_distinct_of_coarse_real_check
    (hc : ∀ j<16, ∀ i<17, coarsePointRealOK j i) :
    (∃ A B : ℝ,(1:ℝ)/3000000000<A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k+2)) atTop (𝓝 B)) ∧
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure true) atTop (𝓝 L) :=
  actualQuartic_normalized_sum_distinct_of_ultra_eventual_moment_direct
    (actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check hc)

theorem actualQuartic_normalized_sum_limsup_gap_of_coarse_real_check
    (hc : ∀ j<16, ∀ i<17, coarsePointRealOK j i) :
    (1:ℝ)/3000000000 < limsup (actualQuarticNormalizedScaledMeasure true) atTop-
        liminf (actualQuarticNormalizedScaledMeasure true) atTop :=
  actualQuartic_normalized_sum_limsup_gap_of_ultra_eventual_moment_direct
    (actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check hc)

theorem actualQuartic_normalized_sum_empirical_gap_of_coarse_real_check
    (hc : ∀ j<16, ∀ i<17, coarsePointRealOK j i) :
    ∃ μ:ProbabilityMeasure ℝ, ∃ A B : ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure true)) atTop (𝓝 μ) ∧
      A∈(μ:Measure ℝ).support ∧ B∈(μ:Measure ℝ).support ∧ (1:ℝ)/3000000000<A-B :=
  actualQuartic_normalized_sum_empirical_gap_of_ultra_eventual_moment_direct
    (actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check hc)

#print axioms actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check
#print axioms actualQuartic_normalized_sum_distinct_of_coarse_real_check
#print axioms actualQuartic_normalized_sum_limsup_gap_of_coarse_real_check
#print axioms actualQuartic_normalized_sum_empirical_gap_of_coarse_real_check
end SineResonance
