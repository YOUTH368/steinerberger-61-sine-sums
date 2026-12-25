/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseRealRow0
import NormalizedQuarticCoarseRealRow1
import NormalizedQuarticCoarseRealRow2
import NormalizedQuarticCoarseRealRow3
import NormalizedQuarticCoarseRealRow4
import NormalizedQuarticCoarseRealRow5
import NormalizedQuarticCoarseRealRow6
import NormalizedQuarticCoarseRealRow7
import NormalizedQuarticCoarseRealRow8
import NormalizedQuarticCoarseRealRow9
import NormalizedQuarticCoarseRealRow10
import NormalizedQuarticCoarseRealRow11
import NormalizedQuarticCoarseRealRow12
import NormalizedQuarticCoarseRealRow13
import NormalizedQuarticCoarseRealRow14
import NormalizedQuarticCoarseRealRow15
import NormalizedQuarticCoarseFineFinalRealTransfer
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators Interval
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer EmpiricalWeakCompact

theorem actualQuartic_all_coarse_points : ∀ j<16, ∀ i<17, coarsePointRealOK j i := by
  intro j hj i hi
  let I : Fin 17 := ⟨i,hi⟩
  interval_cases j
  · exact coarsePointRealRow0 I
  · exact coarsePointRealRow1 I
  · exact coarsePointRealRow2 I
  · exact coarsePointRealRow3 I
  · exact coarsePointRealRow4 I
  · exact coarsePointRealRow5 I
  · exact coarsePointRealRow6 I
  · exact coarsePointRealRow7 I
  · exact coarsePointRealRow8 I
  · exact coarsePointRealRow9 I
  · exact coarsePointRealRow10 I
  · exact coarsePointRealRow11 I
  · exact coarsePointRealRow12 I
  · exact coarsePointRealRow13 I
  · exact coarsePointRealRow14 I
  · exact coarsePointRealRow15 I

/-- Exact finite enclosure plus analytic integration, with no numeric premise. -/
theorem actualQuartic_origin_middle_cap :
    (∫ x in (1/4096:ℝ)..16,x*|originProfile x|^4) < 219/100 :=
  coarseFine_actual_middle_real actualQuartic_all_coarse_points

theorem actualQuartic_origin_first_cap :
    actualFirst 1 < (59/50000:ℝ) :=
  actualFirst_one_from_middle_16 actualQuartic_origin_middle_cap

theorem actualQuarticRawFirstMoment_eventually_small :
    ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper :=
  actualQuarticRawFirstMoment_eventually_small_of_coarse_real_check actualQuartic_all_coarse_points

/-- Unconditional genuine normalized sum-budget quartic oscillation. -/
theorem actualQuartic_normalized_sum_distinct :
    (∃ A B : ℝ,(1:ℝ)/3000000000<A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k+2)) atTop (𝓝 B)) ∧
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure true) atTop (𝓝 L) :=
  actualQuartic_normalized_sum_distinct_of_coarse_real_check actualQuartic_all_coarse_points

theorem actualQuartic_normalized_sum_limsup_gap :
    (1:ℝ)/3000000000 < limsup (actualQuarticNormalizedScaledMeasure true) atTop-
        liminf (actualQuarticNormalizedScaledMeasure true) atTop :=
  actualQuartic_normalized_sum_limsup_gap_of_coarse_real_check actualQuartic_all_coarse_points

theorem actualQuartic_normalized_sum_empirical_gap :
    ∃ μ:ProbabilityMeasure ℝ, ∃ A B : ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure true)) atTop (𝓝 μ) ∧
      A∈(μ:Measure ℝ).support ∧ B∈(μ:Measure ℝ).support ∧ (1:ℝ)/3000000000<A-B :=
  actualQuartic_normalized_sum_empirical_gap_of_coarse_real_check actualQuartic_all_coarse_points

#print axioms actualQuartic_all_coarse_points
#print axioms actualQuartic_origin_middle_cap
#print axioms actualQuartic_origin_first_cap
#print axioms actualQuarticRawFirstMoment_eventually_small
#print axioms actualQuartic_normalized_sum_distinct
#print axioms actualQuartic_normalized_sum_limsup_gap
#print axioms actualQuartic_normalized_sum_empirical_gap
end SineResonance
