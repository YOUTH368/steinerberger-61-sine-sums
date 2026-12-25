/- SPDX-License-Identifier: MIT -/
import UniformFiniteUltraBoth
import NormalizedQuarticActualSumGap
import NormalizedQuarticSumFinalTransfer
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Direct transfer with the finite cubic certificates. This avoids loading
the separate collection of all conditional scalar-threshold wrappers. -/
theorem actualQuartic_ultra_eventual_grid_gap_of_raw_moment_direct
    (hI : ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    ∀ᶠ N in atTop, sumUltraGap ≤
      quarticNormalizedResidueLP true N 0-quarticNormalizedResidueLP true N 2 := by
  apply actualQuartic_normalized_sum_ultra_eventual_grid_gap
  filter_upwards [eventually_truncatedB_ultra_both,hI] with N hB h
  exact ⟨hB.1,hB.2,h⟩

theorem actualQuartic_normalized_sum_distinct_of_ultra_eventual_moment_direct
    (hI : ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    (∃ A B : ℝ,(1:ℝ)/3000000000<A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k+2)) atTop (𝓝 B)) ∧
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure true) atTop (𝓝 L) := by
  have hδ : 0<sumUltraGap := (by norm_num : (0:ℝ)<1/3000000000).trans sumUltraGap_gt
  obtain ⟨⟨A,B,hAB,hA,hB⟩,hn⟩ := actualQuartic_normalized_sum_distinct_of_eventual_grid_gap
    sumUltraGap hδ (actualQuartic_ultra_eventual_grid_gap_of_raw_moment_direct hI)
  exact ⟨⟨A,B,sumUltraGap_gt.trans_le hAB,hA,hB⟩,hn⟩

theorem actualQuartic_normalized_sum_limsup_gap_of_ultra_eventual_moment_direct
    (hI : ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    (1:ℝ)/3000000000 < limsup (actualQuarticNormalizedScaledMeasure true) atTop-
        liminf (actualQuarticNormalizedScaledMeasure true) atTop := by
  have hδ : 0<sumUltraGap := (by norm_num : (0:ℝ)<1/3000000000).trans sumUltraGap_gt
  exact sumUltraGap_gt.trans_le (actualQuartic_normalized_sum_limsup_liminf_gap_of_eventual
    sumUltraGap hδ (actualQuartic_ultra_eventual_grid_gap_of_raw_moment_direct hI))

theorem actualQuartic_normalized_sum_empirical_gap_of_ultra_eventual_moment_direct
    (hI : ∀ᶠ N in atTop, canonicalQuarticRawFirstMoment N ≤ sumUltraRawIUpper) :
    ∃ μ:ProbabilityMeasure ℝ, ∃ A B : ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure true)) atTop (𝓝 μ) ∧
      A∈(μ:Measure ℝ).support ∧ B∈(μ:Measure ℝ).support ∧ (1:ℝ)/3000000000<A-B := by
  have hδ : 0<sumUltraGap := (by norm_num : (0:ℝ)<1/3000000000).trans sumUltraGap_gt
  obtain ⟨μ,A,B,hμ,hA,hB,hAB⟩ := actualQuartic_normalized_sum_empirical_support_gap_of_eventual
    sumUltraGap hδ (actualQuartic_ultra_eventual_grid_gap_of_raw_moment_direct hI)
  exact ⟨μ,A,B,hμ,hA,hB,sumUltraGap_gt.trans_le hAB⟩

#print axioms actualQuartic_ultra_eventual_grid_gap_of_raw_moment_direct
#print axioms actualQuartic_normalized_sum_distinct_of_ultra_eventual_moment_direct
#print axioms actualQuartic_normalized_sum_limsup_gap_of_ultra_eventual_moment_direct
#print axioms actualQuartic_normalized_sum_empirical_gap_of_ultra_eventual_moment_direct
end SineResonance
