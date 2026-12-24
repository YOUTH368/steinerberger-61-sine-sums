/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFinalGapTransfer
import QuarticEmpiricalSupportEquality
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Any eventual finite canonical normalized sum-budget LP separation
of size δ transfers to actual limits at shifts zero and two, as well
as the genuine scalar empirical probability support. -/
theorem actualQuartic_normalized_sum_distinct_of_eventual_grid_gap
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ᶠ N in atTop, δ ≤
      quarticNormalizedResidueLP true N 0 - quarticNormalizedResidueLP true N 2) :
    (∃ A B : ℝ,δ≤A-B ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k+2)) atTop (𝓝 B)) ∧
    ¬∃ L : ℝ,Tendsto (actualQuarticNormalizedScaledMeasure true) atTop (𝓝 L) := by
  obtain ⟨A,B,hAB,hA,hB⟩ := quarticNormalized_factorial_fixed_shift_gap true 0 2 δ hgap
  have hA' : Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k)) atTop (𝓝 A) := by
    simpa [actualQuarticNormalizedScaledMeasure] using hA
  have hB' : Tendsto (fun k=>actualQuarticNormalizedScaledMeasure true (2*Nat.factorial k+2)) atTop (𝓝 B) := by
    simpa [actualQuarticNormalizedScaledMeasure] using hB
  refine ⟨⟨A,B,hAB,hA',hB'⟩,?_⟩
  rintro ⟨L,hL⟩
  have hAL := tendsto_nhds_unique hA' (by simpa only [Function.comp_def,add_zero] using hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto 0))
  have hBL := tendsto_nhds_unique hB' (hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto 2))
  linarith

theorem actualQuartic_normalized_sum_cluster_gap_of_eventual
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ᶠ N in atTop, δ ≤
      quarticNormalizedResidueLP true N 0 - quarticNormalizedResidueLP true N 2) :
    ∃ A B : ℝ,A∈actualQuarticNormalizedClusterSet true ∧
      B∈actualQuarticNormalizedClusterSet true ∧ δ≤A-B := by
  obtain ⟨A,B,hAB,hA,hB⟩ := (actualQuartic_normalized_sum_distinct_of_eventual_grid_gap δ hδ hgap).1
  refine ⟨A,B,?_,?_,hAB⟩
  · exact ⟨fun k=>2*Nat.factorial k,by simpa only [add_zero] using factorial_fixed_shift_tendsto 0,hA⟩
  · exact ⟨fun k=>2*Nat.factorial k+2,factorial_fixed_shift_tendsto 2,hB⟩

theorem actualQuartic_normalized_sum_limsup_liminf_gap_of_eventual
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ᶠ N in atTop, δ ≤
      quarticNormalizedResidueLP true N 0 - quarticNormalizedResidueLP true N 2) :
    δ ≤ limsup (actualQuarticNormalizedScaledMeasure true) atTop-
        liminf (actualQuarticNormalizedScaledMeasure true) atTop := by
  obtain ⟨A,B,hA,hB,hAB⟩ := actualQuartic_normalized_sum_cluster_gap_of_eventual δ hδ hgap
  have hAh := (actualQuartic_normalized_cluster_between true A hA).2
  have hBl := (actualQuartic_normalized_cluster_between true B hB).1
  linarith

theorem actualQuartic_normalized_sum_empirical_support_gap_of_eventual
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ᶠ N in atTop, δ ≤
      quarticNormalizedResidueLP true N 0 - quarticNormalizedResidueLP true N 2) :
    ∃ μ:ProbabilityMeasure ℝ, ∃ A B : ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure true)) atTop (𝓝 μ) ∧
      A∈(μ:Measure ℝ).support ∧ B∈(μ:Measure ℝ).support ∧ δ≤A-B := by
  obtain ⟨μ,hμ,hs⟩ := actualQuartic_normalized_empirical_support_eq true
  obtain ⟨A,B,hA,hB,hAB⟩ := actualQuartic_normalized_sum_cluster_gap_of_eventual δ hδ hgap
  refine ⟨μ,A,B,hμ,?_,?_,hAB⟩ <;> rw [hs]
  · exact hA
  · exact hB

#print axioms actualQuartic_normalized_sum_distinct_of_eventual_grid_gap
#print axioms actualQuartic_normalized_sum_cluster_gap_of_eventual
#print axioms actualQuartic_normalized_sum_limsup_liminf_gap_of_eventual
#print axioms actualQuartic_normalized_sum_empirical_support_gap_of_eventual
end SineResonance
