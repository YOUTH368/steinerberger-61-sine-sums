/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualClosedGap
import QuarticEmpiricalSupportEquality
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer EmpiricalWeakCompact

/-- The actual normalized maximum-budget compact cluster set has
quantitatively separated points. -/
theorem actualQuartic_normalized_max_cluster_gap :
    ∃ A B : ℝ,A∈actualQuarticNormalizedClusterSet false ∧
      B∈actualQuarticNormalizedClusterSet false ∧ (1:ℝ)/4000000<A-B := by
  obtain ⟨A,B,hAB,hA,hB⟩ := actualQuartic_normalized_max_distinct_factorial_limits
  refine ⟨A,B,?_,?_,hAB⟩
  · exact ⟨fun k=>2*Nat.factorial k,by simpa only [add_zero] using factorial_fixed_shift_tendsto 0,hA⟩
  · exact ⟨fun k=>2*Nat.factorial k+2,factorial_fixed_shift_tendsto 2,hB⟩

theorem actualQuartic_normalized_max_limsup_liminf_gap :
    (1:ℝ)/4000000 <
      limsup (actualQuarticNormalizedScaledMeasure false) atTop-
        liminf (actualQuarticNormalizedScaledMeasure false) atTop := by
  obtain ⟨A,B,hA,hB,hAB⟩ := actualQuartic_normalized_max_cluster_gap
  have hAh := (actualQuartic_normalized_cluster_between false A hA).2
  have hBl := (actualQuartic_normalized_cluster_between false B hB).1
  linarith

/-- The weak empirical normalized maximum-budget probability has
nondegenerate support, with explicit distance between two support values. -/
theorem actualQuartic_normalized_max_empirical_support_gap :
    ∃ μ:ProbabilityMeasure ℝ, ∃ A B : ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure false)) atTop (𝓝 μ) ∧
      A∈(μ:Measure ℝ).support ∧ B∈(μ:Measure ℝ).support ∧ (1:ℝ)/4000000<A-B := by
  obtain ⟨μ,hμ,hs⟩ := actualQuartic_normalized_empirical_support_eq false
  obtain ⟨A,B,hA,hB,hAB⟩ := actualQuartic_normalized_max_cluster_gap
  refine ⟨μ,A,B,hμ,?_,?_,hAB⟩ <;> rw [hs]
  · exact hA
  · exact hB

#print axioms actualQuartic_normalized_max_cluster_gap
#print axioms actualQuartic_normalized_max_limsup_liminf_gap
#print axioms actualQuartic_normalized_max_empirical_support_gap
end SineResonance
