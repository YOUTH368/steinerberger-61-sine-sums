/- SPDX-License-Identifier: MIT -/
import ActualQuarticEmpiricalWeak
import EmpiricalLocalRecurrence
import QuarticActualRecurrenceDensity
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Every actual normalized cluster value lies in the support of the limiting
empirical probability, for either BL budget. -/
theorem actualQuartic_normalized_cluster_subset_empirical_support (sum : Bool) :
    ∃ μ:ProbabilityMeasure ℝ,
    Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure sum)) atTop (𝓝 μ) ∧
    actualQuarticNormalizedClusterSet sum ⊆ (μ:Measure ℝ).support := by
  obtain ⟨μ,hμ⟩ := actualQuartic_normalized_empirical_weak_limit sum
  refine ⟨μ,hμ,fun x hx=>mem_support_of_empirical_recurrence _ μ hμ x ?_⟩
  intro r hr
  obtain ⟨M,hM,hfreq⟩ := actualQuartic_normalized_cluster_positive_frequency sum x r hx hr
  refine ⟨(2*(modulus M:ℝ))⁻¹,by positivity,?_⟩
  exact hfreq

#print axioms actualQuartic_normalized_cluster_subset_empirical_support
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Every actual raw cluster value lies in the support of the limiting
empirical probability, for either BL budget. -/
theorem actualQuartic_raw_cluster_subset_empirical_support (sum : Bool) :
    ∃ μ:ProbabilityMeasure ℝ,
    Tendsto (empiricalProbability (actualQuarticRawScaledMeasure sum)) atTop (𝓝 μ) ∧
    actualQuarticRawClusterSet sum ⊆ (μ:Measure ℝ).support := by
  obtain ⟨μ,hμ⟩ := actualQuartic_raw_empirical_weak_limit sum
  refine ⟨μ,hμ,fun x hx=>mem_support_of_empirical_recurrence _ μ hμ x ?_⟩
  intro r hr
  obtain ⟨M,hM,hfreq⟩ := actualQuartic_raw_cluster_positive_frequency sum x r hx hr
  refine ⟨(2*(modulus M:ℝ))⁻¹,by positivity,?_⟩
  exact hfreq

#print axioms actualQuartic_raw_cluster_subset_empirical_support
end SineResonance
