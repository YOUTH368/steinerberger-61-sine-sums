/- SPDX-License-Identifier: MIT -/
import QuarticEmpiricalSupportActual
import EmpiricalSupportShadow
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Full support equality for each actual probability-normalized quartic
empirical weak law: its support is exactly the genuine cluster set. -/
theorem actualQuartic_normalized_empirical_support_eq (sum : Bool) :
    ∃ μ:ProbabilityMeasure ℝ,
    Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure sum)) atTop (𝓝 μ) ∧
    (μ:Measure ℝ).support = actualQuarticNormalizedClusterSet sum := by
  obtain ⟨μ,hμ,hsubset⟩ := actualQuartic_normalized_cluster_subset_empirical_support sum
  refine ⟨μ,hμ,Subset.antisymm ?_ hsubset⟩
  apply empirical_support_subset_of_shadow _ (fun n=>quarticNormalizedProfiniteLimit sum (coherentGridOfNat n)) _
    (by rw [actualQuartic_normalized_cluster_set]; exact (isCompact_range (quarticNormalizedProfiniteLimit_continuous sum)).isClosed)
    (fun n=>by rw [actualQuartic_normalized_cluster_set]; exact ⟨coherentGridOfNat n,rfl⟩)
    (actualQuartic_normalized_profinite_shadowing sum) μ hμ

#print axioms actualQuartic_normalized_empirical_support_eq
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Full support equality for each actual raw quartic empirical weak law. -/
theorem actualQuartic_raw_empirical_support_eq (sum : Bool) :
    ∃ μ:ProbabilityMeasure ℝ,
    Tendsto (empiricalProbability (actualQuarticRawScaledMeasure sum)) atTop (𝓝 μ) ∧
    (μ:Measure ℝ).support = actualQuarticRawClusterSet sum := by
  obtain ⟨μ,hμ,hsubset⟩ := actualQuartic_raw_cluster_subset_empirical_support sum
  refine ⟨μ,hμ,Subset.antisymm ?_ hsubset⟩
  have hc : IsCompact (Set.range (quarticRawProfiniteLimit sum)) := by
    cases sum
    · exact isCompact_range quarticProfiniteLimit_continuous
    · exact isCompact_range quarticSumProfiniteLimit_continuous
  apply empirical_support_subset_of_shadow _ (fun n=>quarticRawProfiniteLimit sum (coherentGridOfNat n)) _
    (by rw [actualQuartic_raw_cluster_set]; exact hc.isClosed)
    (fun n=>by rw [actualQuartic_raw_cluster_set]; exact ⟨coherentGridOfNat n,rfl⟩)
    (actualQuartic_raw_profinite_shadowing sum) μ hμ

#print axioms actualQuartic_raw_empirical_support_eq
end SineResonance
