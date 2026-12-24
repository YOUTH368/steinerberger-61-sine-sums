/- SPDX-License-Identifier: MIT -/
import QuarticJointClusterSet
import MetricEmpiricalShadow
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- Every simultaneous joint cluster value is in the support of the genuine
joint empirical probability limit, and there are no other support values.
The compact image uses the *same* coherent grid for all four coordinates. -/
theorem actualQuartic_joint_empirical_support_eq :
    ∃ μ : ProbabilityMeasure QuarticJointSpace,
      Tendsto (MetricEmpiricalWeak.empiricalProbability quarticJointSequence) atTop (𝓝 μ) ∧
      (μ : Measure QuarticJointSpace).support=actualQuarticJointClusterSet := by
  obtain ⟨μ,hμ⟩ := actualQuartic_joint_empirical_weak_limit
  refine ⟨μ,hμ,?_⟩
  rw [actualQuartic_joint_cluster_range]
  refine Subset.antisymm ?_ ?_
  · exact MetricEmpiricalWeak.empirical_support_subset_of_shadow quarticJointSequence
      (fun n=>quarticJointLimit (coherentGridOfNat n)) _
      ((isCompact_range quarticJointLimit_continuous).isClosed) (fun n=>⟨_,rfl⟩)
      actualQuartic_joint_shadowing μ hμ
  · rintro _ ⟨a,rfl⟩
    apply MetricEmpiricalWeak.mem_support_of_empirical_recurrence quarticJointSequence μ hμ
    intro r hr
    obtain ⟨M,hM,hfreq⟩ := actualQuartic_joint_positive_frequency a r hr
    refine ⟨(2*(modulus M:ℝ))⁻¹,by positivity,?_⟩
    exact hfreq

#print axioms actualQuartic_joint_empirical_support_eq
end SineResonance
