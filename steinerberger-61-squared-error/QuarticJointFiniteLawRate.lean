/- SPDX-License-Identifier: MIT -/
import QuarticJointMarginals
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer MetricEmpiricalWeak

/-- Genuine joint law approximation by the *uniform shared-residue*
finite LP law: the error against a bounded Lipschitz test is bounded
by its Lipschitz constant times the sum of the four coordinate tails.
The finite law is not a product of the marginal finite laws. -/
theorem actualQuartic_joint_finite_law_test_rate
    (μ:ProbabilityMeasure QuarticJointSpace)
    (hμ:Tendsto (empiricalProbability quarticJointSequence) atTop (𝓝 μ))
    (test:QuarticJointSpace→ℝ) (K : NNReal)
    (hLip : LipschitzWith K test)
    (hb : ∃ C:ℝ, ∀ x y, dist (test x) (test y) ≤ C) :
    ∀ M ≥ max normalizedQuarticCutoff.M₀ 1,
      |(∫ x,test x ∂(μ:Measure QuarticJointSpace)) -
        meanSequence (fun j=>test (fun i=>quarticJointResidue i M j)) (modulus M)|≤
          (K:ℝ)*∑ i,quarticJointTail i M := by
  obtain ⟨A,hA,herr⟩ := actualQuartic_joint_cesaro_tests test K K.coe_nonneg (by
    intro x y
    calc
      |test x-test y| ≤ (K:ℝ)*dist x y := by
        simpa only [Real.dist_eq] using hLip.dist_le_mul x y
      _ ≤ (K:ℝ)*∑ i,|x i-y i| :=
        mul_le_mul_of_nonneg_left (jointSpace_dist_le_sum x y) K.coe_nonneg)
  have hInt := tendsto_iff_forall_lipschitz_integral_tendsto.mp hμ test hb ⟨K,hLip⟩
  have hA' : Tendsto (fun N=>∫ x,test x ∂(empiricalProbability quarticJointSequence N:Measure QuarticJointSpace))
      atTop (𝓝 A) := by
    apply hA.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (empiricalProbability_integral quarticJointSequence test (by omega)).symm
  rw [←tendsto_nhds_unique hA' hInt]
  exact herr

#print axioms actualQuartic_joint_finite_law_test_rate
end SineResonance
