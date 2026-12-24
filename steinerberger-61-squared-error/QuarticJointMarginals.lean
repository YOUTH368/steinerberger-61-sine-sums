/- SPDX-License-Identifier: MIT -/
import CoherentTranslationInvariant
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer MetricEmpiricalWeak

/-- The coordinate marginals of the genuine four-dimensional joint weak
law are exactly the actual scalar empirical weak limits. -/
theorem actualQuartic_joint_coordinate_marginal (μ:ProbabilityMeasure QuarticJointSpace)
    (hμ:Tendsto (empiricalProbability quarticJointSequence) atTop (𝓝 μ))
    (i:Bool × Bool) :
    Tendsto (EmpiricalWeakCompact.empiricalProbability (quarticJointActual i)) atTop
      (𝓝 (μ.map (continuous_apply i).measurable.aemeasurable)) := by
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hμ (continuous_apply i)
  apply hp.congr
  intro n
  exact empirical_map quarticJointSequence (fun x=>x i) (continuous_apply i).measurable n

/-- A single canonical translation-invariant uniform probability has a
joint pushforward giving the weak empirical limit of all four coefficients,
with support exactly their simultaneous cluster set. This also records full
weak convergence of the underlying residue empirical probabilities. -/
theorem actualQuartic_joint_canonical_uniform_law :
    ∃ ν:ProbabilityMeasure CoherentGrid,
      Tendsto (empiricalProbability coherentGridOfNat) atTop (𝓝 ν) ∧
      (∀ M (j:Fin (modulus M)),
        (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹) ∧
      (∀ a,ν.map (coherentTranslate_continuous a).measurable.aemeasurable=ν) ∧
      Tendsto (empiricalProbability quarticJointSequence) atTop
        (𝓝 (ν.map quarticJointLimit_continuous.measurable.aemeasurable)) ∧
      ((ν.map quarticJointLimit_continuous.measurable.aemeasurable):Measure QuarticJointSpace).support
        =actualQuarticJointClusterSet := by
  obtain ⟨ν,⟨hν,hU⟩,_⟩ := coherent_empirical_full_weak_limit
  obtain ⟨ν',hU',hν'⟩ := actualQuartic_joint_empirical_uniform_pushforward
  have hEq := coherent_uniform_probability_unique ν' ν hU' hU
  rw [hEq] at hν'
  obtain ⟨μ,hμ,hs⟩ := actualQuartic_joint_empirical_support_eq
  have he := tendsto_nhds_unique hμ hν'
  exact ⟨ν,hν,hU,coherent_uniform_translation_invariant ν hU,hν',he ▸ hs⟩

#print axioms actualQuartic_joint_coordinate_marginal
#print axioms actualQuartic_joint_canonical_uniform_law
end SineResonance
