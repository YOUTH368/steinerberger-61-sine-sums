/- SPDX-License-Identifier: MIT -/
import QuarticJointSupport
import MetricEmpiricalTransport
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer
open MetricEmpiricalWeak

/-- A finite coordinate cylinder in the compact inverse residue grid. -/
def coherentCylinder (M : ℕ) (j : Fin (modulus M)) : Set CoherentGrid :=
  {a | a.val M=j}

/-- A weak probability limit of integer residue empirical distributions
gives exactly the uniform mass on every finite residue cylinder. -/
theorem coherent_empirical_subseq_uniform :
    ∃ ν : ProbabilityMeasure CoherentGrid, ∃ φ:ℕ→ℕ, StrictMono φ ∧
      Tendsto (fun n=>empiricalProbability coherentGridOfNat (φ n)) atTop (𝓝 ν) ∧
      ∀ M (j:Fin (modulus M)),
        (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹ := by
  classical
  obtain ⟨ν,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (empiricalProbability coherentGridOfNat)
  refine ⟨ν,φ,hφ,hlim,?_⟩
  intro M j
  let f : BoundedContinuousFunction CoherentGrid ℝ :=
    { toFun := fun a => if a.val M=j then 1 else 0
      continuous_toFun :=
        (continuous_of_discreteTopology : Continuous (fun x:Fin (modulus M)=>if x=j then (1:ℝ) else 0)).comp
          ((continuous_apply M).comp continuous_subtype_val)
      map_bounded' := ⟨1,by
        intro x y
        split <;> split <;> norm_num [Real.dist_eq]⟩ }
  let c : ℕ→ℝ := fun k=>if k=j.val then 1 else 0
  have hmean := periodic_mean_tendsto (modulus M) (modulus_pos M) c
  have hval : meanSequence c (modulus M)=(modulus M:ℝ)⁻¹ := by
    unfold meanSequence c
    have he : ∑ i∈range (modulus M), (if i=j.val then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_ite_eq']
      simp [mem_range.mpr j.isLt]
    rw [he,mul_one]
  rw [hval] at hmean
  have hf (n:ℕ) : f (coherentGridOfNat n) = c (n%modulus M) := by
    change (if (residueGrid n) M=j then (1:ℝ) else 0) = _
    simp only [c,Fin.ext_iff,residueGrid]
  have hIntMean : Tendsto (fun N=>∫ a,f a ∂(empiricalProbability coherentGridOfNat N:Measure CoherentGrid))
      atTop (𝓝 ((modulus M:ℝ)⁻¹)) := by
    apply hmean.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    rw [empirical_integral_general _ _ (by omega:N≠0)]
    change (N:ℝ)⁻¹*∑ k∈range N,c (k%modulus M) = (N:ℝ)⁻¹*∑ k∈range N,f (coherentGridOfNat k)
    simp_rw [hf]
  have hν := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have hv := tendsto_nhds_unique hν (hIntMean.comp hφ.tendsto_atTop)
  have hmeas : MeasurableSet (coherentCylinder M j) := by
    change MeasurableSet ((fun a:CoherentGrid=>a.val M) ⁻¹' {j})
    exact ((continuous_apply M).comp continuous_subtype_val).measurable (MeasurableSet.singleton _)
  rw [←hv,←integral_indicator_one hmeas]
  congr 1
  funext x
  simp [coherentCylinder, Set.indicator_apply, f]

/-- The genuine joint empirical probability limit is the pushforward of
a uniform coherent-residue probability through the continuous joint
profinite limit map. Uniformity on every finite residue is explicit.
This statement does not assume independence of the four coordinates. -/
theorem actualQuartic_joint_empirical_uniform_pushforward :
    ∃ ν : ProbabilityMeasure CoherentGrid,
      (∀ M (j:Fin (modulus M)),
        (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹) ∧
      Tendsto (empiricalProbability quarticJointSequence) atTop
        (𝓝 (ν.map quarticJointLimit_continuous.measurable.aemeasurable)) := by
  obtain ⟨ν,φ,hφ,hlim,hu⟩ := coherent_empirical_subseq_uniform
  refine ⟨ν,hu,?_⟩
  obtain ⟨μ,hμ⟩ := actualQuartic_joint_empirical_weak_limit
  have hG := empirical_weak_same_of_shadow quarticJointSequence
    (fun n=>quarticJointLimit (coherentGridOfNat n)) actualQuartic_joint_shadowing μ hμ
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hlim quarticJointLimit_continuous
  have hp' : Tendsto (fun N=>empiricalProbability
        (fun n=>quarticJointLimit (coherentGridOfNat n)) (φ N)) atTop
      (𝓝 (ν.map quarticJointLimit_continuous.measurable.aemeasurable)) := by
    apply hp.congr
    intro n
    exact empirical_map coherentGridOfNat quarticJointLimit quarticJointLimit_continuous.measurable (φ n)
  have he := tendsto_nhds_unique (hG.comp hφ.tendsto_atTop) hp'
  rw [←he]
  exact hμ

#print axioms coherent_empirical_subseq_uniform
#print axioms actualQuartic_joint_empirical_uniform_pushforward
end SineResonance
