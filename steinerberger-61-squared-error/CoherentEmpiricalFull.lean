/- SPDX-License-Identifier: MIT -/
import CoherentUniformUniqueness
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SineResonance
open QuarticProfiniteTransfer MetricEmpiricalWeak

/-- Every actual diverging-index weak limit of coherent residue empirical
laws has the exact same finite cylinder masses. -/
theorem coherent_empirical_any_limit_uniform (ν:ProbabilityMeasure CoherentGrid)
    (φ:ℕ→ℕ) (hφ:Tendsto φ atTop atTop)
    (hlim:Tendsto (fun n=>empiricalProbability coherentGridOfNat (φ n)) atTop (𝓝 ν)) :
    ∀ M (j:Fin (modulus M)),
        (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹ := by
  classical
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
  have hv := tendsto_nhds_unique hν (hIntMean.comp hφ)
  have hmeas : MeasurableSet (coherentCylinder M j) := by
    change MeasurableSet ((fun a:CoherentGrid=>a.val M) ⁻¹' {j})
    exact ((continuous_apply M).comp continuous_subtype_val).measurable (MeasurableSet.singleton _)
  rw [←hv,←integral_indicator_one hmeas]
  congr 1
  funext x
  simp [coherentCylinder, Set.indicator_apply, f]

/-- The full coherent residue empirical sequence converges weakly to its
unique cylinder-uniform law, not just along a selected subsequence. -/
theorem coherent_empirical_full_weak_limit :
    ∃! ν:ProbabilityMeasure CoherentGrid,
      Tendsto (empiricalProbability coherentGridOfNat) atTop (𝓝 ν) ∧
      ∀ M (j:Fin (modulus M)),
        (ν:Measure CoherentGrid).real (coherentCylinder M j)=(modulus M:ℝ)⁻¹ := by
  obtain ⟨ν,φ,hφ,hlim,hu⟩ := coherent_empirical_subseq_uniform
  have ht : Tendsto (empiricalProbability coherentGridOfNat) atTop (𝓝 ν) := by
    apply tendsto_of_subseq_tendsto
    intro p hp
    obtain ⟨μ,q,hq,hlimq⟩ := CompactSpace.tendsto_subseq
      (fun k=>empiricalProbability coherentGridOfNat (p k))
    have hm := coherent_empirical_any_limit_uniform μ (p∘q)
      (hp.comp hq.tendsto_atTop) hlimq
    refine ⟨q,?_⟩
    rw [←coherent_uniform_probability_unique μ ν hm hu]
    exact hlimq
  refine ⟨ν,⟨ht,hu⟩,?_⟩
  intro μ hμ
  exact coherent_uniform_probability_unique μ ν hμ.2 hu

#print axioms coherent_empirical_any_limit_uniform
#print axioms coherent_empirical_full_weak_limit
end SineResonance
