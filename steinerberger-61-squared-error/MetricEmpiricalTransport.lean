/- SPDX-License-Identifier: MIT -/
import MetricEmpiricalShadow
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace MetricEmpiricalWeak

/-- The Dirac empirical law is defined in any measurable space, and
its integral formula requires only measurable singleton sets. -/
theorem empirical_integral_general {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (F : ℕ→X) (f : X→ℝ) {N:ℕ} (hN:N≠0) :
    (∫ x,f x ∂(empiricalProbability F N : Measure X)) =
      (N:ℝ)⁻¹ * ∑ k∈Finset.range N, f (F k) := by
  rw [empiricalProbability_coe F hN,integral_smul_measure]
  rw [integral_finsetSum_measure (fun k _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, smul_eq_mul, integral_dirac]

/-- Pushforward commutes with the finite empirical probability law. -/
theorem empirical_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F : ℕ→X) (f : X→Y) (hf : Measurable f) (N : ℕ) :
    (empiricalProbability F N).map hf.aemeasurable =
      empiricalProbability (fun n=>f (F n)) N := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  by_cases hN : N=0
  · subst N
    simp [empiricalProbability, Measure.map_dirac' hf]
  · rw [empiricalProbability_coe _ hN,empiricalProbability_coe _ hN]
    ext S hS
    rw [Measure.map_apply hf hS]
    rw [Measure.smul_apply, Measure.smul_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Measure.dirac_apply' _ (hf hS),Measure.dirac_apply' _ hS]
    rfl

/-- Asymptotically distance-zero shadowing leaves the weak probability
limit of empirical observations unchanged. -/
theorem empirical_weak_same_of_shadow {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (F G : ℕ→X) (hshadow : Tendsto (fun n=>dist (F n) (G n)) atTop (𝓝 0))
    (μ:ProbabilityMeasure X)
    (hμ:Tendsto (empiricalProbability F) atTop (𝓝 μ)) :
    Tendsto (empiricalProbability G) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  obtain ⟨C,hC⟩ := hl
  have hdiff : Tendsto (fun n=>f (G n)-f (F n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hC' : Tendsto (fun n=>(C:ℝ)*dist (F n) (G n)) atTop (𝓝 0) := by simpa using hshadow.const_mul (C:ℝ)
    apply squeeze_zero (fun n=>abs_nonneg _) _ hC'
    intro n
    have h := hC.dist_le_mul (G n) (F n)
    simpa only [Real.dist_eq,dist_comm (G n) (F n)] using h
  have hmean := hdiff.cesaro
  have hmean' : Tendsto (fun N:ℕ=>(∫ x,f x ∂(empiricalProbability G N:Measure X)) -
      (∫ x,f x ∂(empiricalProbability F N:Measure X))) atTop (𝓝 0) := by
    apply hmean.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : n≠0 := by omega
    rw [empiricalProbability_integral G _ hn0,empiricalProbability_integral F _ hn0]
    change (n:ℝ)⁻¹* ∑ k∈Finset.range n,(f (G k)-f (F k))=_
    rw [Finset.sum_sub_distrib,mul_sub]
  have h := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hμ) f hb ⟨C,hC⟩
  simpa only [sub_add_cancel,zero_add] using hmean'.add h

#print axioms empirical_integral_general
#print axioms empirical_map
#print axioms empirical_weak_same_of_shadow
end MetricEmpiricalWeak
