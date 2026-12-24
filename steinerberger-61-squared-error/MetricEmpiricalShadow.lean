/- SPDX-License-Identifier: MIT -/
import MetricEmpiricalRecurrence
import PeriodicallyApproximatedCesaro
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace MetricEmpiricalWeak
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
open QuarticProfiniteTransfer

/-- If all metric observations shadow a sequence inside a closed set, then
any weak empirical probability limit has support within that set. -/
theorem empirical_support_subset_of_shadow (F G : ℕ→X) (K : Set X)
    (hK : IsClosed K) (hG : ∀ n, G n∈K)
    (hshadow : Tendsto (fun n=>dist (F n) (G n)) atTop (𝓝 0))
    (μ : ProbabilityMeasure X) (hμ : Tendsto (empiricalProbability F) atTop (𝓝 μ)) :
    (μ : Measure X).support⊆K := by
  classical
  intro x hx
  by_contra hn
  have hxc : x∈Kᶜ := hn
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxc
  let U := Metric.ball x (r/2)
  have havoid : ∀ᶠ n in atTop,F n∉U := by
    filter_upwards [(Metric.tendsto_nhds.mp hshadow) (r/2) (by positivity)] with n hclose
    intro hin
    have hi : dist (F n) x<r/2 := hin
    have hclose' : dist (G n) (F n)<r/2 := by
      rw [dist_comm (G n)]
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hclose
    have hg : G n∈Metric.ball x r := by
      apply lt_of_le_of_lt (dist_triangle (G n) (F n) x)
      linarith
    exact (hsub hg) (hG n)
  let A : ℕ→ℝ := fun n => if F n∈U then 1 else 0
  have hz : ∀ᶠ n in atTop,A n=0 := havoid.mono (fun n hn=>if_neg hn)
  have hAt : Tendsto A atTop (𝓝 0) := tendsto_const_nhds.congr' (hz.mono fun n hn=>hn.symm)
  have hmean : Tendsto (meanSequence A) atTop (𝓝 0) := hAt.cesaro
  have hcomp : Tendsto (fun N=>ENNReal.ofReal (meanSequence A N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmean)
  have hmass : Tendsto (fun N=>(empiricalProbability F N:Measure X) U) atTop (𝓝 0) := by
    apply hcomp.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have he := empiricalProbability_measure_real F U Metric.isOpen_ball.measurableSet (by omega : n≠0)
    change ENNReal.ofReal ((n:ℝ)⁻¹*∑ k∈Finset.range n, (if F k∈U then (1:ℝ) else 0)) = _
    rw [← he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (Metric.isOpen_ball : IsOpen U)
  rw [hmass.liminf_eq] at hle
  exact (not_lt_of_ge hle) ((Measure.mem_support_iff_forall x).mp hx _
    (Metric.ball_mem_nhds x (by positivity)))

#print axioms empirical_support_subset_of_shadow
end MetricEmpiricalWeak
