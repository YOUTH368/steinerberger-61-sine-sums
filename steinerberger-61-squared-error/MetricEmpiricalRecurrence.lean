/- SPDX-License-Identifier: MIT -/
import MetricEmpiricalWeak
import Mathlib.MeasureTheory.Measure.Support
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace MetricEmpiricalWeak
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem empiricalProbability_measure_real (F : ℕ→X) (S : Set X)
    (hS : MeasurableSet S) {N:ℕ} (hN:N≠0) :
    (empiricalProbability F N : Measure X).real S =
      (N:ℝ)⁻¹*∑ k∈Finset.range N, (if F k∈S then (1:ℝ) else 0) := by
  classical
  rw [← integral_indicator_one hS, empiricalProbability_integral F _ hN]
  simp only [Set.indicator_apply, Pi.one_apply]

/-- Positive eventual empirical visit frequency in every ball about a point
forces that point to lie in the support of any weak empirical limit. -/
theorem mem_support_of_empirical_recurrence (F : ℕ→X)
    (μ : ProbabilityMeasure X) (ht : Tendsto (empiricalProbability F) atTop (𝓝 μ))
    (x : X)
    (h : ∀ r>0, ∃ δ:ℝ, 0<δ ∧ ∀ᶠ N : ℕ in atTop,
      δ≤(N:ℝ)⁻¹*∑ k∈Finset.range N, (if dist (F k) x<r then (1:ℝ) else 0)) :
    x∈(μ : Measure X).support := by
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ,hδ,hδN⟩ := h (r/2) (by positivity)
  let C := Metric.closedBall x (r/2)
  have hCd : Metric.ball x (r/2) ⊆ C := Metric.ball_subset_closedBall
  have hCU : C ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hs
  have hfreq : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal δ≤ (empiricalProbability F N : Measure X) C := by
    filter_upwards [hδN,eventually_ge_atTop (1:ℕ)] with N hN hN1
    have he := empiricalProbability_measure_real F (Metric.ball x (r/2))
      Metric.isOpen_ball.measurableSet (by omega : N≠0)
    simp only [Metric.mem_ball] at he
    have hval : δ≤ (empiricalProbability F N : Measure X).real (Metric.ball x (r/2)) := by
      rw [he]
      exact hN
    have he' := ENNReal.ofReal_le_ofReal hval
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he'
    exact he'.trans (measure_mono hCd)
  have hls : ENNReal.ofReal δ ≤ limsup (fun N=>(empiricalProbability F N : Measure X) C) atTop :=
    le_limsup_of_le (by isBoundedDefault) (by
      intro b hb
      obtain ⟨N,hN,hNb⟩ := (hfreq.and hb).exists
      exact hN.trans hNb)
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (Metric.isClosed_closedBall : IsClosed C)
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) (hls.trans hle)).trans_le (measure_mono hCU)

#print axioms empiricalProbability_measure_real
#print axioms mem_support_of_empirical_recurrence
end MetricEmpiricalWeak
