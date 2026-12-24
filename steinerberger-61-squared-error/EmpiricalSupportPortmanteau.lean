/- SPDX-License-Identifier: MIT -/
import EmpiricalWeakCompact
import Mathlib.MeasureTheory.Measure.Support
set_option warningAsError true
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace EmpiricalWeakCompact

/-- Quantitative local recurrence and absence of mass away from a closed
target set identify the support of any weak limit. This is explicitly a
measure-theoretic criterion, not yet a concrete empirical count bridge. -/
theorem support_eq_of_local_mass_bounds (K : Set ℝ)
    (ν : ℕ→ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (h : Tendsto ν atTop (𝓝 μ))
    (hout : ∀ x∉K, ∃ r:ℝ,0<r ∧
      liminf (fun n => (ν n:Measure ℝ) (Metric.ball x r)) atTop=0)
    (hin : ∀ x∈K, ∀ r:ℝ,0<r →
      0 < limsup (fun n => (ν n:Measure ℝ) (Metric.closedBall x r)) atTop) :
    (μ : Measure ℝ).support=K := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨r,hr,hzero⟩ := hout x hn
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
      (Metric.isOpen_ball : IsOpen (Metric.ball x r))
    rw [hzero] at hle
    exact (not_lt_of_ge hle) ((Measure.mem_support_iff_forall x).mp hx _
      (Metric.ball_mem_nhds x hr))
  · intro hx
    apply (Measure.mem_support_iff_forall x).mpr
    intro U hU
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Metric.closedBall x (r/2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hs
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
      (Metric.isClosed_closedBall : IsClosed (Metric.closedBall x (r/2)))
    exact (lt_of_lt_of_le (hin x hx (r/2) (by positivity)) hle).trans_le
      (measure_mono hsub)

#print axioms support_eq_of_local_mass_bounds
end EmpiricalWeakCompact
