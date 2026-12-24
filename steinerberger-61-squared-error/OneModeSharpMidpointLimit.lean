/- SPDX-License-Identifier: MIT -/
import OneModeSharpMidpointFinite
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SuperquadraticMidpointCell

private theorem weighted_cosine_intervalIntegrable (A a b : ℝ) (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun x : ℝ => Real.cos (A*x)/x) volume a b := by
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    (hc.continuousOn.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne'))

open Filter in
/-- Pass the signed midpoint comparison to existing series/integral limits. -/
theorem improved_cosine_midpoint_limit_error (A n T I : ℝ) (hn : 1≤n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T|≤ (|A|/4+1/(2*n))/n+(A^2/24)* |T| := by
  have hn0 : 0<n := by linarith
  have hv := (hI.sub (hT.mul_const (cellAverage A))).abs
  have hlim : |I-T*cellAverage A| ≤ (|A|/4+1/(2*n))/n := by
    apply le_of_tendsto hv
    apply Eventually.of_forall
    intro j
    refine (improved_finite_cosine_midpoint_error A n hn j).trans ?_
    have hp : 0≤1/(n+(j:ℝ)) := by positivity
    have hC : 0≤ |A|/4+1/(2*n) := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith : 1/n-1/(n+(j:ℝ))≤1/n) hC).trans_eq (by ring)
  have hmul := mul_le_mul_of_nonneg_right (cellAverage_sub_one_abs_bound A) (abs_nonneg T)
  calc
    _ = |(I-T*cellAverage A)+(cellAverage A-1)*T| := by congr 1; ring
    _ ≤ |I-T*cellAverage A|+|(cellAverage A-1)*T| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_sub_comm (cellAverage A) 1]
      exact add_le_add hlim hmul

open Filter in
/-- Complete deterministic midpoint error after two signed limits are supplied.
The integral is started at n, and the discrete tail starts at n+1. -/
theorem improved_cosine_tail_minus_initial_error (A n T I : ℝ) (hn : 1≤n)
    (hT : Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j,
      Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1)) atTop (nhds T))
    (hI : Tendsto (fun j : ℕ => ∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds I)) :
    |I-T-(∫ x in n..n+1/2,Real.cos (A*x)/x)|≤ (|A|/4+1/(2*n))/n+(A^2/24)* |T| := by
  let U : ℝ := ∫ x in n..n+1/2, Real.cos (A*x)/x
  have h' := hI.sub_const U
  have hshift : Tendsto (fun j : ℕ => ∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x)
      atTop (nhds (I-U)) := by
    apply h'.congr'
    apply Eventually.of_forall
    intro j
    change (∫ x in n..n+(j:ℝ)+1/2, Real.cos (A*x)/x)-U = _
    have h01 : n≤n+1/2 := by linarith
    have h12 : n+1/2≤n+(j:ℝ)+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A n (n+1/2) (by linarith) h01)
      (weighted_cosine_intervalIntegrable A (n+1/2) (n+(j:ℝ)+1/2) (by positivity) h12)]
    change U + (∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) - U = _
    ring
  have hctrl := improved_cosine_midpoint_limit_error A n T (I-U) hn hT hshift
  change |I-T-U|≤_
  rw [show I-T-U=I-U-T by ring]
  exact hctrl

#print axioms improved_cosine_midpoint_limit_error
#print axioms improved_cosine_tail_minus_initial_error
end SingleModeSuperquadratic
