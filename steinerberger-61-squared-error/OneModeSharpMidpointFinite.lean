/- SPDX-License-Identifier: MIT -/
import OneModeSharpMidpointCell
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SuperquadraticMidpointCell

theorem shifted_improved_reciprocal_cosine_cell_error (A k : ℝ) (hk : 1≤k) :
    |(∫ x in k-1/2..k+1/2, Real.cos (A*x)/x) -
      (Real.cos (A*k)/k)*cellAverage A| ≤ |A|/(4*k^2)+1/(2*k^3) := by
  have h := intervalIntegral.integral_comp_add_left (a := (-(1/2:ℝ))) (b := (1/2:ℝ))
    (fun x => Real.cos (A*x)/x) k
  rw [← sub_eq_add_neg] at h
  rw [← h]
  exact improved_reciprocal_cosine_cell_error A k hk

private theorem weighted_cosine_intervalIntegrable (A a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => Real.cos (A*x)/x) volume a b := by
  have hc : Continuous (fun x : ℝ => Real.cos (A*x)) := by fun_prop
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    (hc.continuousOn.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne'))

/-- Symmetric midpoint cell cancellation telescoped; when A=O(1/n)
this is a uniform O(1/n²) finite-tail estimate. -/
theorem improved_finite_cosine_midpoint_error (A n : ℝ) (hn : 1≤n) (j : ℕ) :
    |(∫ x in n+1/2..n+(j:ℝ)+1/2, Real.cos (A*x)/x) -
      (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A|
      ≤ (|A|/4+1/(2*n))*(1/n-1/(n+(j:ℝ))) := by
  have hn0 : 0<n := by linarith
  induction j with
  | zero => simp
  | succ j ih =>
    let r : ℝ := n+(j:ℝ)
    have hr : 0<r := by dsimp [r]; positivity
    have hk : (1:ℝ)≤r+1 := by linarith
    have hv : n+1/2≤r+1/2 := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have htail : r+1/2≤r+1+1/2 := by linarith
    have hcell := shifted_improved_reciprocal_cosine_cell_error A (r+1) hk
    have heq : r+1-1/2=r+1/2 := by ring
    rw [heq] at hcell
    have hquarter : |A|/(4*(r+1)^2)+1/(2*(r+1)^3)≤
        (|A|/4+1/(2*n))*(1/r-1/(r+1)) := by
      have hr1 : 0<r+1 := by positivity
      have htel : 1/r-1/(r+1)=1/(r*(r+1)) := by field_simp [hr.ne',hr1.ne'];ring
      have hp : 1/(r+1)^2≤1/r-1/(r+1) := by
        rw [htel]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hp0 : 0≤1/(r+1)^2 := by positivity
      have hinv : 1/(r+1)≤1/n := one_div_le_one_div_of_le hn0 (by dsimp [r];linarith [Nat.cast_nonneg (α:=ℝ) j])
      have hc : 1/(r+1)^3≤(1/n)*(1/r-1/(r+1)) := by
        calc
          _ = (1/(r+1))*(1/(r+1)^2) := by field_simp [hr1.ne']
          _ ≤ _ := mul_le_mul hinv hp hp0 (by positivity)
      calc
        _ = (|A|/4)*(1/(r+1)^2)+(1/2)*(1/(r+1)^3) := by field_simp [hr1.ne']
        _ ≤ (|A|/4)*(1/r-1/(r+1))+(1/2)*((1/n)*(1/r-1/(r+1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
            (mul_le_mul_of_nonneg_left hc (by norm_num))
        _ = _ := by ring
    have hs := (intervalIntegral.integral_add_adjacent_intervals
      (weighted_cosine_intervalIntegrable A (n+1/2) (r+1/2) (by positivity) hv)
      (weighted_cosine_intervalIntegrable A (r+1/2) (r+1+1/2) (by positivity) htail)).symm
    rw [Nat.cast_succ, Finset.sum_range_succ, ← add_assoc n (j:ℝ) 1]
    change |(∫ x in n+1/2..r+1+1/2, Real.cos (A*x)/x) -
      ((∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))+
        Real.cos (A*(r+1))/(r+1))*cellAverage A| ≤ (|A|/4+1/(2*n))*(1/n-1/(r+1))
    rw [hs, add_mul]
    let P := ∫ x in n+1/2..r+1/2, Real.cos (A*x)/x
    let Q := ∫ x in r+1/2..r+1+1/2, Real.cos (A*x)/x
    let S := (∑ i ∈ Finset.range j, Real.cos (A*(n+(i:ℝ)+1))/(n+(i:ℝ)+1))*cellAverage A
    let U := (Real.cos (A*(r+1))/(r+1))*cellAverage A
    change |P+Q-(S+U)|≤_
    change |P-S|≤ (|A|/4+1/(2*n))*(1/n-1/r) at ih
    change |Q-U|≤_ at hcell
    rw [show P+Q-(S+U)=(P-S)+(Q-U) by ring]
    calc
      _ ≤ |P-S|+|Q-U| := abs_add_le _ _
      _ ≤ (|A|/4+1/(2*n))*(1/n-1/r)+(|A|/4+1/(2*n))*(1/r-1/(r+1)) := add_le_add ih (hcell.trans hquarter)
      _ = _ := by ring


#print axioms improved_finite_cosine_midpoint_error
end SingleModeSuperquadratic
