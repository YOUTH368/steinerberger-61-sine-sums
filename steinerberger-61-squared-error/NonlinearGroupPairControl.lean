/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Finset
namespace NonlinearGroupPairControl

/-- The weighted pair-mixing budget can be controlled by ordered pairs of
different groups even when the exponent is not an integer. The hypotheses
on Y are the weighted Jensen inequalities for the p-1 powers. -/
theorem pair_budget {ι : Type*} (I : Finset ι) (x Y : ι → ℝ) (p : ℝ)
    (hp : 2 < p) (hx : ∀ i ∈ I, 0 ≤ x i) (hY : ∀ i ∈ I, 0 ≤ Y i)
    (hlocal : ∀ i ∈ I, (x i)^(p-1) ≤ Y i)
    (htotal : (∑ i ∈ I, x i)^(p-1) ≤ ∑ i ∈ I,Y i) :
    let S := ∑ i ∈ I, x i
    S^(p-2) * (∑ i ∈ I, x i*(S-x i)) ≤
      2^p * (∑ i ∈ I,Y i*(S-x i)) := by
  classical
  dsimp only
  let S := ∑ i ∈ I, x i
  have hS : 0 ≤ S := sum_nonneg hx
  have hix (i : ι) (hi : i ∈ I) : x i ≤ S :=
    single_le_sum (fun j hj => hx j hj) hi
  have hgap (i : ι) (hi : i ∈ I) : 0 ≤ S-x i := sub_nonneg.mpr (hix i hi)
  have hpair : 0 ≤ ∑ i ∈ I,Y i*(S-x i) :=
    sum_nonneg fun i hi => mul_nonneg (hY i hi) (hgap i hi)
  have htwo : (2:ℝ) ≤ 2^p := by
    calc
      (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ 2^p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  change S^(p-2) * (∑ i ∈ I, x i*(S-x i)) ≤ 2^p*(∑ i ∈ I,Y i*(S-x i))
  by_cases hzero : S = 0
  · rw [hzero, Real.zero_rpow (by linarith : p-2≠0), zero_mul]
    exact mul_nonneg (by positivity) (by simpa only [hzero] using hpair)
  have hs : 0<S := lt_of_le_of_ne hS (Ne.symm hzero)
  have hshift : S^(p-2)*S = S^(p-1) := by
    calc
      S^(p-2)*S = S^(p-2)*S^(1:ℝ) := by rw [Real.rpow_one]
      _ = S^(p-2+1) := (Real.rpow_add hs _ _).symm
      _ = S^(p-1) := by congr 1; ring
  by_cases hsmall : ∀ i ∈ I, x i ≤ S/2
  · have hL : (∑ i ∈ I,x i*(S-x i)) ≤ S*S := by
      calc
        _ ≤ ∑ i ∈ I,x i*S := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by linarith [hx i hi]) (hx i hi)
        _ = S*S := by rw [← sum_mul]
    have hR : (S/2)*S^(p-1) ≤ ∑ i ∈ I,Y i*(S-x i) := by
      calc
        _ ≤ (S/2)*(∑ i ∈ I,Y i) := mul_le_mul_of_nonneg_left htotal (by positivity)
        _ = ∑ i ∈ I,Y i*(S/2) := by rw [mul_comm, sum_mul]
        _ ≤ _ := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by linarith [hsmall i hi]) (hY i hi)
    calc
      _ ≤ S^(p-2)*(S*S) := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hS _)
      _ = 2*((S/2)*S^(p-1)) := by rw [← hshift]; ring
      _ ≤ 2*(∑ i ∈ I,Y i*(S-x i)) := mul_le_mul_of_nonneg_left hR (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo hpair
  · push Not at hsmall
    obtain ⟨j,hj,hjbig⟩ := hsmall
    have hrest : (∑ i ∈ I.erase j,x i) = S-x j := by
      have h := sum_erase_add I x hj
      dsimp [S]
      linarith
    have hL : (∑ i ∈ I,x i*(S-x i)) ≤ 2*S*(S-x j) := by
      rw [← sum_erase_add I (fun i => x i*(S-x i)) hj]
      have hrestL : (∑ i ∈ I.erase j,x i*(S-x i)) ≤ (S-x j)*S := by
        calc
          _ ≤ ∑ i ∈ I.erase j,x i*S := sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (by linarith [hx i (mem_of_mem_erase hi)])
              (hx i (mem_of_mem_erase hi))
          _ = _ := by rw [← sum_mul, hrest]
      have hmain := mul_le_mul_of_nonneg_right (hix j hj) (hgap j hj)
      nlinarith only [hrestL,hmain]
    have hpow : S^(p-1) ≤ (2:ℝ)^(p-1)*Y j := by
      calc
        _ ≤ (2*x j)^(p-1) := Real.rpow_le_rpow hS (by linarith) (by linarith)
        _ = (2:ℝ)^(p-1)*(x j)^(p-1) :=
          Real.mul_rpow (by norm_num) (hx j hj)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal j hj) (by positivity)
    have hterm : Y j*(S-x j) ≤ ∑ i ∈ I,Y i*(S-x i) :=
      single_le_sum (fun i hi => mul_nonneg (hY i hi) (hgap i hi)) hj
    have htwoPow : 2*(2:ℝ)^(p-1)=2^p := by
      calc
        2*(2:ℝ)^(p-1) = (2:ℝ)^(1:ℝ)*2^(p-1) := by rw [Real.rpow_one]
        _ = (2:ℝ)^(1+(p-1)) := (Real.rpow_add (by norm_num : 0<(2:ℝ)) _ _).symm
        _ = (2:ℝ)^p := by congr 1; ring
    calc
      _ ≤ S^(p-2)*(2*S*(S-x j)) := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hS _)
      _ = 2*S^(p-1)*(S-x j) := by rw [← hshift]; ring
      _ ≤ 2*((2:ℝ)^(p-1)*Y j)*(S-x j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (hgap j hj)
      _ = 2^p*(Y j*(S-x j)) := by rw [← htwoPow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
#print axioms pair_budget
end NonlinearGroupPairControl
