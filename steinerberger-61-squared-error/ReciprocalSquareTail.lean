/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

set_option warningAsError true
open Filter
open scoped Topology
noncomputable section

namespace SineSquareTail

def tail (K : ℕ) : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + K)^2

private theorem summableTail (K : ℕ) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + K)^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  have hz := h.comp_injective (fun i j hij =>
    Nat.add_right_cancel (m := K) hij : Function.Injective (fun i => i + K))
  change Summable (fun j : ℕ => 1 / (↑(j + K) : ℝ)^2) at hz
  simpa only [Nat.cast_add] using hz

private theorem telescope_limit (K : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (1 / ((j : ℝ) + K) - 1 / ((j : ℝ) + K + 1))) atTop (𝓝 (1 / (K : ℝ))) := by
  let f (j : ℕ) := 1 / ((j : ℝ) + K)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => (j : ℝ) + K) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [f, one_div]
    exact tendsto_inv_atTop_zero.comp h
  have hlim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (f j - f (j+1)))
      atTop (𝓝 (f 0)) := by
    simpa only [Finset.sum_range_sub', sub_zero] using tendsto_const_nhds.sub ht
  simpa only [f, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] using hlim.congr (fun n => by simp only [f, Nat.cast_add, Nat.cast_one]; congr 1; funext; congr 1; ring)

theorem tail_bounds {K : ℕ} (hK : 0 < K) :
    1 / (K : ℝ) ≤ tail K ∧ tail K ≤ 1 / (K : ℝ) + 1 / (K : ℝ)^2 := by
  have h₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hs := summableTail K
  have hs₁ := summableTail (K+1)
  have hl : 1 / (K : ℝ) ≤ tail K := by
    apply le_of_tendsto_of_tendsto (telescope_limit K) hs.hasSum.tendsto_sum_nat
    exact Filter.Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => by
      let t := (j : ℝ) + K
      have ht : 0 < t := by dsimp [t]; positivity
      have ht₁ : 0 < t+1 := by positivity
      change 1/t - 1/(t+1) ≤ 1/t^2
      field_simp
      nlinarith
  have hu : tail (K+1) ≤ 1 / (K : ℝ) := by
    apply le_of_tendsto_of_tendsto hs₁.hasSum.tendsto_sum_nat (telescope_limit K)
    exact Filter.Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => by
      let t := (j : ℝ) + K
      have ht : 0 < t := by dsimp [t]; positivity
      have ht₁ : 0 < t+1 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
      change 1/(t+1)^2 ≤ 1/t - 1/(t+1)
      field_simp
      nlinarith
  have hsplit : tail K = 1 / (K : ℝ)^2 + tail (K+1) := by
    simpa only [tail, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm (1 : ℝ) (K : ℝ)] using hs.tsum_eq_zero_add
  refine ⟨hl, ?_⟩
  rw [hsplit]
  linarith

theorem real_cutoff_error {x : ℝ} (hx : 0 < x) :
    |tail (⌊x⌋₊+1) - 1/x| ≤ 1/x^2 := by
  let K := ⌊x⌋₊+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hxK : x ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one x
    exact le_of_lt (by simpa only [K, Nat.cast_add, Nat.cast_one] using h)
  have hKx : (K : ℝ) ≤ x+1 := by
    simpa only [K, Nat.cast_add, Nat.cast_one] using
      (add_le_add_left (Nat.floor_le hx.le) 1)
  obtain ⟨hlo,hhi⟩ := tail_bounds hK
  apply abs_le.mpr
  constructor
  · have hv : 1/x-1/(K:ℝ) ≤ 1/x^2 := by
      field_simp
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hKx)]
    linarith
  · have h₁ := one_div_le_one_div_of_le hx hxK
    have h₂ := one_div_le_one_div_of_le (sq_pos_of_pos hx)
      (pow_le_pow_left₀ hx.le hxK 2)
    linarith

#print axioms real_cutoff_error

/-- Arithmetic finite-cutoff correlation error. This statement does not identify
the correlation of the underlying Fourier functions. -/
theorem scaled_kernel_error {n A B h : ℝ} (hn : 0 < n)
    (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hab : h^2 ≤ A*B) :
    |n/(2*A*B) * tail (⌊n/h⌋₊ + 1) - h/(2*A*B)| ≤ 1/(2*n) := by
  have hx : 0 < n/h := div_pos hn hh
  have hd : 0 < 2*A*B := by positivity
  have heq : n/(2*A*B) * (1/(n/h)) = h/(2*A*B) := by
    field_simp
  rw [← heq, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hn.le hd.le)]
  calc
    _ ≤ n/(2*A*B)*(1/(n/h)^2) :=
      mul_le_mul_of_nonneg_left (real_cutoff_error hx) (div_nonneg hn.le hd.le)
    _ = h^2/(2*A*B*n) := by field_simp
    _ ≤ (A*B)/(2*A*B*n) := div_le_div_of_nonneg_right hab (by positivity)
    _ = _ := by field_simp

#print axioms scaled_kernel_error
end SineSquareTail
