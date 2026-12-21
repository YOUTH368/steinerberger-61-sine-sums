/- SPDX-License-Identifier: MIT -/
import ReciprocalSquareTail
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option warningAsError true
open Filter
open scoped Topology
noncomputable section

namespace SineSquareTail

theorem weighted_error_bound {ι : Type*} (a : ι → ℝ) (e : ι × ι → ℝ) (C : ℝ)
    (ha : Summable a) (ha₀ : ∀ i, 0 ≤ a i) (he : ∀ z, |e z| ≤ C) :
    Summable (fun z : ι × ι => a z.1 * a z.2 * e z) ∧
    |∑' z : ι × ι, a z.1 * a z.2 * e z| ≤ (∑' i, a i)^2 * C := by
  have hp := ha.mul_of_nonneg ha ha₀ ha₀
  have hsa : Summable (fun z : ι × ι => ‖a z.1 * a z.2 * e z‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hp.mul_right C)
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha₀ _) (ha₀ _))]
    exact mul_le_mul_of_nonneg_left (he z) (mul_nonneg (ha₀ _) (ha₀ _))
  refine ⟨Summable.of_norm hsa, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' z : ι × ι, ‖a z.1 * a z.2 * e z‖ := norm_tsum_le_tsum_norm hsa
    _ ≤ ∑' z : ι × ι, a z.1 * a z.2 * C := by
      apply hsa.tsum_le_tsum _ (hp.mul_right C)
      intro z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (ha₀ _) (ha₀ _))]
      exact mul_le_mul_of_nonneg_left (he z) (mul_nonneg (ha₀ _) (ha₀ _))
    _ = _ := by rw [tsum_mul_right, ← ha.tsum_mul_tsum ha hp, pow_two]

def coeff (j : ℕ) : ℝ := 4 / (Real.pi * (4*((j : ℝ)+1)^2-1))

theorem coeff_hasSum : HasSum coeff (2/Real.pi) := by
  let f (j : ℕ) := 1 / (2*(j : ℝ)+1)
  have hf : Tendsto f atTop (𝓝 0) := by
    have he : Tendsto (fun j : ℕ => 2*(j : ℝ)+1) atTop atTop := by
      apply tendsto_atTop_add_const_right
      exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    simp only [f, one_div]
    exact tendsto_inv_atTop_zero.comp he
  have hsum : ∀ j, coeff j = (2/Real.pi)*(f j - f (j+1)) := by
    intro j
    unfold coeff f
    push_cast
    have hj : (0 : ℝ) ≤ j := by positivity
    have hp := Real.pi_pos
    have hq : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring
  have hpos (j : ℕ) : 0 ≤ coeff j := by
    unfold coeff
    have hj : (0 : ℝ) ≤ j := by positivity
    have hp : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
    positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hpos _).2
  have hL : Tendsto (fun j : ℕ => f 0 - f j) atTop (𝓝 (f 0 - 0)) :=
    tendsto_const_nhds.sub hf
  have h := hL.const_mul (2/Real.pi)
  have hf0 : f 0 = 1 := by norm_num [f]
  simpa only [hsum, ← Finset.mul_sum, Finset.sum_range_sub', hf0, sub_zero, mul_one] using h

theorem weighted_scaled_kernel_error {n : ℝ} (hn : 0 < n)
    (A B h : ℕ × ℕ → ℝ) (hA : ∀ z, 0 < A z) (hB : ∀ z, 0 < B z)
    (hh : ∀ z, 0 < h z) (hab : ∀ z, (h z)^2 ≤ A z * B z) :
    |∑' z : ℕ × ℕ, coeff z.1 * coeff z.2 *
      (n/(2*A z*B z)*tail (⌊n/h z⌋₊+1)-h z/(2*A z*B z))| ≤ 2/(Real.pi^2*n) := by
  have hpos (j : ℕ) : 0 ≤ coeff j := by
    unfold coeff
    have hj : (0 : ℝ) ≤ j := by positivity
    have hp : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
    positivity
  have hc := weighted_error_bound coeff _ (1/(2*n)) coeff_hasSum.summable hpos
    (fun z => scaled_kernel_error hn (hA z) (hB z) (hh z) (hab z))
  calc
    _ ≤ (2/Real.pi)^2*(1/(2*n)) := by simpa only [coeff_hasSum.tsum_eq] using hc.2
    _ = _ := by have hp := Real.pi_pos; field_simp

#print axioms weighted_scaled_kernel_error
end SineSquareTail
