/- SPDX-License-Identifier: MIT -/
import LargePowerWeightRatioBounds
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 300000
namespace SineLargePower
/-- The improved transport error fits below the positive q=2,3 comparison
already at s=p-1=25, and hence at all larger integral exponents. -/
theorem large_power_error_budget (s : ℕ) (hs : 25≤s) :
    24*(9/49:ℝ)^s + (13*600*(216/1000:ℝ))*(508/1000:ℝ)^s + 1/30000 < 1/8748 := by
  have ht : 24*(9/49:ℝ)^s≤1/1000000 := by
    calc
      _≤24*(9/49:ℝ)^12 := mul_le_mul_of_nonneg_left
        (contraction_pow_le (by norm_num) (by norm_num) (show 12≤s by omega)) (by norm_num)
      _≤24*(1/5:ℝ)^12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) 12) (by norm_num)
      _≤_ := by norm_num
  have hr : (508/1000:ℝ)^s≤(34/1000:ℝ)^5 := by
    calc
      _≤(508/1000:ℝ)^25 := contraction_pow_le (by norm_num) (by norm_num) hs
      _=((508/1000:ℝ)^5)^5 := by rw [show 25=5*5 by decide,pow_mul]
      _≤_ := pow_le_pow_left₀ (by positivity) (by norm_num) 5
  have hnum : 1/1000000+(13*600*(216/1000:ℝ))*(34/1000:ℝ)^5+1/30000<1/8748 := by norm_num
  have hsum := add_le_add ht (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤13*600*(216/1000)))
  exact (add_le_add hsum (le_refl (1/30000:ℝ))).trans_lt hnum

theorem large_power_tiny_tail (s : ℕ) (hs : 25≤s) : 48*(4/49:ℝ)^s≤1 := by
  have hh := contraction_pow_le (show (0:ℝ)≤4/49 by norm_num)
    (show (4/49:ℝ)≤1 by norm_num) (show 2≤s by omega)
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤48)).trans (by norm_num)


#print axioms large_power_error_budget
end SineLargePower
