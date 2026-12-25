/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
namespace SineLargePower

/-- Powers of a nonnegative contraction are decreasing in the exponent. -/
theorem contraction_pow_le {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    {n m : ℕ} (hn : n≤m) : r^m≤r^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1) (pow_nonneg hr n)).trans_eq (mul_one _)

/-- The exact rational full weight bounds already present in the quartic
analysis give these two useful genuinely stronger ratios. -/
theorem large_power_weight_ratios (w₁ w₂ w₃ : ℝ)
    (ha : (7/11:ℝ)≤w₁) (hb0 : 0≤w₂) (hb : w₂≤137/1000)
    (hc : (157/2700:ℝ)≤w₃) :
    w₂/w₁≤216/1000 ∧ w₂^2/(w₁*w₃)≤508/1000 := by
  have ha0 : 0<w₁ := by linarith
  have hc0 : 0<w₃ := by linarith
  have hprod : (7/11:ℝ)*(157/2700)≤w₁*w₃ :=
    mul_le_mul ha hc (by norm_num) ha0.le
  have hsq : w₂^2≤(137/1000:ℝ)^2 := pow_le_pow_left₀ hb0 hb 2
  constructor
  · apply (div_le_iff₀ ha0).2
    linarith
  · apply (div_le_iff₀ (mul_pos ha0 hc0)).2
    linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤508/1000)]

#print axioms contraction_pow_le
#print axioms large_power_weight_ratios
end SineLargePower
