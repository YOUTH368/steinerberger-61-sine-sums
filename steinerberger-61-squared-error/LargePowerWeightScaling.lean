/- SPDX-License-Identifier: MIT -/
import LargePowerScalarBounds
import NormalizedQuarticDenominatorTail
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
namespace SineLargePower
open NormalizedQuarticGap

/-- Exact actual reciprocal Fourier weights are decreasing after multiplying
by the square of their denominator label. -/
theorem qWeight_scaled_le (k q i : ℕ) (hk:0<k) (hkq:k≤q) :
    qWeight q i≤((k:ℝ)/q)^2*qWeight k i := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hqR : (1:ℝ)≤q := by exact_mod_cast (hk.trans_le hkq)
  have hkqR : (k:ℝ)≤q := by exact_mod_cast hkq
  have hi : (1:ℝ)≤((i:ℝ) + 1) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hk2 : (1:ℝ)≤(k:ℝ)^2 := by nlinarith
  have hq2 : (1:ℝ)≤(q:ℝ)^2 := by nlinarith
  have hi2 : (1:ℝ)≤((i:ℝ) + 1)^2 := by nlinarith
  have hdk : 0<(k:ℝ)^2*((i:ℝ) + 1)^2-1/4 := by
    linarith [one_le_mul_of_one_le_of_one_le hk2 hi2]
  have hdq : 0<(q:ℝ)^2*((i:ℝ) + 1)^2-1/4 := by
    linarith [one_le_mul_of_one_le_of_one_le hq2 hi2]
  have hsq : (k:ℝ)^2≤(q:ℝ)^2 := pow_le_pow_left₀ (by positivity) hkqR 2
  have hcross : (q:ℝ)^2*((k:ℝ)^2*((i:ℝ) + 1)^2-1/4) ≤
      (k:ℝ)^2*((q:ℝ)^2*((i:ℝ) + 1)^2-1/4) := by nlinarith only [hsq]
  have hh : (q:ℝ)^2*qWeight q i≤(k:ℝ)^2*qWeight k i := by
    unfold qWeight
    push_cast
    rw [mul_one_div,mul_one_div]
    apply (div_le_div_iff₀ (mul_pos Real.pi_pos hdq) (mul_pos Real.pi_pos hdk)).2
    calc
      _ = ((q:ℝ)^2*((k:ℝ)^2*((i:ℝ) + 1)^2-1/4))*Real.pi := by ring
      _ ≤ ((k:ℝ)^2*((q:ℝ)^2*((i:ℝ) + 1)^2-1/4))*Real.pi :=
        mul_le_mul_of_nonneg_right hcross Real.pi_pos.le
      _ = _ := by ring
  have hqpos : (0:ℝ)<q := by linarith
  calc
    _≤((k:ℝ)^2*qWeight k i)/(q:ℝ)^2 := (le_div_iff₀ (by positivity)).2
      (by simpa only [mul_comm] using hh)
    _=_ := by field_simp

/-- The full weight mass also obeys the exact reciprocal-square scaling. -/
theorem qWeightMass_scaled_le (k q : ℕ) (hk:0<k) (hkq:k≤q) :
    qWeightMass q≤((k:ℝ)/q)^2*qWeightMass k := by
  unfold qWeightMass
  rw [←tsum_mul_left]
  exact (qWeight_summable q (hk.trans_le hkq)).tsum_le_tsum
    (fun i=>qWeight_scaled_le k q i hk hkq) ((qWeight_summable k hk).mul_left _)

/-- All the weight constraints used by the scalar margin hold for the actual
full Fourier denominator masses. -/
theorem actual_large_power_weight_conditions :
    qWeightMass 3≤qWeightMass 2 ∧
    qWeightMass 7≤(9/49:ℝ)*qWeightMass 3 ∧
    qWeightMass 7≤(4/49:ℝ)*qWeightMass 2 ∧
    qWeightMass 2/qWeightMass 1≤216/1000 ∧
    qWeightMass 2^2/(qWeightMass 1*qWeightMass 3)≤508/1000 := by
  have h₂ := qWeightMass_scaled_le 2 3 (by decide) (by decide)
  norm_num at h₂
  have h₃ := qWeightMass_scaled_le 3 7 (by decide) (by decide)
  norm_num at h₃
  have h₄ := qWeightMass_scaled_le 2 7 (by decide) (by decide)
  norm_num at h₄
  have hW := large_power_weight_ratios _ _ _ W1_bounds.1.le (qWeightMass_pos 2 (by decide)).le
    W2_bounds.2.le W3_bounds.1.le
  exact ⟨h₂.trans (by linarith [qWeightMass_pos 2 (by decide)]),h₃,h₄,hW⟩

#print axioms qWeight_scaled_le
#print axioms qWeightMass_scaled_le
#print axioms actual_large_power_weight_conditions
end SineLargePower
