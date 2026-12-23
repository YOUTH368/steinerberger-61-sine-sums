/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
namespace SineSharpPair

/-- A nonnegative coefficient bounded by a reciprocal square has a finite
logarithmic moment. This is the summability that removes the mode cutoff
from the sharp p=2 argument. -/
theorem summable_log_weight_of_inv_square (c : ℕ→ℝ) (C : ℝ)
    (hC : 0≤C) (hc : ∀ j,0≤c j)
    (hbound : ∀ j, c j≤C/(((j:ℝ)+1)^2)) :
    Summable (fun j=>c j*Real.log ((j:ℝ)+1)) := by
  have hs : Summable (fun j : ℕ => ((j:ℝ)+1)^(-3/2:ℝ)) := by
    have h := (Real.summable_nat_rpow (p:=(-3/2:ℝ))).2 (by norm_num)
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).2 h)
  have ht := hs.mul_left (2*C)
  apply ht.of_nonneg_of_le
  · intro j
    exact mul_nonneg (hc j) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  · intro j
    have hx : 0<(j:ℝ)+1 := by positivity
    have hlog := Real.log_le_rpow_div (ε:=(1/2:ℝ)) hx.le (by norm_num)
    have hl : 0≤Real.log ((j:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    calc
      _ ≤ C/(((j:ℝ)+1)^2)*Real.log ((j:ℝ)+1) := mul_le_mul_of_nonneg_right (hbound j) hl
      _ ≤ C/(((j:ℝ)+1)^2)*(((j:ℝ)+1)^(1/2:ℝ)/(1/2)) :=
        mul_le_mul_of_nonneg_left hlog (div_nonneg hC (by positivity))
      _ = 2*C*((j:ℝ)+1)^(-3/2:ℝ) := by
        rw [← Real.rpow_natCast,div_eq_mul_inv,← Real.rpow_neg hx.le]
        norm_num only [Nat.cast_ofNat]
        rw [show C*((((j:ℝ)+1)^(-(2:ℝ))))*(((j:ℝ)+1)^(1/2:ℝ)/(1/2)) =
           2*C*(((j:ℝ)+1)^(-(2:ℝ))*((j:ℝ)+1)^(1/2:ℝ)) by ring]
        rw [← Real.rpow_add hx]
        norm_num

#print axioms summable_log_weight_of_inv_square
end SineSharpPair
