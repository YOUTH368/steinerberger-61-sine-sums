/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
namespace SuperquadraticMixing

/-- A reciprocal-square weight has every sublinear power-log moment. -/
theorem summable_log_power_weight_of_inv_square (c : ℕ→ℝ) (A β : ℝ)
    (hA : 0≤A) (hc : ∀ j,0≤c j)
    (hbound : ∀ j,c j≤A*((j:ℝ)+1)^(-2:ℝ))
    (hβ1 : β<1) :
    Summable (fun j=>c j*((j:ℝ)+1)^β*(1+Real.log ((j:ℝ)+1))) := by
  let ε := (1-β)/2
  have hε : 0<ε := by unfold ε;linarith
  let C : ℝ := A*(1+1/ε)
  have hC : 0≤C := by unfold C;positivity
  have hs : Summable (fun a : ℕ=>((a:ℝ)+1)^(-2+β+ε)) := by
    have h := (Real.summable_nat_rpow (p:=(-2+β+ε))).2 (by unfold ε;linarith)
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).2 h)
  apply (hs.mul_left C).of_nonneg_of_le
  · intro a
    have hx : (1:ℝ)≤(a:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
    exact mul_nonneg (mul_nonneg (hc _) (by positivity))
      (by linarith [Real.log_nonneg hx])
  · intro a
    have hx : 0<(a:ℝ)+1 := by positivity
    have hx1 : (1:ℝ)≤(a:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
    have hlog := Real.log_le_rpow_div hx.le hε
    have hpow : 1≤((a:ℝ)+1)^ε := Real.one_le_rpow hx1 hε.le
    have hl : 1+Real.log ((a:ℝ)+1)≤(1+1/ε)*((a:ℝ)+1)^ε := by
      calc
        _ ≤ ((a:ℝ)+1)^ε + ((a:ℝ)+1)^ε/ε := add_le_add hpow hlog
        _ = _ := by ring
    calc
      _ ≤ (A*((a:ℝ)+1)^(-2:ℝ))*((a:ℝ)+1)^β*(1+Real.log ((a:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound a) (by positivity))
          (by linarith [Real.log_nonneg hx1])
      _ ≤ (A*((a:ℝ)+1)^(-2:ℝ))*((a:ℝ)+1)^β*((1+1/ε)*((a:ℝ)+1)^ε) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by
        unfold C
        rw [show (A*((a:ℝ)+1)^(-2:ℝ))*((a:ℝ)+1)^β*((1+1/ε)*((a:ℝ)+1)^ε)=
          (A*(1+1/ε))*((((a:ℝ)+1)^(-2:ℝ))*((a:ℝ)+1)^β*((a:ℝ)+1)^ε) by ring,
          ←Real.rpow_add hx,←Real.rpow_add hx]

#print axioms summable_log_power_weight_of_inv_square
end SuperquadraticMixing
