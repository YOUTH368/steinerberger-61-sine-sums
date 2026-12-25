/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
set_option warningAsError true
namespace NormalizedQuarticGap

/-- For the actual 256-cell dyadic mesh, mode k has exact argument
m 2^j / 2^20 where m=(256+i)k.  This is its exact unit mantissa
and binary exponent, without a floating logarithm. -/
def fixedDyadicDen (m : ℕ) : ℕ := 2^m.log2
def fixedDyadicExp (m j : ℕ) : ℤ := (m.log2:ℤ)+(j:ℤ)-20

theorem fixedDyadic_mantissa (m : ℕ) (hm:0<m) :
    1≤(m:ℝ)/(fixedDyadicDen m:ℝ) ∧ (m:ℝ)/(fixedDyadicDen m:ℝ)≤2 := by
  have hd : 0<fixedDyadicDen m := by unfold fixedDyadicDen; positivity
  have hdR : (0:ℝ)<fixedDyadicDen m := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).2
    rw [one_mul]
    exact_mod_cast Nat.log2_self_le hm.ne'
  · apply (div_le_iff₀ hdR).2
    have hh : m≤2^(m.log2+1) := Nat.lt_log2_self.le
    rw [pow_succ,mul_comm] at hh
    unfold fixedDyadicDen
    exact_mod_cast hh

theorem fixedDyadic_identity (m j : ℕ) :
    (m:ℝ)*2^j/1048576=(2:ℝ)^(fixedDyadicExp m j)*((m:ℝ)/(fixedDyadicDen m:ℝ)) := by
  have ht : (2:ℝ)≠0 := by norm_num
  unfold fixedDyadicExp fixedDyadicDen
  rw [zpow_sub₀ ht,zpow_add₀ ht]
  push_cast
  rw [zpow_natCast,zpow_natCast]
  norm_num [show (2:ℝ)^((20:ℤ))=1048576 by norm_num]
  have hden : (2:ℝ)^m.log2 ≠0:=by positivity
  field_simp
#print axioms fixedDyadic_mantissa
#print axioms fixedDyadic_identity
end NormalizedQuarticGap
