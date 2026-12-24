/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option warningAsError true
namespace NormalizedQuarticBox

def minAbsInt (a b : ℤ) : ℕ :=
  if a≤0 ∧ 0≤b then 0 else min a.natAbs b.natAbs

def maxAbsInt (a b : ℤ) : ℕ := max a.natAbs b.natAbs

theorem minAbsInt_bound (a b : ℤ) (x : ℝ) (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) :
    (minAbsInt a b:ℝ)≤|x| := by
  unfold minAbsInt
  split
  · exact_mod_cast abs_nonneg x
  · rename_i h
    rw [Nat.cast_min,Nat.cast_natAbs,Int.cast_abs,Nat.cast_natAbs,Int.cast_abs]
    by_cases ha0 : 0≤a
    · have haR : (0:ℝ)≤a := by exact_mod_cast ha0
      exact (min_le_left _ _).trans (by rw [abs_of_nonneg haR,abs_of_nonneg (haR.trans ha)];exact ha)
    · have hab : a≤0 := by omega
      have hb0 : b≤0 := by omega
      have hbR : (b:ℝ)≤0 := by exact_mod_cast hb0
      exact (min_le_right _ _).trans (by rw [abs_of_nonpos hbR,abs_of_nonpos (hb.trans hbR)];linarith)

theorem maxAbsInt_bound (a b : ℤ) (x : ℝ) (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)) :
    |x|≤(maxAbsInt a b:ℝ) := by
  unfold maxAbsInt
  rw [Nat.cast_max,Nat.cast_natAbs,Int.cast_abs,Nat.cast_natAbs,Int.cast_abs]
  by_cases hx : 0≤x
  · have hbR : (0:ℝ)≤b := hx.trans hb
    exact (show |x|≤|(b:ℝ)| by rw [abs_of_nonneg hx,abs_of_nonneg hbR];exact hb).trans (le_max_right _ _)
  · have hx' : x≤0 := le_of_not_ge hx
    have haR : (a:ℝ)≤0 := ha.trans hx'
    exact (show |x|≤|(a:ℝ)| by rw [abs_of_nonpos hx',abs_of_nonpos haR];linarith).trans (le_max_left _ _)

theorem interval_abs_scaled (a b : ℤ) (H : ℕ) (hH : 0<H) (x : ℝ)
    (ha : (a:ℝ)/(H:ℝ)≤x) (hb : x≤(b:ℝ)/(H:ℝ)) :
    ((minAbsInt a b/H:ℕ):ℝ)≤|x| ∧ |x|≤(maxAbsInt a b:ℝ)/(H:ℝ) := by
  have hHR : 0<(H:ℝ) := by exact_mod_cast hH
  have ha' : (a:ℝ)≤(H:ℝ)*x := by linarith [(div_le_iff₀ hHR).1 ha]
  have hb' : (H:ℝ)*x≤(b:ℝ) := by linarith [(le_div_iff₀ hHR).1 hb]
  have hmn := minAbsInt_bound a b ((H:ℝ)*x) ha' hb'
  have hmx := maxAbsInt_bound a b ((H:ℝ)*x) ha' hb'
  rw [abs_mul,abs_of_pos hHR] at hmn hmx
  constructor
  · exact Nat.cast_div_le.trans ((div_le_iff₀ hHR).2 (by linarith))
  · exact (le_div_iff₀ hHR).2 (by linarith)

#print axioms minAbsInt_bound
#print axioms maxAbsInt_bound
#print axioms interval_abs_scaled
end NormalizedQuarticBox
