/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBoxCompressedQ3
import Mathlib.Order.Monotone.Basic
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NormalizedQuarticBox

def q3Left (i : ℕ) : ℤ := q3points[i]!
def q3Right (i : ℕ) : ℤ := q3points[i+1]!

theorem q3Width_finite : ∀ i : Fin 78,q3Left i≤q3Right i := by decide

theorem q3Bounds_finite : ∀ i : Fin 78,-192≤q3Left i ∧ q3Right i≤192 := by decide

theorem q3Left_monotone_clamped : Monotone (fun i : ℕ=>q3Left (min i 78)) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i<78
  · rw [min_eq_left hi.le,min_eq_left (by omega : i+1≤78)]
    exact q3Width_finite ⟨i,hi⟩
  · rw [min_eq_right (by omega : 78≤i),min_eq_right (by omega : 78≤i+1)]

theorem q3Order_finite (i j : Fin 78) (h : i<j) : q3Right i≤q3Left j := by
  have hi : (i:ℕ)+1≤78 := by omega
  have hj : (j:ℕ)≤78 := by omega
  have hh : (i:ℕ)+1≤(j:ℕ) := by exact Nat.succ_le_of_lt h
  have H := q3Left_monotone_clamped hh
  change q3Left (min ((i:ℕ)+1) 78) ≤ q3Left (min (j:ℕ) 78) at H
  rw [min_eq_left hi,min_eq_left hj] at H
  exact H

#print axioms q3Width_finite
#print axioms q3Bounds_finite
#print axioms q3Order_finite
end NormalizedQuarticBox
