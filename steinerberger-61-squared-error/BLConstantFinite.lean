/- SPDX-License-Identifier: MIT -/
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Finset
namespace BLConstantSeries

def term (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1)^2)

theorem term_nonneg (n : ℕ) : 0 ≤ term n := by unfold term; positivity

theorem partial_sum_term (N : ℕ) :
    (∑ n ∈ range N, term n) =
      2*(harmonic N:ℝ)-2*(harmonic (2*N):ℝ)+3/2-
        1/(2*(N:ℝ)+1)-1/(2*(2*(N:ℝ)+1)^2) := by
  induction N with
  | zero => norm_num [harmonic]
  | succ N ih =>
    rw [sum_range_succ, ih, harmonic_succ N]
    rw [show 2*Nat.succ N=2*N+1+1 by omega, harmonic_succ (2*N+1), harmonic_succ (2*N)]
    push_cast
    have hN : 0 ≤ (N:ℝ) := by positivity
    have h1 : (2*(N:ℝ)+1) ≠ 0 := by positivity
    have h2 : (2*(N:ℝ)+3) ≠ 0 := by positivity
    have h3 : ((N:ℝ)+1) ≠ 0 := by positivity
    have hfac : 4*((N:ℝ)+1)^2-1=(2*(N:ℝ)+1)*(2*(N:ℝ)+3) := by ring
    have hterm : term N = 1/((N:ℝ)+1)-1/(2*(N:ℝ)+1)-1/(2*(N:ℝ)+3)
      +(1/2)*(1/(2*(N:ℝ)+1)^2-1/(2*(N:ℝ)+3)^2) := by
      unfold term
      rw [hfac]
      field_simp [h1,h2,h3]
      ring
    rw [hterm]
    field_simp [h1,h2,h3]
    ring

#print axioms partial_sum_term
end BLConstantSeries
