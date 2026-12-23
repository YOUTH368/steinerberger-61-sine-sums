/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Finset
namespace SineSharpLower

/-- The rational atom quadratic kernel after removing the factor 1/(2q).
Weights may have either sign. -/
def signedAtomKernel (w : ℕ→ℝ) (i j : ℕ) : ℝ :=
  w i*w j/((max i j:ℕ)+1:ℝ)

def signedAtomPrefix (w : ℕ→ℝ) (N : ℕ) : ℝ :=
  ∑ i∈range N,∑ j∈range N,signedAtomKernel w i j

def signedWeightPrefix (w : ℕ→ℝ) (N : ℕ) : ℝ :=
  ∑ i∈range N,w i

theorem signedAtomPrefix_succ (w : ℕ→ℝ) (N : ℕ) :
    signedAtomPrefix w (N+1) =
      signedAtomPrefix w N+
        ((signedWeightPrefix w (N+1))^2-(signedWeightPrefix w N)^2)/((N:ℝ)+1) := by
  have h₁ (i : ℕ) (hi : i∈range N) :
      signedAtomKernel w i N=w i*w N/((N:ℝ)+1) := by
    unfold signedAtomKernel
    rw [max_eq_right (Nat.le_of_lt (mem_range.mp hi))]
  have h₂ (j : ℕ) (hj : j∈range N) :
      signedAtomKernel w N j=w N*w j/((N:ℝ)+1) := by
    unfold signedAtomKernel
    rw [max_eq_left (Nat.le_of_lt (mem_range.mp hj))]
  have hs₁ : (∑ i∈range N,signedAtomKernel w i N)=
      signedWeightPrefix w N*w N/((N:ℝ)+1) := by
    calc
      _ = ∑ i∈range N,w i*w N/((N:ℝ)+1) := sum_congr rfl h₁
      _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, signedWeightPrefix]
  have hs₂ : (∑ j∈range N,signedAtomKernel w N j)=
      w N*signedWeightPrefix w N/((N:ℝ)+1) := by
    calc
      _ = ∑ j∈range N,w N*w j/((N:ℝ)+1) := sum_congr rfl h₂
      _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, signedWeightPrefix]
  unfold signedAtomPrefix
  rw [sum_range_succ]
  simp_rw [sum_range_succ (fun j=>signedAtomKernel w _ j) N]
  rw [sum_add_distrib,hs₁,hs₂]
  have hself : signedAtomKernel w N N=w N*w N/((N:ℝ)+1) := by
    simp [signedAtomKernel]
  rw [hself]
  have hs : signedWeightPrefix w (N+1)=signedWeightPrefix w N+w N := by
    unfold signedWeightPrefix
    rw [sum_range_succ]
  rw [hs]
  ring

/-- Discrete layer positivity for any finite sequence of real signed weights. -/
theorem signedAtomPrefix_lower (w : ℕ→ℝ) (N : ℕ) :
    (signedWeightPrefix w N)^2/((N:ℝ)+1)≤signedAtomPrefix w N := by
  induction N with
  | zero => simp [signedAtomPrefix,signedWeightPrefix]
  | succ N ih =>
    rw [signedAtomPrefix_succ]
    have hn : 0<(N:ℝ)+1 := by positivity
    have h := add_le_add_left ih
      (((signedWeightPrefix w (N+1))^2-(signedWeightPrefix w N)^2)/((N:ℝ)+1))
    have he : (signedWeightPrefix w N)^2/((N:ℝ)+1)+
      ((signedWeightPrefix w (N+1))^2-(signedWeightPrefix w N)^2)/((N:ℝ)+1)=
      (signedWeightPrefix w (N+1))^2/((N:ℝ)+1) := by ring
    rw [he] at h
    apply le_trans _ h
    apply div_le_div_of_nonneg_left (sq_nonneg _) hn
    push_cast; linarith

theorem signedAtomPrefix_nonneg (w : ℕ→ℝ) (N : ℕ) :
    0≤signedAtomPrefix w N :=
  (div_nonneg (sq_nonneg _) (by positivity)).trans (signedAtomPrefix_lower w N)

#print axioms signedAtomPrefix_succ
#print axioms signedAtomPrefix_lower
#print axioms signedAtomPrefix_nonneg
end SineSharpLower
