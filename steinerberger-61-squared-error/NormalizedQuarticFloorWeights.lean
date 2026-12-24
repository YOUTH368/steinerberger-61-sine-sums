/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBoxCompressedQ3
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticBox

theorem pSum_eq_finset (n : ℕ) :
    pSum n=∑ k∈Finset.range n,pden/(k+1)^2 := by
  induction n with
  | zero => simp [pSum]
  | succ n ih =>
    rw [pSum,List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    change pSum n+pden/(n+1)^2=_
    rw [ih,Finset.sum_range_succ]

theorem q3Psum_eq_finset (n : ℕ) :
    q3Psum n=∑ k∈Finset.range n,pden*36/(36*(k+1)^2-1) := by
  induction n with
  | zero => simp [q3Psum]
  | succ n ih =>
    rw [q3Psum,List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    change q3Psum n+pden*36/(36*(n+1)^2-1)=_
    rw [ih,Finset.sum_range_succ]

theorem q3P_lookup (n : ℕ) (hn : n<131) : q3P[n]! = q3Psum n := by
  rw [q3P_correct]
  simp [hn]

theorem floorWeight2 (k : ℕ) :
    ((pden/(k+1)^2 : ℕ):ℝ)/(pden:ℝ)≤1/((k+1:ℕ):ℝ)^2 := by
  have hp : 0<(pden:ℝ) := by norm_num [pden]
  have hk : 0<((k+1:ℕ):ℝ) := by positivity
  calc
    _ ≤ ((pden:ℝ)/(((k+1:ℕ)^2:ℕ):ℝ))/(pden:ℝ) :=
      div_le_div_of_nonneg_right Nat.cast_div_le hp.le
    _ = _ := by rw [Nat.cast_pow]; field_simp

theorem floorWeight3 (k : ℕ) :
    ((pden*36/(36*(k+1)^2-1):ℕ):ℝ)/(pden:ℝ)≤36/(36*((k+1:ℕ):ℝ)^2-1) := by
  have hp : 0<(pden:ℝ) := by norm_num [pden]
  have hk : 0<((k+1:ℕ):ℝ) := by positivity
  have hden : 1≤36*(k+1)^2 := by
    have : 0<36*(k+1)^2 := by positivity
    omega
  have h := Nat.cast_div_le (m:=pden*36) (n:=36*(k+1)^2-1) (α:=ℝ)
  rw [Nat.cast_mul,Nat.cast_sub hden,Nat.cast_mul,Nat.cast_pow] at h
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  calc
    _ ≤ ((pden:ℝ)*36/(36*((k+1:ℕ):ℝ)^2-1))/(pden:ℝ) :=
      div_le_div_of_nonneg_right h hp.le
    _ = _ := by
      have hk' : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
      have hd : 0<36*((k+1:ℕ):ℝ)^2-1 := by nlinarith
      field_simp

/-- Scalar floor lower: after dividing by D, the integer density computation
never exceeds its exact rational counterpart. -/
theorem floorDensity_le (H cn cd P M : ℕ) (hcd : 0<cd) (hM : 0<M) :
    ((den*cn*H*P/(cd*2*M*pden):ℕ):ℝ)/(den:ℝ)≤
      ((cn:ℝ)/(cd:ℝ))*((P:ℝ)/(pden:ℝ))*((H:ℝ)/(2*(M:ℝ))) := by
  have hD : 0<(den:ℝ) := by norm_num [den]
  have hP : 0<(pden:ℝ) := by norm_num [pden]
  have hcdR : 0<(cd:ℝ) := by exact_mod_cast hcd
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have h := Nat.cast_div_le (m:=den*cn*H*P) (n:=cd*2*M*pden) (α:=ℝ)
  push_cast at h
  calc
    _ ≤ ((den:ℝ)*(cn:ℝ)*(H:ℝ)*(P:ℝ)/((cd:ℝ)*2*(M:ℝ)*(pden:ℝ)))/(den:ℝ) :=
      div_le_div_of_nonneg_right h hD.le
    _ = _ := by field_simp

#print axioms pSum_eq_finset
#print axioms q3P_lookup
#print axioms floorWeight2
#print axioms floorWeight3
#print axioms floorDensity_le
end NormalizedQuarticBox
