/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticPhaseSeven
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Finset
open scoped BigOperators
namespace NormalizedQuarticGap

def phaseThreeWeighted (s:Finset ℕ) (w:ℕ→ℝ) (q a:ℕ) : ℝ :=
  2*∑ k∈s,w k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))

def weightedBase (s:Finset ℕ) (w:ℕ→ℝ) : ℝ :=
  2*∑ k∈s,w k

theorem phaseThreeWeighted_abs_bound (s:Finset ℕ) (w:ℕ→ℝ) (q a:ℕ) (P:ℝ)
    (hw:∀ k∈s,0≤w k)
    (hP:∀ k∈s,|phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|≤P) :
    |phaseThreeWeighted s w q a|≤P*weightedBase s w := by
  unfold phaseThreeWeighted weightedBase
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := Finset.abs_sum_le_sum_abs
    (fun k=>w k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))) s
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  have hh : (∑ k∈s,|w k*phaseSeven (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|)≤∑ k∈s,w k*P := by
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul,abs_of_nonneg (hw k hk)]
    exact mul_le_mul_of_nonneg_left (hP k hk) (hw k hk)
  rw [←Finset.sum_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem phaseThreeWeighted_q2 (s:Finset ℕ) (w:ℕ→ℝ) (a:ℕ)
    (h:∀ k∈s,w k=0∨Real.sin (((k+1)*a:ℕ)*Real.pi/2)≠0) :
    phaseThreeWeighted s w 2 a= -weightedBase s w := by
  unfold phaseThreeWeighted weightedBase
  rw [←mul_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rcases h k hk with hw|hθ
  · simp [hw]
  · norm_num only [Nat.cast_ofNat]
    rw [phaseSeven_q2 _ hθ,mul_neg_one]

theorem phaseThreeWeighted_q3 (s:Finset ℕ) (w:ℕ→ℝ) (a:ℕ)
    (h:∀ k∈s,w k=0∨Real.sin (((k+1)*a:ℕ)*Real.pi/3)≠0) :
    phaseThreeWeighted s w 3 a=weightedBase s w := by
  unfold phaseThreeWeighted weightedBase
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rcases h k hk with hw|hθ
  · simp [hw]
  · norm_num only [Nat.cast_ofNat]
    rw [phaseSeven_q3 _ hθ,mul_one]

#print axioms phaseThreeWeighted_abs_bound
#print axioms phaseThreeWeighted_q2
#print axioms phaseThreeWeighted_q3
end NormalizedQuarticGap
