/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Basic
set_option warningAsError true
namespace NormalizedQuarticBox
open Finset

theorem foldl_range_eq_sum (n z : ℕ) (f : ℕ→ℕ) :
    (List.range n).foldl (fun a k=>a+f k) z=z+∑ k∈Finset.range n,f k := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]
    simp only [List.foldl_cons,List.foldl_nil]
    omega

theorem foldl_list_eq_sum {α : Type*} [Inhabited α] (l : List α) (z : ℕ) (f : α→ℕ) :
    l.foldl (fun a k=>a+f k) z=z+∑ i∈Finset.range l.length,f l[i]! := by
  induction l generalizing z with
  | nil=>simp
  | cons a l ih=>
    rw [List.foldl_cons,ih,List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem!_cons_zero,List.getElem!_cons_succ]
    omega

#print axioms foldl_range_eq_sum
#print axioms foldl_list_eq_sum
end NormalizedQuarticBox
