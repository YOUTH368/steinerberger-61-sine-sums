/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticBoxInteger
import NormalizedQuarticListSumBridge
set_option warningAsError true
namespace NormalizedQuarticBox
open Finset

def q2Left (i : ℕ) : ℤ := (i:ℤ)-16
def q2Right (i : ℕ) : ℤ := q2Left i+1
def q2ThirdLow (s : ℕ) : ℤ := (1:ℤ)-(s:ℤ)+32-2
def q2ThirdHigh (s : ℕ) : ℤ := (1:ℤ)-(s:ℤ)+32

def q2Lo : Array ℕ :=
  ((List.range 32).map fun i=>lower 2 56 100 (q2Left i) (q2Right i)).toArray
def q2W : Array ℕ :=
  ((List.range 63).map fun s=>lower 2 56 100 (q2ThirdLow s) (q2ThirdHigh s)).toArray

theorem q2Lo_get (i : ℕ) (hi : i<32) :
    q2Lo[i]! = lower 2 56 100 (q2Left i) (q2Right i) := by
  unfold q2Lo
  simp [hi]

theorem q2W_get (i : ℕ) (hi : i<63) :
    q2W[i]! = lower 2 56 100 (q2ThirdLow i) (q2ThirdHigh i) := by
  unfold q2W
  simp [hi]

def q2GridSum : ℕ :=
  ∑ i∈Finset.range 32,∑ j∈Finset.range 32,
    lower 2 56 100 (q2Left i) (q2Right i)*lower 2 56 100 (q2Left j) (q2Right j)*
      lower 2 56 100 (1-q2Right i-q2Right j) (1-q2Left i-q2Left j)

/-- The exact earlier kernel computation is transported structurally to
Finset box indices. No second evaluation of the whole grid is required. -/
theorem q2GridSum_eq_box : q2GridSum=boxSum 2 8 2 1 56 100 := by
  symm
  have he : boxSum 2 8 2 1 56 100 =
      (List.range 32).foldl (fun a i=>a+(List.range 32).foldl
        (fun b j=>b+q2Lo[i]!*q2Lo[j]!*q2W[i+j]!) 0) 0 := rfl
  rw [he,foldl_range_eq_sum,zero_add]
  simp_rw [foldl_range_eq_sum,zero_add]
  unfold q2GridSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  rw [q2Lo_get i hi',q2Lo_get j hj',q2W_get (i+j) (by omega)]
  have hl : q2ThirdLow (i+j)=1-q2Right i-q2Right j := by unfold q2ThirdLow q2Right q2Left; omega
  have hu : q2ThirdHigh (i+j)=1-q2Left i-q2Left j := by unfold q2ThirdHigh q2Left;omega
  rw [hl,hu]

theorem q2GridSum_exact : q2GridSum=445437402552715 :=
  q2GridSum_eq_box.trans box21_exact

#print axioms q2Lo_get
#print axioms q2W_get
#print axioms q2GridSum_exact
end NormalizedQuarticBox
