/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
set_option warningAsError true
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace NormalizedQuarticBox

def den : Nat := 100000
def pden : Nat := 10000000

def pSum (n : Nat) : Nat :=
  (List.range n).foldl (fun s k => s + pden / (k+1)^2) 0

def lower (H cn cd : Nat) (a b : Int) : Nat :=
  let mn := if a ≤ 0 ∧ 0 ≤ b then 0 else min a.natAbs b.natAbs
  let mx := max a.natAbs b.natAbs
  if mx = 0 then 0 else den*cn*H*pSum (mn/H)/(cd*2*mx*pden)

/-- Integer-only box sum. No floating arithmetic, no external certificate
evaluator. Indices are shifted to start at zero. -/
def boxSum (H R q m cn cd : Nat) : Nat :=
  let n := H*R
  let u := List.range (2*n)
  let lo := (u.map fun i => lower H cn cd ((i:Int)-(n:Int)) ((i:Int)-(n:Int)+1)).toArray
  let w := ((List.range (4*n-1)).map fun s =>
    lower H cn cd ((m*H/q:Int)-(s:Int)+(2*n:Int)-2) ((m*H/q:Int)-(s:Int)+(2*n:Int))).toArray
  u.foldl (fun a i => a + u.foldl (fun b j => b + lo[i]! * lo[j]! * w[i+j]!) 0) 0

-- Small independent q2 certificate, H=2, R=8.
theorem box21_exact : boxSum 2 8 2 1 56 100 = 445437402552715 := by decide

#print axioms box21_exact
end NormalizedQuarticBox
